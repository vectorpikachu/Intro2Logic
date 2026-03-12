(**
  L_all 的形式化
   基于讲义 "2. Aristotle.pdf"
*)

From Stdlib Require Import Sets.Ensembles.
From Stdlib Require Import Sets.Powerset_facts.
From Stdlib Require Import Logic.Classical_Prop.

Module L_all.

(** * 1. 形式语言 (Formal Language) *)

(** 符号集合 S - 我们用可数类型表示 *)
Parameter Symbol : Type.

(** 假设符号相等是可判定的 *)
Parameter symbol_eq_dec : forall (x y : Symbol), {x = y} + {x <> y}.

(** 语言 L_all 中的句子（公式）*)
Inductive Formula : Type :=
  | All : Symbol -> Symbol -> Formula.  (* All X are Y *)

Notation "'All' X 'are' Y" := (All X Y) (at level 60).

(** * 2. 推理系统 (Deduction System) *)

(** 推理规则：Γ ⊢ φ 表示从前提集合 Γ 可以推导出 φ *)
Reserved Notation "Gamma '⊢' phi" (at level 70).

Inductive Derivable : Ensemble Formula -> Formula -> Prop :=
  | D_Axiom : forall Γ φ,
      In Formula Γ φ ->
      Γ ⊢ φ
  | D_Id : forall Γ X,
      Γ ⊢ (All X are X)
  | D_Trans : forall Γ A B C,
      Γ ⊢ (All A are B) ->
      Γ ⊢ (All B are C) ->
      Γ ⊢ (All A are C)
where "Gamma '⊢' phi" := (Derivable Gamma phi).

(** * 3. 形式语义 (Semantics) *)

(** 对象域（论域）：这里取为符号集合本身 *)
Definition Object : Type := Symbol.

(** 模型 M = (O, I)
    - O 是对象集合（我们用 Object 类型表示）
    - I 是解释函数：Symbol -> Ensemble Object
*)
Record Model : Type := mkModel {
  interpretation : Symbol -> Ensemble Object
}.

(** 句子在模型中的真值：M ⊨ φ *)
Definition satisfies (M : Model) (φ : Formula) : Prop :=
  match φ with
  | All X are Y => Included Object (interpretation M X) (interpretation M Y)
  end.

Notation "M '⊨' phi" := (satisfies M phi) (at level 65).

(** 模型满足公式集合 *)
Definition satisfies_set (M : Model) (Γ : Ensemble Formula) : Prop :=
  forall φ, In Formula Γ φ -> satisfies M φ.

(** 语义后承：Γ ⊨ φ *)
Definition entails (Γ : Ensemble Formula) (φ : Formula) : Prop :=
  forall M : Model, satisfies_set M Γ -> M ⊨ φ.

Notation "Gamma '⊨s' phi" := (entails Gamma phi) (at level 80, no associativity).

(** * 4. 元理论性质 *)

(** 可靠性定理 (Soundness): 如果 Γ ⊢ φ，那么 Γ ⊨s φ *)
Theorem soundness : forall Γ φ,
  Γ ⊢ φ -> Γ ⊨s φ.
Proof.
  intros Γ φ H_deriv.
  induction H_deriv.

  - (* D_Axiom: φ ∈ Γ *)
    unfold entails.
    intros M H_sat.
    apply H_sat.
    assumption.

  - (* D_Id: All X are X *)
    unfold entails.
    intros M H_sat.
    simpl.
    unfold Included.
    intros x H.
    assumption.

  - (* D_Trans: All A are B, All B are C ⊢ All A are C *)
    unfold entails in *.
    intros M H_sat.
    simpl.
    unfold Included.
    intros x H_x_in_A.
    specialize (IHH_deriv1 M H_sat).
    specialize (IHH_deriv2 M H_sat).
    simpl in IHH_deriv1, IHH_deriv2.
    unfold Included in *.
    apply IHH_deriv2.
    apply IHH_deriv1.
    assumption.
Qed.

Theorem completeness : forall Γ φ, Γ ⊨s φ -> Γ ⊢ φ.
Proof.
  
  intros Γ φ H_ent.
  destruct (classic (Γ ⊢ φ)) as [H_deriv | H_not].
  - exact H_deriv.
  - (* 逆否：构造反模型 MΓ 
      H_not 来推出 H_not_deriv 
      也就是说明 MΓ⊨ Γ但是 MΓ ⊭ φ.*)
    (**
      注意: Ensemble Object = Object -> Prop.
      我们这里定义: MΓ = ⟨O, I⟩
      O = S = 符号集合
      I(X) = {Y ∈ S | Γ ⊢ All Y are X}
     *)
    set (Interpretation := fun X : Symbol => fun Y : Object => Γ ⊢ (All Y are X)).
    pose (M := mkModel Interpretation).

    (* 真值引理: 
       MΓ⊨ All A are B ⇐⇒ Γ ⊢ All A are B. *)
    assert (H_truth : forall A B, M ⊨ (All A are B) <-> Γ ⊢ (All A are B)).
    {
      intros A B. split.
      - (* ⇒ *)
        intro H_satAB.
        simpl in H_satAB.
        unfold Included, Interpretation in H_satAB.
        assert (H_AA : Interpretation A A).
        { unfold Interpretation. apply D_Id. }
        apply H_satAB. exact H_AA.
      - (* ⇐ *)
        intro H_derivAB.
        simpl.
        unfold Included, Interpretation.
        intros Y H_YA.
        apply D_Trans with A; assumption.
    }

    (* 根据真值引理得: MΓ ⊨ Γ. *)
    assert (H_satΓ : satisfies_set M Γ).
    {
      intros ψ H_in.
      destruct ψ as [A B].
      apply (H_truth A B).
      apply D_Axiom. exact H_in.
    }

    destruct φ as [A B].
    destruct (H_truth A B) as [Hleft Hright].
    (* 鉴于 Coq 的局限, 若 Γ ⊬ φ 则 MΓ ⊭ φ 有点难写.
       直接用 Coq 乱写了一通
     *)
    specialize (H_ent M H_satΓ).
    apply Hleft. apply H_ent.
Qed.

Print completeness.

End L_all.