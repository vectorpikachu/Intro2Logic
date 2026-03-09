(**
   亚里士多德三段论逻辑系统 L_all 的形式化
   基于讲义 "2. Aristotle.pdf"
*)

From Stdlib Require Import Sets.Ensembles.
From Stdlib Require Import Sets.Powerset_facts.
From Stdlib Require Import Logic.Classical_Prop.

Module AristotleLogic.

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

(** 对象域（论域）*)
Parameter Object : Type.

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

(** 单调性：如果 Γ ⊢ φ 且 Γ ⊆ Γ'，那么 Γ' ⊢ φ *)
Theorem monotonicity : forall Γ Γ' φ,
  Γ ⊢ φ ->
  Included Formula Γ Γ' ->
  Γ' ⊢ φ.
Proof.
  intros Γ Γ' φ H_deriv H_incl.
  induction H_deriv.

  - (* D_Axiom *)
    apply D_Axiom.
    apply H_incl.
    assumption.

  - (* D_Id *)
    apply D_Id.

  - (* D_Trans *)
    apply D_Trans with B.
    + apply IHH_deriv1. assumption.
    + apply IHH_deriv2. assumption.
Qed.

(** * 5. 一些例子和基本定理 *)

(** 示例：证明 {All A are B, All B are C, All C are D} ⊢ All A are D *)
Example trans_chain : forall A B C D,
  (Add Formula (Add Formula (Singleton Formula (All A are B))
                             (All B are C))
               (All C are D)) ⊢ (All A are D).
Proof.
  intros A B C D.

  (* 首先证明 All A are C *)
  assert (H_AC : (Add Formula (Add Formula (Singleton Formula (All A are B))
                                           (All B are C))
                             (All C are D)) ⊢ (All A are C)).
  {
    apply D_Trans with B.
    - apply D_Axiom. 
      apply Add_intro1. apply Add_intro1.
      apply In_singleton.
    - apply D_Axiom.
      apply Add_intro1. apply Add_intro2.
  }

  (* 然后用 All A are C 和 All C are D 得到 All A are D *)
  apply D_Trans with C.
  - exact H_AC.
  - apply D_Axiom.
    apply Add_intro2.
Qed.

(** 反身性在任何上下文中都成立 *)
Theorem reflexivity_always : forall Γ X,
  Γ ⊢ (All X are X).
Proof.
  intros.
  apply D_Id.
Qed.

(** 传递性的另一种表述 *)
Theorem transitivity : forall Γ A B C,
  Γ ⊢ (All A are B) ->
  Γ ⊢ (All B are C) ->
  Γ ⊢ (All A are C).
Proof.
  intros.
  apply D_Trans with B; assumption.
Qed.

(** 空集上可以推导恒等式 *)
Example id_from_empty : forall X,
  (Empty_set Formula) ⊢ (All X are X).
Proof.
  intros.
  apply D_Id.
Qed.

(** 语义后承的反身性 *)
Lemma semantic_reflexivity : forall X,
  (Empty_set Formula) ⊨s (All X are X).
Proof.
  intros X M H_sat.
  simpl.
  unfold Included.
  intros x H.
  assumption.
Qed.

(** 语义后承的传递性 *)
Lemma semantic_transitivity : forall A B C,
  (Add Formula (Singleton Formula (All A are B)) (All B are C)) ⊨s (All A are C).
Proof.
  intros A B C M H_sat.
  simpl.
  unfold Included.
  intros x H_x_in_A.

  assert (H_AB : M ⊨ (All A are B)).
  { apply H_sat. apply Add_intro1. apply In_singleton. }

  assert (H_BC : M ⊨ (All B are C)).
  { apply H_sat. apply Add_intro2. }

  simpl in H_AB, H_BC.
  unfold Included in *.
  apply H_BC.
  apply H_AB.
  assumption.
Qed.

(** 可靠性的一个直接推论：如果能从空集推导，那么在所有模型中都为真 *)
Corollary valid_if_derivable : forall φ,
  (Empty_set Formula) ⊢ φ ->
  forall M, M ⊨ φ.
Proof.
  intros φ H_deriv M.
  apply soundness with (Empty_set Formula).
  - assumption.
  - intros ψ H_in.
    inversion H_in.
Qed.

End AristotleLogic.
