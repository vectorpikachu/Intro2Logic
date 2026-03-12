(**
  L_some 的形式化
   基于讲义 "2. Aristotle.pdf"
*)

From Stdlib Require Import Sets.Ensembles.
From Stdlib Require Import Sets.Powerset_facts.
From Stdlib Require Import Logic.Classical_Prop.

Module L_some.

(** * 1. 形式语言 (Formal Language) *)

(** 符号集合 S - 我们用可数类型表示 *)
Parameter Symbol : Type.

(** 假设符号相等是可判定的 *)
Parameter symbol_eq_dec : forall (x y : Symbol), {x = y} + {x <> y}.

(** 语言 L_some 中的句子（公式）*)
Inductive Formula : Type :=
  | SomeX : Symbol -> Symbol -> Formula.  (* Some X is Y *)

Notation "'SomeX' X 'is' Y" := (SomeX X Y) (at level 60).

(** * 2. 推理系统 (Deduction System) *)

(** 推理规则：Γ ⊢ φ 表示从前提集合 Γ 可以推导出 φ *)
Reserved Notation "Gamma '⊢' phi" (at level 70).

Inductive Derivable : Ensemble Formula -> Formula -> Prop :=
  | D_Axiom : forall Γ φ,
      In Formula Γ φ ->
      Γ ⊢ φ
  | D_Symm : forall Γ X Y,
      Γ ⊢ (SomeX X is Y) ->
      Γ ⊢ (SomeX Y is X)
  | D_Ex : forall Γ X Y,
      Γ ⊢ (SomeX X is Y) ->
      Γ ⊢ (SomeX X is X)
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
  | SomeX X is Y => Intersection Object (interpretation M X) (interpretation M Y) <> Empty_set Object
  end.

Notation "M '⊨' phi" := (satisfies M phi) (at level 65).

(** 模型满足公式集合 *)
Definition satisfies_set (M : Model) (Γ : Ensemble Formula) : Prop :=
  forall φ, In Formula Γ φ -> satisfies M φ.

(** 语义后承：Γ ⊨ φ *)
Definition entails (Γ : Ensemble Formula) (φ : Formula) : Prop :=
  forall M : Model, satisfies_set M Γ -> M ⊨ φ.

Notation "Gamma '⊨s' phi" := (entails Gamma phi) (at level 80, no associativity).

(** 可靠性定理 (Soundness): 如果 Γ ⊢ φ，那么 Γ ⊨s φ *)
Theorem soundness : forall Γ φ,
  Γ ⊢ φ -> Γ ⊨s φ.
Proof.
  intros.
  induction H; unfold entails in *; intros.
  - apply H0. auto.
  - specialize (IHDerivable M H0).
    unfold satisfies in *.
    rewrite Intersection_commutative.
    auto.
  - specialize (IHDerivable M H0).
    unfold satisfies in *.
    remember (interpretation M X) as A.
    remember (interpretation M Y) as B.
    unfold "<>" in *.
    intros Hcontra.
    apply IHDerivable.
    apply Extension in Hcontra.
    apply Extensionality_Ensembles.
    unfold Same_set in *.
    destruct Hcontra.
    unfold Included in *.
    split.
    + intros.
      apply H1.
      apply Intersection_inv in H3.
      destruct H3.
      apply Intersection_intro.
      * auto.
      * auto.
    + intros.
      apply Noone_in_empty in H3.
      destruct H3.
Qed.

(** Completeness *)
Theorem completeness : forall Γ φ, Γ ⊨s φ -> Γ ⊢ φ.
Proof.
Admitted.
