# 📝 系统总结

形式化的逻辑系统包含以下核心组件：
1. 形式语言 (Formal Language)
```coq
Inductive Formula : Type :=
  | All : Symbol -> Symbol -> Formula.
```
   唯一的句子形式：All X are Y（所有X都是Y）

2. 推理系统 (Deduction System) <br>
   三个推理规则：
  - `D_Axiom`: 如果 `φ ∈ Γ`，则 `Γ ⊢ φ`（前提规则）
  - `D_Id`: `Γ ⊢ All X are X`（恒等/反身性）
  - `D_Trans`: 从 `All A are B` 和 `All B are C` 推出 `All A are C`（传递性）

3. 形式语义 (Semantics)
   - 模型 `M = (O, I)`，其中 `O` 是对象集合，`I` 是解释函数
   - 真值定义：`M ⊨ All X are Y ⟺ I(X) ⊆ I(Y)`

## 证明的定理

✅ 可靠性定理 (Soundness): 如果 `Γ ⊢ φ`，那么 `Γ ⊨s φ`

✅ 单调性: 如果 `Γ ⊢ φ` 且 `Γ ⊆ Γ'`，则 `Γ' ⊢ φ`

✅ 传递链示例：从 `{All A are B, All B are C, All C are D}` 推出 `All A are D`