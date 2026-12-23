/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Morita.Bimodule

/-!
# The inner products of a Morita bimodule

The two actions on a Morita bimodule commute, and the sections of `τ` act by operators that have
adjoints for the inner product with values in the sections of `σ`.

## Main definitions

* `KTheory.CompactOperatorBundle.MoritaBimodule.innerLeft`,
  `KTheory.CompactOperatorBundle.MoritaBimodule.innerRight`: the two inner products, with values in
  the sections of the two bundles.

## Main results

* `KTheory.CompactOperatorBundle.MoritaBimodule.innerLeft_op_smul`: the adjoints.
* `KTheory.CompactOperatorBundle.MoritaBimodule.op_smul_smul`: the actions commute.
-/

noncomputable section

open MulOpposite

namespace KTheory.CompactOperatorBundle.MoritaBimodule

variable {G X H₁ H₂ P₁ P₂ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
  [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

instance (E : MoritaBimodule σ τ) : NormedAddCommGroup E.Carrier := E.normedAddCommGroup

instance (E : MoritaBimodule σ τ) : NormedSpace ℂ E.Carrier := E.normedSpace

instance (E : MoritaBimodule σ τ) : CompleteSpace E.Carrier := E.completeSpace

instance (E : MoritaBimodule σ τ) : SMul σ.Sections E.Carrier := E.smulLeft

instance (E : MoritaBimodule σ τ) : SMul τ.Sectionsᵐᵒᵖ E.Carrier := E.smulRight

instance (E : MoritaBimodule σ τ) : CStarModule σ.Sections E.Carrier := E.moduleLeft

instance (E : MoritaBimodule σ τ) : CStarModule τ.Sectionsᵐᵒᵖ E.Carrier := E.moduleRight

instance (E : MoritaBimodule σ τ) : MulAction G E.Carrier := E.mulAction

instance (E : MoritaBimodule σ τ) : ContinuousSMul G E.Carrier := E.continuousSMul

/-- A section that annihilates a dense subspace is zero. -/
theorem eq_zero_of_forall_mul_eq_zero {S : Submodule ℂ σ.Sections} (hS : Dense (S : Set σ.Sections))
    {c : σ.Sections} (h : ∀ a ∈ S, c * a = 0) : c = 0 := by
  have h1 (a : σ.Sections) : c * a = 0 :=
    closure_minimal (t := {a | c * a = 0}) h
      (isClosed_eq (continuous_const.mul continuous_id) continuous_const) (hS a)
  exact (CStarRing.mul_star_self_eq_zero_iff c).1 (h1 (star c))

variable (E : MoritaBimodule σ τ)

/-- The inner product with values in the sections of `σ`, linear in the first variable. -/
def innerLeft (x y : E.Carrier) : σ.Sections :=
  inner σ.Sections y x

/-- The inner product with values in the sections of `τ`, linear in the second variable. -/
def innerRight (x y : E.Carrier) : τ.Sections :=
  unop (inner τ.Sectionsᵐᵒᵖ x y)

variable {E} (x y z : E.Carrier) (a : σ.Sections) (b : τ.Sections) (c : ℂ)

theorem innerLeft_add_left : E.innerLeft (x + y) z = E.innerLeft x z + E.innerLeft y z :=
  CStarModule.inner_add_right

theorem innerLeft_smul_left : E.innerLeft (c • x) y = c • E.innerLeft x y :=
  CStarModule.inner_smul_right_complex

theorem innerLeft_smul : E.innerLeft (a • x) y = a * E.innerLeft x y :=
  CStarModule.inner_op_smul_right

theorem star_innerLeft : star (E.innerLeft x y) = E.innerLeft y x :=
  CStarModule.star_inner _ _

theorem innerRight_add_right : E.innerRight x (y + z) = E.innerRight x y + E.innerRight x z :=
  congrArg unop CStarModule.inner_add_right

theorem innerRight_smul_right : E.innerRight x (c • y) = c • E.innerRight x y :=
  congrArg unop CStarModule.inner_smul_right_complex

theorem innerRight_smul : E.innerRight x (op b • y) = E.innerRight x y * b :=
  congrArg unop CStarModule.inner_op_smul_right

theorem star_innerRight : star (E.innerRight x y) = E.innerRight y x :=
  congrArg unop (CStarModule.star_inner _ _)

theorem innerLeft_smul_eq : E.innerLeft x y • z = op (E.innerRight y z) • x :=
  E.inner_smul x y z

theorem innerLeft_sub_left : E.innerLeft (x - y) z = E.innerLeft x z - E.innerLeft y z :=
  CStarModule.inner_sub_right

theorem innerRight_sub_right : E.innerRight x (y - z) = E.innerRight x y - E.innerRight x z :=
  congrArg unop CStarModule.inner_sub_right

theorem innerLeft_zero_left : E.innerLeft 0 y = 0 :=
  CStarModule.inner_zero_right

theorem innerLeft_smul_right : E.innerLeft x (c • y) = star c • E.innerLeft x y := by
  rw [← star_innerLeft, innerLeft_smul_left, star_smul, star_innerLeft]

theorem innerLeft_sub_right : E.innerLeft x (y - z) = E.innerLeft x y - E.innerLeft x z := by
  rw [← star_innerLeft, innerLeft_sub_left, star_sub, star_innerLeft, star_innerLeft]

theorem innerLeft_smul' : E.innerLeft x (a • y) = E.innerLeft x y * star a := by
  rw [← star_innerLeft, innerLeft_smul, star_mul, star_innerLeft]

theorem innerRight_add_left : E.innerRight (x + y) z = E.innerRight x z + E.innerRight y z := by
  rw [← star_innerRight, innerRight_add_right, star_add, star_innerRight, star_innerRight]

theorem innerRight_smul_left : E.innerRight (c • x) y = star c • E.innerRight x y := by
  rw [← star_innerRight, innerRight_smul_right, star_smul, star_innerRight]

theorem innerRight_smul' : E.innerRight (op b • x) y = star b * E.innerRight x y := by
  rw [← star_innerRight, innerRight_smul, star_mul, star_innerRight]

variable {x y} in
/-- An element is determined by its inner products with values in the sections of `σ`. -/
theorem ext_innerLeft (h : ∀ z, E.innerLeft x z = E.innerLeft y z) : x = y := by
  refine sub_eq_zero.1 ((CStarModule.inner_self (A := σ.Sections)).1 ?_)
  exact (innerLeft_sub_left x y (x - y)).trans (sub_eq_zero.2 (h _))

variable {x y} in
/-- An element is determined by its inner products with values in the sections of `τ`. -/
theorem ext_innerRight (h : ∀ z, E.innerRight z x = E.innerRight z y) : x = y := by
  refine sub_eq_zero.1 ((CStarModule.inner_self (A := τ.Sectionsᵐᵒᵖ)).1 (unop_injective ?_))
  exact (innerRight_sub_right (x - y) x y).trans (sub_eq_zero.2 (h _))

variable {a} in
/-- A section of `σ` that annihilates the inner products is zero. -/
theorem eq_zero_of_mul_innerLeft (h : ∀ x y, a * E.innerLeft x y = 0) : a = 0 := by
  refine eq_zero_of_forall_mul_eq_zero E.dense_left fun d hd => ?_
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨q, rfl⟩ := hd
    exact h _ _
  | zero => exact mul_zero a
  | add d e _ _ hd he => rw [mul_add, hd, he, add_zero]
  | smul c d _ hd => rw [mul_smul_comm, hd, smul_zero]

theorem sub_smul_left (a a' : σ.Sections) : (a - a') • x = a • x - a' • x :=
  ext_innerLeft fun z => by simp only [innerLeft_sub_left, innerLeft_smul, sub_mul]

theorem sub_smul_right (b b' : τ.Sections) : op (b - b') • x = op b • x - op b' • x :=
  ext_innerRight fun z => by simp only [innerRight_sub_right, innerRight_smul, mul_sub]

theorem smul_smul_right (b b' : τ.Sections) : op b' • op b • x = op (b * b') • x :=
  ext_innerRight fun z => by simp only [innerRight_smul, mul_assoc]

theorem smul_right_smul (c : ℂ) : op (c • b) • x = c • op b • x :=
  ext_innerRight fun z => by simp only [innerRight_smul, innerRight_smul_right, mul_smul_comm]

/-- The sections of `τ` act by operators with adjoints for the other inner product. -/
theorem innerLeft_op_smul : E.innerLeft (op b • x) y = E.innerLeft x (op (star b) • y) := by
  refine sub_eq_zero.1 (eq_zero_of_mul_innerLeft (E := E) fun z w => ?_)
  rw [← innerLeft_smul, sub_smul_left, innerLeft_smul_eq, innerLeft_smul_eq, innerRight_smul',
    star_star, smul_smul_right, sub_self, innerLeft_zero_left]

/-- The two actions commute. -/
theorem op_smul_smul : op b • a • x = a • op b • x :=
  ext_innerLeft fun z => by
    rw [innerLeft_op_smul, innerLeft_smul, innerLeft_smul, innerLeft_op_smul]

end KTheory.CompactOperatorBundle.MoritaBimodule
