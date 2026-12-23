/-
First properties of the cocycles of a group in every degree.
-/
import Canon.GroupCohomology.Cocycle
import Canon.GroupCohomology.Cocycle3
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Cocycles of a group in every degree: first properties

* `groupCohomology.mulCoboundaryOf_one_apply`: the coboundary for constant coefficients.
* `groupCohomology.ofMul_mulCoboundaryOf_one`: the same in additive notation, as an alternating
  sum.
* `groupCohomology.isMulCocycleOf_one`, `groupCohomology.IsMulCocycleOf.mul`,
  `groupCohomology.IsMulCocycleOf.inv`: the cocycles of a degree form a group under pointwise
  multiplication.
* `groupCohomology.mulCoboundaryOf_three`, `groupCohomology.isMulCocycleOf_three_iff`,
  `groupCohomology.isMulCocycleOf_one_three_iff`,
  `groupCohomology.IsMulCocycle₃B.isMulCocycleOf`: in degree three the cocycles are the
  functions of three arguments that satisfy the `3`-cocycle equation.
* `groupCohomology.isMulCocycleOf_monoidHom`: for constant coefficients every homomorphism, as a
  cochain of degree `1`, is a cocycle.
-/

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

/-- The coboundary for constant coefficients: the action plays no role. -/
theorem mulCoboundaryOf_one_apply {n : ℕ} (ω : (Fin n → G) → M) (g : Fin (n + 1) → G) :
    mulCoboundaryOf (1 : G →* MulAut M) ω g =
      ω (fun i => g i.succ) *
        ∏ j : Fin (n + 1), ω (Fin.contractNth j (· * ·) g) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1)) :=
  rfl

/-- The coboundary for constant coefficients in additive notation: the alternating sum of the
standard complex. -/
theorem ofMul_mulCoboundaryOf_one {n : ℕ} (ω : (Fin n → G) → M) (g : Fin (n + 1) → G) :
    Additive.ofMul (mulCoboundaryOf (1 : G →* MulAut M) ω g) =
      Additive.ofMul (ω fun i => g i.succ) +
        ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
          Additive.ofMul (ω (Fin.contractNth j (· * ·) g)) := by
  rw [mulCoboundaryOf_one_apply, ofMul_mul, ofMul_prod]
  simp only [ofMul_zpow]

/-- The coboundary of a pointwise product is the product of the coboundaries. -/
theorem mulCoboundaryOf_mul (ρ : G →* MulAut M) {n : ℕ} (ω ω' : (Fin n → G) → M)
    (g : Fin (n + 1) → G) :
    mulCoboundaryOf ρ (ω * ω') g = mulCoboundaryOf ρ ω g * mulCoboundaryOf ρ ω' g := by
  simp only [mulCoboundaryOf, Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

/-- The coboundary of the pointwise inverse is the inverse of the coboundary. -/
theorem mulCoboundaryOf_inv (ρ : G →* MulAut M) {n : ℕ} (ω : (Fin n → G) → M)
    (g : Fin (n + 1) → G) : mulCoboundaryOf ρ ω⁻¹ g = (mulCoboundaryOf ρ ω g)⁻¹ := by
  simp only [mulCoboundaryOf, Pi.inv_apply, map_inv, inv_zpow, Finset.prod_inv_distrib, mul_inv]

/-- The coboundary of the trivial cochain is trivial. -/
theorem mulCoboundaryOf_const_one (ρ : G →* MulAut M) {n : ℕ} (g : Fin (n + 1) → G) :
    mulCoboundaryOf ρ (1 : (Fin n → G) → M) g = 1 := by
  simp [mulCoboundaryOf]

/-- The trivial cochain is a cocycle. -/
theorem isMulCocycleOf_one (ρ : G →* MulAut M) (n : ℕ) :
    IsMulCocycleOf ρ (1 : (Fin n → G) → M) :=
  fun g => mulCoboundaryOf_const_one ρ g

/-- The constant function `1` is a cocycle. -/
theorem isMulCocycleOf_const_one (ρ : G →* MulAut M) (n : ℕ) :
    IsMulCocycleOf ρ (fun _ : Fin n → G => (1 : M)) :=
  isMulCocycleOf_one ρ n

/-- The pointwise product of two cocycles is a cocycle. -/
theorem IsMulCocycleOf.mul {ρ : G →* MulAut M} {n : ℕ} {ω ω' : (Fin n → G) → M}
    (h : IsMulCocycleOf ρ ω) (h' : IsMulCocycleOf ρ ω') : IsMulCocycleOf ρ (ω * ω') := fun g => by
  rw [mulCoboundaryOf_mul, h g, h' g, one_mul]

/-- The pointwise inverse of a cocycle is a cocycle. -/
theorem IsMulCocycleOf.inv {ρ : G →* MulAut M} {n : ℕ} {ω : (Fin n → G) → M}
    (h : IsMulCocycleOf ρ ω) : IsMulCocycleOf ρ ω⁻¹ := fun g => by
  rw [mulCoboundaryOf_inv, h g, inv_one]

/-- A homomorphism to the coefficient group, as a function on `1`-tuples, is a cocycle of
degree `1` for constant coefficients. -/
theorem isMulCocycleOf_monoidHom (χ : G →* M) :
    IsMulCocycleOf (1 : G →* MulAut M) fun x : Fin 1 → G => χ (x 0) := by
  intro g
  rw [mulCoboundaryOf_one_apply, Fin.prod_univ_two]
  have p1 : (-1 : ℤ) ^ (((0 : Fin 2) : ℕ) + 1) = -1 := by decide
  have p2 : (-1 : ℤ) ^ (((1 : Fin 2) : ℕ) + 1) = 1 := by decide
  have e0 : Fin.contractNth (0 : Fin 2) (· * ·) g 0 = g 0 * g 1 := rfl
  have e1 : Fin.contractNth (1 : Fin 2) (· * ·) g 0 = g 0 := rfl
  rw [p1, p2, zpow_neg, zpow_one, zpow_one, e0, e1, map_mul, mul_inv_rev]
  change χ (g 1) * ((χ (g 1))⁻¹ * (χ (g 0))⁻¹ * χ (g 0)) = 1
  rw [inv_mul_cancel_right, mul_inv_cancel]

/-- The coboundary of a cochain of degree three, written out. -/
theorem mulCoboundaryOf_three (ρ : G →* MulAut M) (ω : (Fin 3 → G) → M) (g : Fin 4 → G) :
    mulCoboundaryOf ρ ω g =
      ρ (g 0) (ω ![g 1, g 2, g 3]) * (ω ![g 0 * g 1, g 2, g 3])⁻¹ * ω ![g 0, g 1 * g 2, g 3] *
        (ω ![g 0, g 1, g 2 * g 3])⁻¹ * ω ![g 0, g 1, g 2] := by
  have e0 : (fun i : Fin 3 => g i.succ) = ![g 1, g 2, g 3] := by
    funext i; fin_cases i <;> rfl
  have e1 : Fin.contractNth (0 : Fin 4) (· * ·) g = ![g 0 * g 1, g 2, g 3] := by
    funext i; fin_cases i <;> rfl
  have e2 : Fin.contractNth (1 : Fin 4) (· * ·) g = ![g 0, g 1 * g 2, g 3] := by
    funext i; fin_cases i <;> rfl
  have e3 : Fin.contractNth (2 : Fin 4) (· * ·) g = ![g 0, g 1, g 2 * g 3] := by
    funext i; fin_cases i <;> rfl
  have e4 : Fin.contractNth (3 : Fin 4) (· * ·) g = ![g 0, g 1, g 2] := by
    funext i; fin_cases i <;> rfl
  rw [mulCoboundaryOf, Fin.prod_univ_four, e0, e1, e2, e3, e4]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, pow_one, zpow_neg, zpow_one]
  have p2 : (-1 : ℤ) ^ (1 + 1) = 1 := by decide
  have p3 : (-1 : ℤ) ^ (2 + 1) = -1 := by decide
  have p4 : (-1 : ℤ) ^ (((3 : Fin 4) : ℕ) + 1) = 1 := by decide
  rw [p2, p3, p4, zpow_one, zpow_neg, zpow_one, zpow_one]
  simp only [mul_assoc]

/-- An alternating product of five elements of a commutative group is trivial if and only if
the product of the inverted factors is the product of the others. -/
theorem mul_inv_mul_inv_mul_eq_one_iff (a b c d e : M) :
    a * b⁻¹ * c * d⁻¹ * e = 1 ↔ b * d = e * c * a := by
  have key : ∀ a b c d e : Additive M, a + -b + c + -d + e = 0 ↔ b + d = e + c + a := by
    intro a b c d e
    constructor
    · intro h
      rw [← sub_eq_zero]
      have h' : b + d - (e + c + a) = -(a + -b + c + -d + e) := by abel
      rw [h', h, neg_zero]
    · intro h
      have h' : a + -b + c + -d + e = e + c + a - (b + d) := by abel
      rw [h', ← h, sub_self]
  exact key (Additive.ofMul a) (Additive.ofMul b) (Additive.ofMul c) (Additive.ofMul d)
    (Additive.ofMul e)

/-- In degree three a function is a cocycle if and only if, as a function of three arguments,
it satisfies the `3`-cocycle equation with the action on the last factor. -/
theorem isMulCocycleOf_three_iff (ρ : G →* MulAut M) (ω : (Fin 3 → G) → M) :
    IsMulCocycleOf ρ ω ↔ ∀ g₁ g₂ g₃ g₄ : G,
      ω ![g₁ * g₂, g₃, g₄] * ω ![g₁, g₂, g₃ * g₄] =
        ω ![g₁, g₂, g₃] * ω ![g₁, g₂ * g₃, g₄] * ρ g₁ (ω ![g₂, g₃, g₄]) := by
  constructor
  · intro h g₁ g₂ g₃ g₄
    have h' := h ![g₁, g₂, g₃, g₄]
    rw [mulCoboundaryOf_three] at h'
    exact (mul_inv_mul_inv_mul_eq_one_iff _ _ _ _ _).1 h'
  · intro h g
    rw [mulCoboundaryOf_three]
    exact (mul_inv_mul_inv_mul_eq_one_iff _ _ _ _ _).2 (h (g 0) (g 1) (g 2) (g 3))

/-- For constant coefficients, a function on triples is a cocycle of degree three if and only
if the function of three arguments that it gives is a `3`-cocycle. -/
theorem isMulCocycleOf_one_three_iff (ω : (Fin 3 → G) → M) :
    IsMulCocycleOf (1 : G →* MulAut M) ω ↔ IsMulCocycle₃B fun a b c => ω ![a, b, c] :=
  isMulCocycleOf_three_iff 1 ω

/-- A `3`-cocycle, as a function on triples, is a cocycle of degree three for constant
coefficients. -/
theorem IsMulCocycle₃B.isMulCocycleOf {ω : G → G → G → M} (h : IsMulCocycle₃B ω) :
    IsMulCocycleOf (1 : G →* MulAut M) fun g : Fin 3 → G => ω (g 0) (g 1) (g 2) :=
  (isMulCocycleOf_one_three_iff _).2 h

/-- A cocycle of degree three for constant coefficients gives a `3`-cocycle as a function of
three arguments. -/
theorem IsMulCocycleOf.isMulCocycle₃B {ω : (Fin 3 → G) → M}
    (h : IsMulCocycleOf (1 : G →* MulAut M) ω) : IsMulCocycle₃B fun a b c => ω ![a, b, c] :=
  (isMulCocycleOf_one_three_iff ω).1 h

end groupCohomology
