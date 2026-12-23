import Canon.Lemmas.Hopf.Sweedler

/-!
# Integrals of Sweedler's Hopf algebra

Raw identities, in Mathlib's vocabulary alone, for tests of the notions of integral.

* In `H₄`: the elements `Λ` with `a * Λ = ε a • Λ` for all `a` are the multiples of
  `x + g * x`; those with `Λ * a = ε a • Λ` are the multiples of `x - g * x`. When `2` is not a
  zero divisor the only element of both kinds is `0`.
* On `H₄`: the linear forms `φ` with `∑ a₁ φ(a₂) = φ(a) 1` are the multiples of the coordinate
  along `x`; those with `∑ φ(a₁) a₂ = φ(a) 1` are the multiples of the coordinate along `g * x`.
-/

open TensorProduct

namespace Hopf

namespace Sweedler

variable {R : Type*} [CommRing R]

/-! ### Integrals in the algebra -/

/-- `x + g * x` absorbs left multiplication through the counit. -/
lemma mul_x_add_gx (a : Sweedler R) :
    a * (x + gx) = Coalgebra.counit (R := R) a • (x + gx) := by
  ext <;> simp

/-- `x - g * x` absorbs right multiplication through the counit. -/
lemma x_sub_gx_mul (a : Sweedler R) :
    (x - gx) * a = Coalgebra.counit (R := R) a • (x - gx) := by
  ext <;> simp
  ring

/-- Right multiplication by `g` negates `x + g * x`. -/
lemma x_add_gx_mul_g : ((x : Sweedler R) + gx) * g = -(x + gx) := by
  ext <;> simp

/-- Left multiplication by `g` negates `x - g * x`. -/
lemma g_mul_x_sub_gx : (g : Sweedler R) * (x - gx) = -(x - gx) := by
  ext <;> simp

/-- When `2 ≠ 0`, `x + g * x` does not absorb right multiplication by `g` through the counit. -/
lemma x_add_gx_mul_g_ne (h2 : (2 : R) ≠ 0) :
    ((x : Sweedler R) + gx) * g ≠ Coalgebra.counit (R := R) (g : Sweedler R) • (x + gx) := by
  intro h
  have h' := congrArg coeffX h
  simp at h'
  exact h2 (by linear_combination -h')

/-- When `2 ≠ 0`, `x - g * x` does not absorb left multiplication by `g` through the counit. -/
lemma g_mul_x_sub_gx_ne (h2 : (2 : R) ≠ 0) :
    (g : Sweedler R) * (x - gx) ≠ Coalgebra.counit (R := R) (g : Sweedler R) • (x - gx) := by
  intro h
  have h' := congrArg coeffX h
  simp at h'
  exact h2 (by linear_combination -h')

/-- The elements absorbing left multiplication through the counit, in coordinates: the multiples
of `x + g * x`. -/
lemma forall_mul_eq_counit_smul_iff (Λ : Sweedler R) :
    (∀ a : Sweedler R, a * Λ = Coalgebra.counit (R := R) a • Λ)
      ↔ Λ.coeffOne = 0 ∧ Λ.coeffG = 0 ∧ Λ.coeffX = Λ.coeffGX := by
  constructor
  · intro h
    have hg := h g
    have hx := h x
    have e1 := congrArg coeffOne hg
    have e2 := congrArg coeffX hg
    have e3 := congrArg coeffX hx
    simp at e1 e2 e3
    exact ⟨e3, by rw [e1, e3], e2.symm⟩
  · rintro ⟨h1, hg, hx⟩ a
    have hΛ : Λ = Λ.coeffGX • (x + gx) := by
      ext <;> simp [h1, hg, hx]
    rw [hΛ, mul_smul_comm, mul_x_add_gx, smul_comm]

/-- The elements absorbing right multiplication through the counit, in coordinates: the
multiples of `x - g * x`. -/
lemma forall_mul_eq_counit_smul_iff' (Λ : Sweedler R) :
    (∀ a : Sweedler R, Λ * a = Coalgebra.counit (R := R) a • Λ)
      ↔ Λ.coeffOne = 0 ∧ Λ.coeffG = 0 ∧ Λ.coeffX = -Λ.coeffGX := by
  constructor
  · intro h
    have hg := h g
    have hx := h x
    have e1 := congrArg coeffOne hg
    have e2 := congrArg coeffX hg
    have e3 := congrArg coeffX hx
    simp at e1 e2 e3
    exact ⟨e3, by rw [e1, e3], by linear_combination -e2⟩
  · rintro ⟨h1, hg, hx⟩ a
    have hΛ : Λ = Λ.coeffX • (x - gx) := by
      ext <;> simp [h1, hg, hx]
    rw [hΛ, smul_mul_assoc, x_sub_gx_mul, smul_comm]

/-- When `2` is not a zero divisor, only `0` absorbs multiplication through the counit on both
sides. -/
lemma eq_zero_of_forall_mul_eq_counit_smul [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    (Λ : Sweedler R) (hl : ∀ a : Sweedler R, a * Λ = Coalgebra.counit (R := R) a • Λ)
    (hr : ∀ a : Sweedler R, Λ * a = Coalgebra.counit (R := R) a • Λ) : Λ = 0 := by
  obtain ⟨h1, hg, hx⟩ := (forall_mul_eq_counit_smul_iff Λ).mp hl
  obtain ⟨-, -, hx'⟩ := (forall_mul_eq_counit_smul_iff' Λ).mp hr
  have h0 : Λ.coeffGX = 0 := by
    have : (2 : R) * Λ.coeffGX = 0 := by linear_combination hx' - hx
    exact (mul_eq_zero.mp this).resolve_left h2
  ext <;> simp [h1, hg, hx, h0]

/-! ### Integrals on the algebra -/

/-- The coordinate along `x` satisfies `∑ a₁ φ(a₂) = φ(a) 1`. -/
lemma rid_lTensor_coeffXLin_comul (a : Sweedler R) :
    TensorProduct.rid R (Sweedler R)
        ((coeffXLin (R := R)).lTensor (Sweedler R) (Coalgebra.comul (R := R) a))
      = coeffXLin a • (1 : Sweedler R) := by
  have h : (TensorProduct.rid R (Sweedler R)).toLinearMap ∘ₗ
      (coeffXLin (R := R)).lTensor (Sweedler R) ∘ₗ Coalgebra.comul
        = (coeffXLin (R := R)).smulRight (1 : Sweedler R) := by
    ext <;> simp [Algebra.TensorProduct.one_def]
  exact LinearMap.congr_fun h a

/-- The coordinate along `g * x` satisfies `∑ φ(a₁) a₂ = φ(a) 1`. -/
lemma lid_rTensor_coeffGXLin_comul (a : Sweedler R) :
    TensorProduct.lid R (Sweedler R)
        ((coeffGXLin (R := R)).rTensor (Sweedler R) (Coalgebra.comul (R := R) a))
      = coeffGXLin a • (1 : Sweedler R) := by
  have h : (TensorProduct.lid R (Sweedler R)).toLinearMap ∘ₗ
      (coeffGXLin (R := R)).rTensor (Sweedler R) ∘ₗ Coalgebra.comul
        = (coeffGXLin (R := R)).smulRight (1 : Sweedler R) := by
    ext <;> simp [Algebra.TensorProduct.one_def]
  exact LinearMap.congr_fun h a

/-- The linear forms `φ` with `∑ a₁ φ(a₂) = φ(a) 1` are those vanishing on `1`, `g` and
`g * x`, that is, the multiples of the coordinate along `x`. -/
lemma forall_rid_lTensor_comul_iff (φ : Sweedler R →ₗ[R] R) :
    (∀ a : Sweedler R, TensorProduct.rid R (Sweedler R)
        (φ.lTensor (Sweedler R) (Coalgebra.comul (R := R) a)) = φ a • (1 : Sweedler R))
      ↔ φ 1 = 0 ∧ φ g = 0 ∧ φ gx = 0 := by
  constructor
  · intro h
    have hg := h g
    have hgx := h gx
    have e1 := congrArg coeffG hg
    have e2 := congrArg coeffGX hgx
    have e3 := congrArg coeffG hgx
    simp at e1 e2 e3
    exact ⟨e2, e1, e3⟩
  · rintro ⟨h1, hg, hgx⟩ a
    have h : (TensorProduct.rid R (Sweedler R)).toLinearMap ∘ₗ
        φ.lTensor (Sweedler R) ∘ₗ Coalgebra.comul = φ.smulRight (1 : Sweedler R) := by
      ext <;> simp [Algebra.TensorProduct.one_def, h1, hg, hgx]
    exact LinearMap.congr_fun h a

/-- The linear forms `φ` with `∑ φ(a₁) a₂ = φ(a) 1` are those vanishing on `1`, `g` and `x`,
that is, the multiples of the coordinate along `g * x`. -/
lemma forall_lid_rTensor_comul_iff (φ : Sweedler R →ₗ[R] R) :
    (∀ a : Sweedler R, TensorProduct.lid R (Sweedler R)
        (φ.rTensor (Sweedler R) (Coalgebra.comul (R := R) a)) = φ a • (1 : Sweedler R))
      ↔ φ 1 = 0 ∧ φ g = 0 ∧ φ x = 0 := by
  constructor
  · intro h
    have hg := h g
    have hx := h x
    have e1 := congrArg coeffG hg
    have e2 := congrArg coeffX hx
    have e3 := congrArg coeffG hx
    simp at e1 e2 e3
    exact ⟨e2, e1, e3⟩
  · rintro ⟨h1, hg, hx⟩ a
    have h : (TensorProduct.lid R (Sweedler R)).toLinearMap ∘ₗ
        φ.rTensor (Sweedler R) ∘ₗ Coalgebra.comul = φ.smulRight (1 : Sweedler R) := by
      ext <;> simp [Algebra.TensorProduct.one_def, h1, hg, hx]
    exact LinearMap.congr_fun h a

/-- When `1 ≠ 0` in `R`, the coordinate along `x` does not satisfy `∑ φ(a₁) a₂ = φ(a) 1`. -/
lemma lid_rTensor_coeffXLin_comul_x_ne (h1 : (1 : R) ≠ 0) :
    TensorProduct.lid R (Sweedler R)
        ((coeffXLin (R := R)).rTensor (Sweedler R) (Coalgebra.comul (R := R) (x : Sweedler R)))
      ≠ coeffXLin (x : Sweedler R) • (1 : Sweedler R) := by
  intro h
  have h' := congrArg coeffG h
  simp at h'
  exact h1 h'

end Sweedler

end Hopf
