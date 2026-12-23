/-
Scalars over which the skein relation can be specialised both ways.
-/
import Canon.Homfly.SkeinModule
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Scalars for the HOMFLY-PT value

In `ℤ[z, w]` with the element `1 + z w` inverted put `a = 1 + z w` and `δ = w (1 + a⁻¹)`, so that
`z δ = a - a⁻¹`.  Sending `z` to `0` and `w` to `1` sends `a` to `1` and `δ` to `2`; sending `z` to
`m` and `w` to `(l⁻¹ - 1) m⁻¹` sends `a` to `l⁻¹` in `ℤ[l, l⁻¹, m, m⁻¹]`.

## Main results

* `LinkPoly.exists_homflyScalars`: a domain with these parameters and these two maps.
-/

namespace LinkPoly

/-- **Scalars with both specialisations.**  There are a domain with a unit `a` and elements `z`,
`δ`, where `z δ = a - a⁻¹`, `δ ≠ 0` and `z² + 4 ≠ 0`, a map to `ℤ` with `a ↦ 1`, `z ↦ 0` and
`δ ↦ 2`, and a map to `ℤ[l, l⁻¹, m, m⁻¹]` with `a ↦ l⁻¹` and `z ↦ m`. -/
theorem exists_homflyScalars :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (a : Rˣ) (z δ : R),
      z * δ = a - ((a⁻¹ : Rˣ) : R) ∧ δ ≠ 0 ∧ z ^ 2 + 4 ≠ 0 ∧
      (∃ e : R →+* ℤ, e a = 1 ∧ e z = 0 ∧ e δ = 2) ∧
      ∃ φ : R →+* LaurentPolynomial (LaurentPolynomial ℤ),
        Units.map (φ : R →* LaurentPolynomial (LaurentPolynomial ℤ)) a = Homfly.laurentV⁻¹ ∧
          φ z = LaurentPolynomial.T 1 := by
  let Z : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let W : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  let p : MvPolynomial (Fin 2) ℤ := 1 + Z * W
  have hp : p ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.eval ![0, 1]) h
    simp [p, Z, W] at this
  have : IsDomain (Localization.Away p) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hp)
  let ι := algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.Away p)
  obtain ⟨a, ha⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away p) p
  have hg₁ : IsUnit ((MvPolynomial.eval₂Hom (Int.castRingHom ℤ) ![0, 1]) p) := by
    simp [p, Z, W]
  let V : LaurentPolynomial (LaurentPolynomial ℤ) := ((Homfly.laurentV⁻¹ :
    (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) : LaurentPolynomial (LaurentPolynomial ℤ))
  have hT : (LaurentPolynomial.T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) *
      LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  let g := MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPolynomial (LaurentPolynomial ℤ)))
    ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1) * (V - 1)]
  have hgp : g p = V := by
    simp only [g, p, Z, W, map_add, map_one, map_mul, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← mul_assoc, hT]
    ring
  let e : Localization.Away p →+* ℤ := IsLocalization.Away.lift p hg₁
  let φ : Localization.Away p →+* LaurentPolynomial (LaurentPolynomial ℤ) :=
    IsLocalization.Away.lift (g := g) p (hgp ▸ Units.isUnit _)
  have he : ∀ q, e (ι q) = (MvPolynomial.eval₂Hom (Int.castRingHom ℤ) ![0, 1]) q :=
    IsLocalization.Away.lift_eq p hg₁
  have hea : e a = 1 := by rw [ha, he]; simp [p, Z, W]
  have hz : e (ι Z) = 0 := by rw [he]; simp [Z]
  have hinv : e ((a⁻¹ : (Localization.Away p)ˣ) : Localization.Away p) = 1 := by
    have h := congrArg e a.mul_inv
    rwa [map_mul, hea, one_mul, map_one] at h
  have hd : e (ι W * (1 + ((a⁻¹ : (Localization.Away p)ˣ) : Localization.Away p))) = 2 := by
    rw [map_mul, map_add, map_one, hinv, he]
    simp [W]
  have hval : (a : Localization.Away p) = 1 + ι Z * ι W := by
    rw [ha, ← map_mul, ← map_one ι, ← map_add]
  refine ⟨Localization.Away p, inferInstance, inferInstance, a, ι Z,
    ι W * (1 + ((a⁻¹ : (Localization.Away p)ˣ) : Localization.Away p)), ?_, fun h => ?_,
    fun h => ?_, ⟨e, hea, hz, hd⟩, φ, Units.ext ?_, ?_⟩
  · have h1 := a.mul_inv
    linear_combination ((a⁻¹ : (Localization.Away p)ˣ) : Localization.Away p) * (-hval) - hval + h1
  · have := congrArg e h
    rw [hd, map_zero] at this
    exact absurd this (by norm_num)
  · have := congrArg e h
    rw [map_add, map_pow, hz, map_zero, map_ofNat] at this
    exact absurd this (by norm_num)
  · show φ a = V
    rw [ha]
    exact (IsLocalization.Away.lift_eq p _ p).trans hgp
  · exact (IsLocalization.Away.lift_eq p _ Z).trans (by simp [g, Z])

end LinkPoly
