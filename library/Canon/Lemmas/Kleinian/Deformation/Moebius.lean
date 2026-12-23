/-
Möbius transformations as homeomorphisms of the sphere, and in the coordinate of the plane.
-/
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.SphereAction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Möbius transformations of the sphere

## Main definitions

* `Kleinian.Deformation.moebiusHomeomorph`: a matrix of `SL(2, ℂ)` as a homeomorphism of the
  sphere.
* `Kleinian.Deformation.moebiusMap`, `Kleinian.Deformation.moebiusDeriv`: its map of the plane
  off the pole, and the derivative there.

## Main results

* `Kleinian.Deformation.exists_moebiusAtInfinity_three`: three different points go to `0`, `1`,
  `∞`.
* `Kleinian.Deformation.eq_or_eq_neg_of_moebiusAtInfinity_eq`: the action determines the matrix up
  to sign.
-/

noncomputable section

open Hyperbolic Matrix
open scoped MatrixGroups OnePoint

namespace Kleinian.Deformation

/-- A matrix of determinant one as a homeomorphism of the sphere. -/
def moebiusHomeomorph (g : SL(2, ℂ)) : OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := moebiusAtInfinity g
  invFun := moebiusAtInfinity g⁻¹
  left_inv := moebiusAtInfinity_inv_apply g
  right_inv p := by
    rw [← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  continuous_toFun := OnePoint.continuous_gl_smul _
  continuous_invFun := OnePoint.continuous_gl_smul _

/-- The homeomorphism acts as the transformation. -/
theorem moebiusHomeomorph_apply (g : SL(2, ℂ)) (p : OnePoint ℂ) :
    moebiusHomeomorph g p = moebiusAtInfinity g p :=
  rfl

/-- The map of the plane of a transformation. -/
def moebiusMap (g : SL(2, ℂ)) (z : ℂ) : ℂ :=
  (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)

/-- Its derivative. -/
def moebiusDeriv (g : SL(2, ℂ)) (z : ℂ) : ℂ :=
  ((g 1 0 * z + g 1 1) ^ 2)⁻¹

/-- The determinant as an equation of the entries. -/
theorem det_entries (g : SL(2, ℂ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe g
  rwa [Matrix.det_fin_two] at h

/-- A finite point is sent to `∞` exactly at the pole, and elsewhere to the value of the map. -/
theorem moebiusAtInfinity_coe (g : SL(2, ℂ)) (z : ℂ) :
    moebiusAtInfinity g (z : OnePoint ℂ) =
      if g 1 0 * z + g 1 1 = 0 then ∞ else ((moebiusMap g z : ℂ) : OnePoint ℂ) :=
  OnePoint.gl_smul_coe_eq_ite _ z

/-- Off the pole a finite point goes to the value of the map. -/
theorem moebiusAtInfinity_coe_of_ne {g : SL(2, ℂ)} {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    moebiusAtInfinity g (z : OnePoint ℂ) = ((moebiusMap g z : ℂ) : OnePoint ℂ) := by
  rw [moebiusAtInfinity_coe, if_neg h]

/-- A finite point with finite image is off the pole. -/
theorem denom_ne_zero_of_ne_infty {g : SL(2, ℂ)} {z : ℂ}
    (h : moebiusAtInfinity g (z : OnePoint ℂ) ≠ ∞) : g 1 0 * z + g 1 1 ≠ 0 := fun h0 =>
  h (by rw [moebiusAtInfinity_coe, if_pos h0])

/-- The image of `∞`. -/
theorem moebiusAtInfinity_infty (g : SL(2, ℂ)) :
    moebiusAtInfinity g ∞ = if g 1 0 = 0 then ∞ else ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) :=
  OnePoint.smul_infty_eq_ite _

/-- The derivative of the map off the pole. -/
theorem hasDerivAt_moebiusMap {g : SL(2, ℂ)} {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    HasDerivAt (moebiusMap g) (moebiusDeriv g z) z := by
  have h1 : HasDerivAt (fun w => g 0 0 * w + g 0 1) (g 0 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (g 0 0)).add_const (g 0 1)
  have h2 : HasDerivAt (fun w => g 1 0 * w + g 1 1) (g 1 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (g 1 0)).add_const (g 1 1)
  refine (h1.div h2 h).congr_deriv ?_
  rw [moebiusDeriv, div_eq_mul_inv]
  linear_combination ((g 1 0 * z + g 1 1) ^ 2)⁻¹ * det_entries g

/-- The derivative vanishes nowhere off the pole. -/
theorem moebiusDeriv_ne_zero {g : SL(2, ℂ)} {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    moebiusDeriv g z ≠ 0 :=
  inv_ne_zero (pow_ne_zero 2 h)

/-- **Three points.** Three different points of the sphere are sent to `0`, `1` and `∞`. -/
theorem exists_moebiusAtInfinity_three {p q r : OnePoint ℂ} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) : ∃ g : SL(2, ℂ), moebiusAtInfinity g p = ((0 : ℂ) : OnePoint ℂ) ∧
      moebiusAtInfinity g q = ((1 : ℂ) : OnePoint ℂ) ∧ moebiusAtInfinity g r = ∞ := by
  obtain ⟨h, hr, hp⟩ := exists_moebiusAtInfinity_eq hpr.symm
  have hinj : Function.Injective (moebiusAtInfinity h⁻¹) := (moebiusHomeomorph h⁻¹).injective
  have hr' : moebiusAtInfinity h⁻¹ r = ∞ := by rw [← hr, moebiusAtInfinity_inv_apply]
  have hp' : moebiusAtInfinity h⁻¹ p = ((0 : ℂ) : OnePoint ℂ) := by
    rw [← hp, moebiusAtInfinity_inv_apply]
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 fun e => hqr (hinj (e.trans hr'.symm))
  have hu0 : u ≠ 0 := fun e => hpq (hinj (by rw [hp', ← hu, e]))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self u
  have hs0 : s ≠ 0 := fun e => hu0 (by simp [hs, e])
  let d : SL(2, ℂ) := ⟨!![s⁻¹, 0; 0, s], by simp [det_fin_two_of, hs0]⟩
  have hd : ∀ z : ℂ, moebiusAtInfinity d (z : OnePoint ℂ) = ((z / u : ℂ) : OnePoint ℂ) := by
    intro z
    rw [moebiusAtInfinity_coe_of_ne (by simp [d, hs0])]
    congr 1
    simp only [moebiusMap, d]
    simp [hs]
    field_simp
  refine ⟨d * h⁻¹, ?_, ?_, ?_⟩
  · rw [moebiusAtInfinity_mul, hp', hd, zero_div]
  · rw [moebiusAtInfinity_mul, ← hu, hd, div_self hu0]
  · rw [moebiusAtInfinity_mul, hr', moebiusAtInfinity_infty, if_pos (by simp [d])]

/-- A matrix fixing `0`, `1` and `∞` is plus or minus the identity. -/
theorem eq_or_eq_neg_one_of_fixed {g : SL(2, ℂ)}
    (h0 : moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : moebiusAtInfinity g ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ))
    (hinf : moebiusAtInfinity g ∞ = ∞) : g = 1 ∨ g = -1 := by
  have hc : g 1 0 = 0 := by
    by_contra hc
    rw [moebiusAtInfinity_infty, if_neg hc] at hinf
    exact OnePoint.coe_ne_infty _ hinf
  have hdet := det_entries g
  rw [hc, mul_zero, sub_zero] at hdet
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  rw [moebiusAtInfinity_coe_of_ne (by simp [hc, hd]), OnePoint.coe_eq_coe] at h0 h1
  simp [moebiusMap, hc, hd] at h0
  have ha : g 0 0 = g 1 1 := by simpa [moebiusMap, hc, h0, div_eq_one_iff_eq hd] using h1
  rw [ha] at hdet
  rcases mul_self_eq_one_iff.1 hdet with h | h
  · refine Or.inl ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, h0, h, ha]
  · refine Or.inr ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, h0, h, ha]

/-- **The action determines the matrix up to sign.** -/
theorem eq_or_eq_neg_of_moebiusAtInfinity_eq {g h : SL(2, ℂ)}
    (e : ∀ p, moebiusAtInfinity g p = moebiusAtInfinity h p) : g = h ∨ g = -h := by
  have hfix : ∀ p, moebiusAtInfinity (h⁻¹ * g) p = p := fun p => by
    rw [moebiusAtInfinity_mul, e, moebiusAtInfinity_inv_apply]
  rcases eq_or_eq_neg_one_of_fixed (hfix _) (hfix _) (hfix _) with h1 | h1
  · exact Or.inl (by rw [← mul_inv_cancel_left h g, h1, mul_one])
  · exact Or.inr (by rw [← mul_inv_cancel_left h g, h1, mul_neg, mul_one])

end Kleinian.Deformation
