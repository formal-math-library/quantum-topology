/-
The eigenvalue of the longitude at a discrete faithful representation of the figure-eight knot.
-/
import Canon.Lemmas.Knot.FigureEightGeometricCurve.Family
import Canon.Lemmas.Knot.PeripheralPairInvariance

/-!
# The longitude at the complete structure

A representation of the group of the figure-eight knot that is injective in `PSL(2, ℂ)` and gives
the meridian the eigenvalue `-1` gives the longitude the eigenvalue `-1` on the same eigenvector:
it is not reducible, as its image would commute, so it is conjugate to a normal form
`(-1, n; 0, -1)`, `(-1, 0; t, -1)` with `n t` a root of Riley's polynomial.  For any representation
with triangular images of a peripheral pair the eigenvalues lie on one of the two factors of the
A-polynomial.

## Main results

* `Knot.FigureEightSurface.longitude_eq_neg_one`: for the presentation with two generators.
* `Knot.FigureEightSurface.longitude_eq_neg_one_of_isPeripheralPair`: for a peripheral pair.
* `Knot.FigureEightSurface.eq_one_or_curve_of_isPeripheralPair`: the two factors.
* `Knot.FigureEightSurface.curve_longitude_meridian`: the surface lies over the second factor.
-/

noncomputable section

open Matrix FigureEightPresentation
open scoped MatrixGroups OnePoint

namespace Knot.FigureEightSurface

open SL2Triangular

/-- A representation that is injective in `PSL(2, ℂ)` and has the meridian `(-1, *; 0, -1)` has
eigenvalue `-1` for the longitude. -/
theorem longitude_eq_neg_one (ρ : Grp →* SL(2, ℂ))
    (hinj : Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ))
    (ha : (ρ a) 1 0 = 0) (ham : (ρ a) 0 0 = -1)
    (hl : (ρ FigureEightPresentation.longitude) 1 0 = 0) :
    (ρ FigureEightPresentation.longitude) 0 0 = -1 := by
  have ha11 : (ρ a) 1 1 = -1 := by
    have h := apply_zero_zero_mul_apply_one_one ha
    rw [ham] at h
    linear_combination -h
  have htr : (ρ b) 0 0 + (ρ b) 1 1 = -2 := by
    have h := conj_trace (ρ (a⁻¹ * b * a * b⁻¹)) (ρ a)
    rw [← map_inv, ← map_mul, ← map_mul, ← b_eq_conj, ham, ha11] at h
    linear_combination h
  have hdet := det_eq (ρ b)
  by_cases hb : (ρ b) 1 0 = 0
  · -- both generators would be parabolic with one fixed point, so they would commute
    have hb0 : (ρ b) 0 0 = -1 := by
      rw [hb, mul_zero, sub_zero] at hdet
      have h2 : ((ρ b) 0 0 + 1) ^ 2 = 0 := by linear_combination (ρ b) 0 0 * htr - hdet
      linear_combination (pow_eq_zero_iff two_ne_zero).1 h2
    have hb1 : (ρ b) 1 1 = -1 := by linear_combination htr - hb0
    refine absurd (hinj ?_) a_mul_b_ne
    simp only [MonoidHom.comp_apply]
    refine congrArg _ (Subtype.ext (Matrix.ext fun i k => ?_))
    show (ρ (a * b) : SL(2, ℂ)) i k = (ρ (b * a) : SL(2, ℂ)) i k
    rw [map_mul, map_mul, coe_mul_apply, coe_mul_apply]
    fin_cases i <;> fin_cases k <;> simp [ha, ham, ha11, hb, hb0, hb1] <;> ring
  · obtain ⟨s, hs⟩ : ∃ s : ℂ, s * (ρ b) 1 0 = -1 - (ρ b) 1 1 :=
      ⟨(-1 - (ρ b) 1 1) / (ρ b) 1 0, div_mul_cancel₀ _ hb⟩
    let P : SL(2, ℂ) := ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩
    let ρ' : Grp →* SL(2, ℂ) := (MulAut.conj P⁻¹).toMonoidHom.comp ρ
    have hρ' : ∀ g i k, (ρ' g) i k = (P⁻¹ * ρ g * P) i k := fun g i k => by
      show (P⁻¹ * ρ g * P⁻¹⁻¹) i k = _
      rw [inv_inv]
    have h00 : ∀ X : SL(2, ℂ), (P⁻¹ * X * P) 0 0 = X 0 0 - s * X 1 0 := by
      intro X
      simp only [coe_mul_apply, inv_apply_zero_zero, inv_apply_zero_one]
      show (1 * X 0 0 + -s * X 1 0) * 1 + (1 * X 0 1 + -s * X 1 1) * 0 = _
      ring
    have h01 : ∀ X : SL(2, ℂ),
        (P⁻¹ * X * P) 0 1 = (X 0 0 - s * X 1 0) * s + (X 0 1 - s * X 1 1) := by
      intro X
      simp only [coe_mul_apply, inv_apply_zero_zero, inv_apply_zero_one]
      show (1 * X 0 0 + -s * X 1 0) * s + (1 * X 0 1 + -s * X 1 1) * 1 = _
      ring
    have h10 : ∀ X : SL(2, ℂ), (P⁻¹ * X * P) 1 0 = X 1 0 := by
      intro X
      simp only [coe_mul_apply, inv_apply_one_zero, inv_apply_one_one]
      show (-0 * X 0 0 + 1 * X 1 0) * 1 + (-0 * X 0 1 + 1 * X 1 1) * 0 = _
      ring
    have h11 : ∀ X : SL(2, ℂ), (P⁻¹ * X * P) 1 1 = X 1 0 * s + X 1 1 := by
      intro X
      simp only [coe_mul_apply, inv_apply_one_zero, inv_apply_one_one]
      show (-0 * X 0 0 + 1 * X 1 0) * s + (-0 * X 0 1 + 1 * X 1 1) * 1 = _
      ring
    have hA : ρ' a = upp (-1) ((ρ a) 0 1) (by norm_num) := by
      refine Matrix.SpecialLinearGroup.ext _ _ fun i k => ?_
      rw [hρ']
      fin_cases i <;> fin_cases k
      · show (P⁻¹ * ρ a * P) 0 0 = -1
        rw [h00, ha, ham]
        ring
      · show (P⁻¹ * ρ a * P) 0 1 = (ρ a) 0 1
        rw [h01, ha, ham, ha11]
        ring
      · show (P⁻¹ * ρ a * P) 1 0 = 0
        rw [h10, ha]
      · show (P⁻¹ * ρ a * P) 1 1 = (-1 : ℂ)⁻¹
        rw [h11, ha, ha11]
        norm_num
    have hB : ρ' b = lop (-1) ((ρ b) 1 0) (by norm_num) := by
      refine Matrix.SpecialLinearGroup.ext _ _ fun i k => ?_
      rw [hρ']
      fin_cases i <;> fin_cases k
      · show (P⁻¹ * ρ b * P) 0 0 = -1
        rw [h00]
        linear_combination htr - hs
      · show (P⁻¹ * ρ b * P) 0 1 = 0
        rw [h01]
        have key : (ρ b) 1 0 *
            (((ρ b) 0 0 - s * (ρ b) 1 0) * s + ((ρ b) 0 1 - s * (ρ b) 1 1)) = 0 := by
          linear_combination ((ρ b) 0 0 - s * (ρ b) 1 0 + 1) * hs - htr - hdet
        exact (mul_eq_zero.1 key).resolve_left hb
      · show (P⁻¹ * ρ b * P) 1 0 = (ρ b) 1 0
        rw [h10]
      · show (P⁻¹ * ρ b * P) 1 1 = (-1 : ℂ)⁻¹
        rw [h11]
        norm_num
        linear_combination hs
    have hrel := congrArg ρ' rel
    simp only [map_mul, map_inv, hA, hB] at hrel
    have hmat := coe_relation (-1 : ℂ) ((ρ a) 0 1) ((ρ b) 1 0) (by norm_num)
    rw [hrel] at hmat
    have hr : riley (-1 : ℂ) ((ρ a) 0 1 * (ρ b) 1 0) = 0 := by
      have h := congrFun (congrFun hmat 1) 0
      simpa [hb] using h
    have hl0 : (ρ' FigureEightPresentation.longitude) 0 0 =
        (ρ FigureEightPresentation.longitude) 0 0 := by
      rw [hρ', h00, hl]
      ring
    rw [← hl0, FigureEightPresentation.longitude]
    simp only [map_mul, map_inv, hA, hB]
    rw [longitude_apply_zero_zero, hr]
    norm_num

/-- Every peripheral pair, read in the presentation with two generators. -/
theorem exists_mulEquiv_of_isPeripheralPair {x : figureEight.toSphere.complement}
    {μ ℓ : FundamentalGroup figureEight.toSphere.complement x}
    (hp : IsPeripheralPair figureEight.toSphere μ ℓ) :
    ∃ j : FundamentalGroup figureEight.toSphere.complement x ≃* Grp,
      (j μ = a ∨ j μ = a⁻¹) ∧
      (j ℓ = FigureEightPresentation.longitude ∨ j ℓ = FigureEightPresentation.longitude⁻¹) := by
  obtain ⟨y, μ', ℓ', hp', j, hjμ, hjℓ⟩ := exists_transport
  obtain ⟨δ, rfl, rfl⟩ := hp.exists_path hp'
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath δ).trans j, hjμ, hjℓ⟩

/-- So it is for every peripheral pair of the knot. -/
theorem longitude_eq_neg_one_of_isPeripheralPair {x : figureEight.toSphere.complement}
    {μ ℓ : FundamentalGroup figureEight.toSphere.complement x}
    (hp : IsPeripheralPair figureEight.toSphere μ ℓ)
    (ρ : FundamentalGroup figureEight.toSphere.complement x →* SL(2, ℂ))
    (hinj : Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ))
    (hμ : (ρ μ) 1 0 = 0) (hℓ : (ρ ℓ) 1 0 = 0) (hm : (ρ μ) 0 0 = -1) : (ρ ℓ) 0 0 = -1 := by
  obtain ⟨E, hjμ, hjℓ⟩ := exists_mulEquiv_of_isPeripheralPair hp
  set ρ' : Grp →* SL(2, ℂ) := ρ.comp E.symm.toMonoidHom
  have hρ : ∀ g, ρ g = ρ' (E g) := fun g => by simp [ρ']
  have hinj' : Function.Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp ρ') :=
    hinj.comp E.symm.injective
  rw [hρ] at hμ hℓ hm ⊢
  have hself : ((-1 : ℂ))⁻¹ = -1 := by norm_num
  obtain ⟨ha, ham⟩ : (ρ' a) 1 0 = 0 ∧ (ρ' a) 0 0 = -1 := by
    rcases hjμ with h | h <;> rw [h] at hμ hm
    · exact ⟨hμ, hm⟩
    · rw [map_inv] at hμ hm
      exact ((APolynomial.FigureEightArtin.inv_apply_iff _ _).1 ⟨hμ, hm⟩).imp id fun h => h.trans hself
  have hl : (ρ' FigureEightPresentation.longitude) 1 0 = 0 := by
    rcases hjℓ with h | h <;> rw [h] at hℓ
    · exact hℓ
    · rw [map_inv, inv_apply_one_zero, neg_eq_zero] at hℓ
      exact hℓ
  have key := longitude_eq_neg_one ρ' hinj' ha ham hl
  rcases hjℓ with h | h <;> rw [h]
  · exact key
  · rw [map_inv]
    exact ((APolynomial.FigureEightArtin.inv_apply_iff _ _).2 ⟨hl, key.trans hself.symm⟩).2

/-- The eigenvalue of the longitude is `1`, or the pair lies on the second factor of the
A-polynomial. -/
theorem eq_one_or_curve_of_isPeripheralPair {x : figureEight.toSphere.complement}
    {μ ℓ : FundamentalGroup figureEight.toSphere.complement x}
    (hp : IsPeripheralPair figureEight.toSphere μ ℓ)
    (ρ : FundamentalGroup figureEight.toSphere.complement x →* SL(2, ℂ))
    (hμ : (ρ μ) 1 0 = 0) (hℓ : (ρ ℓ) 1 0 = 0) :
    (ρ ℓ) 0 0 = 1 ∨ curve ((ρ ℓ) 0 0) ((ρ μ) 0 0) = 0 := by
  obtain ⟨E, hjμ, hjℓ⟩ := exists_mulEquiv_of_isPeripheralPair hp
  set ρ' : Grp →* SL(2, ℂ) := ρ.comp E.symm.toMonoidHom
  have hρ : ∀ g, ρ g = ρ' (E g) := fun g => by simp [ρ']
  rw [hρ] at hμ hℓ
  rw [hρ ℓ, hρ μ]
  have ha : (ρ' a) 1 0 = 0 := by
    rcases hjμ with h | h <;> rw [h] at hμ
    · exact hμ
    · rwa [map_inv, inv_apply_one_zero, neg_eq_zero] at hμ
  have hl : (ρ' FigureEightPresentation.longitude) 1 0 = 0 := by
    rcases hjℓ with h | h <;> rw [h] at hℓ
    · exact hℓ
    · rwa [map_inv, inv_apply_one_zero, neg_eq_zero] at hℓ
  have ha0 : (ρ' a) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one (apply_zero_zero_mul_apply_one_one ha)
  have hl0 : (ρ' FigureEightPresentation.longitude) 0 0 ≠ 0 :=
    left_ne_zero_of_mul_eq_one (apply_zero_zero_mul_apply_one_one hl)
  have key := eq_one_or_curve_eq_zero ρ' ha hl
  have hμ' : (ρ' a⁻¹) 0 0 = ((ρ' a) 0 0)⁻¹ := by rw [map_inv, inv_apply_zero_zero_eq_inv ha]
  have hℓ' : (ρ' FigureEightPresentation.longitude⁻¹) 0 0 =
      ((ρ' FigureEightPresentation.longitude) 0 0)⁻¹ := by
    rw [map_inv, inv_apply_zero_zero_eq_inv hl]
  rcases hjμ with e | e <;> rcases hjℓ with e' | e' <;> rw [e, e']
  · exact key
  · rwa [hℓ', inv_eq_one, APolynomial.FigureEightArtin.curve_inv_left hl0]
  · rwa [hμ', APolynomial.FigureEightArtin.curve_inv_right _ ha0]
  · rwa [hμ', hℓ', inv_eq_one, APolynomial.FigureEightArtin.curve_inv_left hl0,
      APolynomial.FigureEightArtin.curve_inv_right _ ha0]

/-- The pairs of the surface lie on the second factor. -/
theorem curve_longitude_meridian {p : Surface} (hp : proj p ≠ ∞) (h0 : meridian p ≠ 0) :
    curve (FigureEightSurface.longitude p) (meridian p) = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_point hp
  rw [meridian_point] at h0 ⊢
  rw [longitude_point, longitudeValue, longitudePoly, curve]
  rw [poly] at hc
  field_simp
  linear_combination (c.1 ^ 4 - 1) ^ 2 * hc

end Knot.FigureEightSurface

end
