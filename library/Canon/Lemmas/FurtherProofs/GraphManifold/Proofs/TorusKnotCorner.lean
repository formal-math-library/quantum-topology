/-
L-spaces with three exceptional fibres that are surgeries on torus knots.
-/
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.Manifold3.TorusKnotSurgery.LensSurgery
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.KnotNoLSpace
import Canon.Lemmas.FurtherProofs.GraphManifold.SlopeMoves
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# Corners of the region of L-spaces with three exceptional fibres

The surgery of slope `p q - 1` on the torus knot of type `(p, q)` is a lens space.  So the surgery
of slope `p q - p - q`, which is twice the genus less one, is an L-space as well.  It has three
exceptional fibres, the first of them of multiplicity `p + q`.

## Main results

* `GraphManifold.isGreatest_coeff_of_torusKnot`: the degree of the Alexander polynomial of a torus
  knot.
* `GraphManifold.not_noSmallLSpace_corner`: the L-spaces with three exceptional fibres.
-/

open Manifold3 Metric
open scoped Manifold ContDiff LaurentPolynomial

namespace FurtherProofs.GraphManifold

/-- The degree of the normalised Alexander polynomial of a torus knot. -/
theorem isGreatest_coeff_of_torusKnot {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : Int.gcd p q = 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial (Knot.torusKnot p q hpq).complement Δ) {g : ℤ}
    (hg : 2 * g = (p - 1) * (q - 1)) : IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g := by
  refine isGreatest_coeff_of_isTorusCurve (K := Knot.SphereTube.greatCircle) (Δ := 1) (g := 0)
    ((Knot.SphereTube.isZeroFramed_iff_sphereLinkingNumber_eq_zero _).2
      (Knot.SphereTube.sphereLinkingNumber_corePair_tube 0)) hp hq (by simpa using hpq)
    (Knot.SphereTube.torusKnot_apply_eq_tube p q hpq) ⟨?_, map_one _, by simp⟩ hΔ
    isGreatest_coeff_one (by linarith)
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  exact (Alexander.isAlexanderPolynomial_unknot_complement_iff 1).2 isUnit_one

/-- **The L-spaces with three exceptional fibres that are surgeries on torus knots** of slope
`2 g - 1`, where `g` is the genus. -/
theorem not_noSmallLSpace_corner {x m x' m' : ℕ} (hx : 0 < x) (hx' : x' < m')
    (h : x' * m = x * m' + 1) : ¬ NoSmallLSpace ![1 / (m + m'), x / m, -(x' / m')] := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at h
  have hm : 2 ≤ m := by nlinarith
  have hm' : 2 ≤ m' := by
    by_contra hcon
    obtain rfl : x' = 0 := by omega
    simp at h
  have h' : (x' : ℤ) * m = x * m' + 1 := mod_cast h
  have hgcd : Int.gcd m' m = 1 := Int.isCoprime_iff_gcd_eq_one.1 ⟨-x, x', by linarith⟩
  have hodd : ¬ (Even (m : ℤ) ∧ Even (m' : ℤ)) := by
    rintro ⟨⟨a, ha⟩, b, hb⟩
    rw [ha, hb] at h'
    have h1 : 2 * (x' * a - x * b) = 1 := by linear_combination h'
    omega
  -- the degree of the Alexander polynomial
  obtain ⟨g, hg⟩ : Even (((m' : ℤ) - 1) * (m - 1)) := by
    rw [Int.even_mul, Int.even_sub_one, Int.even_sub_one]
    tauto
  have hg1 : (1 : ℤ) ≤ m' * m - m' - m := by
    by_contra hcon
    have h2 : m = 2 := by nlinarith
    have h3 : m' = 2 := by nlinarith
    exact hodd (by simp [h2, h3])
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement
    (Knot.torusKnot m' m hgcd)
  -- the lens space
  obtain ⟨T, hT, hTo, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    (Knot.torusKnot m' m hgcd) isOpen_univ (Set.subset_univ _)
  have hE := isKnotExterior_torusKnot hgcd (u := x) (v := x') (by linarith)
    (S := ⟨!![-m, m'; -x, x'], by rw [Matrix.det_fin_two_of]; linarith⟩)
    (G := ⟨!![-m', m; x', -x], by rw [Matrix.det_fin_two_of]; linarith⟩)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  have hB (k : ℤ) : (!![0, 1; -1, (m' * m : ℤ)]).mulVec
      ((!![k, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).col 0) = ![1, m' * m - k] := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
      ring
  have hd (k : ℤ) : (!![k, 1; 1, 0]).det = -1 := by
    rw [Matrix.det_fin_two_of]
    ring
  obtain ⟨Y, _, _, _, _, o, hY, hYL⟩ := hE.exists_surgery hT hTo (B := ⟨_, hd 1⟩) (hB 1)
  obtain ⟨f⟩ := TorusKnotSurgery.nonempty_homeomorph_lensSpace hgcd hT hTo
    (P := m' * m - 1) (Q := 1) (by norm_num) (by omega)
    (TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hY)
  have hL : HeegaardFloer.IsLSpace Y := by
    refine Knot.isLSpace_lensSpace_of_homeomorph (by omega) ?_ f.symm
    rw [one_mul, Int.natAbs_of_nonneg (by omega)]
    exact IsCoprime.pow_right ⟨-1, m, by ring⟩
  -- the surgery with three exceptional fibres
  refine fun hN => (((hE.noLSpace_iff (by omega) (hB 1) (fun hc => hYL.1 hc hL) hΔ
    (isGreatest_coeff_of_torusKnot (by omega) hm0 hgcd hΔ (by linarith)) (by omega) one_pos
    (B := ⟨_, hd (m' + m)⟩) (hB (m' + m))).not.2 (by linarith))) fun Z _ _ hZ => hN Z ?_
  have hI : IsSmallSeifert ![-(1 / (m + m')), -(x / m), x' / m'] Z := by
    have h0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm0
    have h0' : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h1 : (m : ℚ) + m' ≠ 0 := by positivity
    refine ⟨_, _, _, ?_, ?_, ?_, hZ⟩
    · simp [Gluing.HasSlope]
      field_simp
      ring
    · simp [Gluing.HasSlope, mul_div_cancel₀ _ h0]
    · simp [Gluing.HasSlope, mul_div_cancel₀ _ h0']
  convert hI.neg using 1
  simp

end FurtherProofs.GraphManifold
