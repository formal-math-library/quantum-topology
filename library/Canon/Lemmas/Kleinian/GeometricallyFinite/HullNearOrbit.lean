/-
Geodesic segments between orbit points of a geometrically finite group.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.Walls
import Canon.Lemmas.Kleinian.HullChords

/-!
# Segments between orbit points

Let a discrete group be geometrically finite on a closed invariant set with two points. A geodesic
segment between two points of the orbit of the base point is at bounded distance from a segment
between two chord points, whose points are near chords. As chord points are near the orbit or are
moved little by a parabolic element of a cusp, the same holds of the points of the segment.

## Main results

* `Kleinian.exists_dist_chords_le_of_between`: segments between orbit points are near chords.
* `Kleinian.IsGeometricallyFiniteOn.exists_segment_dist_le_or_dist_smul_lt`: they are near the
  orbit or thin.
-/

noncomputable section

open Set Matrix
open scoped MatrixGroups
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_pos
  minkowskiPairing_add_left minkowskiPairing_add_right minkowskiPairing_smul_left
  minkowskiPairing_smul_right)
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace Kleinian

/-- Points within distance `R` of `X` pair with any point at most `2 exp R` times as much. -/
theorem pairing_le_two_mul_exp_mul {X X' Y : Hyperbolic.UpperHalfSpace} {R : ℝ}
    (h : dist X X' ≤ R) :
    minkowskiPairing (sheetVector X') (sheetVector Y) ≤
      2 * Real.exp R * minkowskiPairing (sheetVector X) (sheetVector Y) := by
  rw [← cosh_dist_eq_pairing, ← cosh_dist_eq_pairing, Real.cosh_eq, Real.cosh_eq]
  have hR : 0 ≤ R := dist_nonneg.trans h
  have h1 : Real.exp (dist X' Y) ≤ Real.exp R * Real.exp (dist X Y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [dist_triangle_left X' Y X])
  have h2 : Real.exp (-dist X' Y) ≤ Real.exp (dist X' Y) :=
    Real.exp_le_exp.2 (by linarith [dist_nonneg (x := X') (y := Y)])
  nlinarith [mul_pos (Real.exp_pos R) (Real.exp_pos (-dist X Y))]

/-- Combinations of nearby pairs of points with equal coefficients are near each other. -/
theorem exists_sheetVector_eq_smul_and_cosh_dist_le {X Y X' Y' p : Hyperbolic.UpperHalfSpace}
    {R a b : ℝ} (hX : dist X X' ≤ R) (hY : dist Y Y' ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : sheetVector p = a • sheetVector X + b • sheetVector Y) :
    ∃ (q : Hyperbolic.UpperHalfSpace) (s : ℝ), 0 < s ∧
      sheetVector q = s • (a • sheetVector X' + b • sheetVector Y') ∧
      Real.cosh (dist p q) ≤ 4 * Real.exp R ^ 2 := by
  set u := a • sheetVector X' + b • sheetVector Y'
  set K := 2 * Real.exp R
  have hK : 0 < K := by positivity
  have hpp := sheetVector_self p
  rw [hp] at hpp
  simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
    minkowskiPairing_smul_right, sheetVector_self,
    minkowskiPairing_comm (sheetVector Y) (sheetVector X)] at hpp
  have hXY : minkowskiPairing (sheetVector X) (sheetVector Y) ≤
      K ^ 2 * minkowskiPairing (sheetVector X') (sheetVector Y') := by
    have h1 := pairing_le_two_mul_exp_mul (X := X') (X' := X) (Y := Y) (dist_comm X X' ▸ hX)
    have h2 := pairing_le_two_mul_exp_mul (X := Y') (X' := Y) (Y := X') (dist_comm Y Y' ▸ hY)
    rw [minkowskiPairing_comm (sheetVector Y) (sheetVector X'),
      minkowskiPairing_comm (sheetVector Y') (sheetVector X')] at h2
    calc _ ≤ K * minkowskiPairing (sheetVector X') (sheetVector Y) := h1
      _ ≤ K * (K * minkowskiPairing (sheetVector X') (sheetVector Y')) :=
          mul_le_mul_of_nonneg_left h2 hK.le
      _ = _ := by ring
  have hK1 : 1 ≤ K ^ 2 := by
    have := Real.one_le_exp (dist_nonneg.trans hX)
    nlinarith
  set N := a ^ 2 + b ^ 2 + 2 * a * b * minkowskiPairing (sheetVector X') (sheetVector Y') with hN
  have hN1 : 1 ≤ K ^ 2 * N := by
    nlinarith [mul_le_mul_of_nonneg_left hXY (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left hK1 (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have hN0 : 0 < N := by nlinarith
  have huu : minkowskiPairing u u = N := by
    simp only [u, minkowskiPairing_add_left, minkowskiPairing_add_right,
      minkowskiPairing_smul_left, minkowskiPairing_smul_right, sheetVector_self, hN,
      minkowskiPairing_comm (sheetVector Y') (sheetVector X')]
    ring
  set s := (Real.sqrt N)⁻¹
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hN0)
  obtain ⟨q, hq⟩ : ∃ q, sheetVector q = s • u := by
    refine exists_sheetVector_eq ?_ ?_
    · rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, huu, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hN0.le, inv_mul_cancel₀ hN0.ne']
    · show 0 < s * (a * sheetVector X' 0 + b * sheetVector Y' 0)
      refine mul_pos hs ?_
      have hX0 := sheetVector_zero_pos X'
      have hY0 := sheetVector_zero_pos Y'
      rcases ha.eq_or_lt with rfl | ha'
      · have hb' : 0 < b := hb.lt_of_ne fun e => by subst e; simp at hpp
        positivity
      · positivity
  refine ⟨q, s, hs, hq, ?_⟩
  have hB : minkowskiPairing (sheetVector p) u ≤ K := by
    have hh : ∀ Z Z' : Hyperbolic.UpperHalfSpace, dist Z Z' ≤ R →
        minkowskiPairing (sheetVector p) (sheetVector Z') ≤
          K * minkowskiPairing (sheetVector p) (sheetVector Z) := fun Z Z' h => by
      rw [minkowskiPairing_comm (sheetVector p), minkowskiPairing_comm (sheetVector p)]
      exact pairing_le_two_mul_exp_mul h
    simp only [u, minkowskiPairing_add_right, minkowskiPairing_smul_right]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hh X X' hX) ha)
      (mul_le_mul_of_nonneg_left (hh Y Y' hY) hb)).trans_eq ?_
    have := sheetVector_self p
    conv_rhs => rw [← mul_one K, ← this]; arg 2; arg 2; rw [hp]
    rw [minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_smul_right]
    ring
  have hsK : s ≤ K := by
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 hN0)]
    refine (Real.one_le_sqrt.2 hN1).trans_eq ?_
    rw [Real.sqrt_mul' _ hN0.le, Real.sqrt_sq hK.le]
  rw [cosh_dist_eq_pairing, hq, minkowskiPairing_smul_right]
  refine (mul_le_mul_of_nonneg_left hB hs.le).trans ?_
  calc s * K ≤ K * K := mul_le_mul_of_nonneg_right hsK hK.le
    _ = _ := by ring

/-- A distance with bounded hyperbolic cosine is bounded. -/
theorem dist_le_two_mul_of_cosh_le {a K : ℝ} (h : Real.cosh a ≤ K) : a ≤ 2 * K := by
  rw [Real.cosh_eq] at h
  linarith [Real.add_one_le_exp a, Real.exp_pos (-a)]

/-- Segments between orbit points of the base point stay near the chords of an invariant set. -/
theorem exists_dist_chords_le_of_between {Γ : Subgroup SL(2, ℂ)} {Λ : Set (OnePoint ℂ)}
    (hinv : ∀ γ ∈ Γ, ∀ x ∈ Λ, moebiusAtInfinity γ x ∈ Λ) (htwo : Λ.Nontrivial) :
    ∃ R, ∀ γ ∈ Γ, ∀ p, dist basePoint p + dist p (γ • basePoint) = dist basePoint (γ • basePoint) →
      ∃ q ∈ chords Λ, dist p q ≤ R := by
  obtain ⟨x, hx, y, hy, hxy⟩ := htwo
  obtain ⟨o, ho, s, hs, hos⟩ :=
    exists_mem_chords_sheetVector_eq hx hy hxy one_pos one_pos
  set R := dist basePoint o
  refine ⟨2 * (4 * Real.exp R ^ 2) + 2 * 3, fun γ hγ p hp => ?_⟩
  obtain ⟨a, b, ha, hb, hpv⟩ := exists_sheetVector_eq_add_of_between hp
  obtain ⟨q, t, ht, hqv, hpq⟩ := exists_sheetVector_eq_smul_and_cosh_dist_le
    (le_refl R) (dist_smul γ basePoint o).le ha hb hpv
  obtain ⟨u, hu, v, hv, α, β, hα, hβ, hov⟩ :=
    exists_sheetVector_eq_add_of_mem_chords (smul_mem_chords ho fun z hz => hinv γ hγ z hz)
  rw [hos, hov] at hqv
  have hq4 : sheetVector q = ∑ k, ![t * a * s, t * a * s, t * b * α, t * b * β] k •
      sphereNullVector (toIdealSphere (![x, y, u, v] k)) := by
    rw [hqv, Fin.sum_univ_four]
    simp only [Matrix.cons_val, one_smul, smul_add, smul_smul]
    module
  obtain ⟨r, hr, hqr⟩ := exists_mem_chords_cosh_dist_le
    (fun k => by fin_cases k <;> assumption) (fun k => by fin_cases k <;> simp <;> positivity) hq4
  exact ⟨r, hr, (dist_triangle p q r).trans (add_le_add
    (dist_le_two_mul_of_cosh_le hpq) (dist_le_two_mul_of_cosh_le hqr))⟩

/-- The displacement by a parabolic element grows at most exponentially with the distance. -/
theorem cosh_dist_parabolic_smul_sub_one_le {σ : SL(2, ℂ)}
    (hpar : (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) {x : OnePoint ℂ}
    (hfix : moebiusAtInfinity σ x = x) (p q : Hyperbolic.UpperHalfSpace) :
    Real.cosh (dist p (σ • p)) - 1 ≤
      Real.exp (2 * dist p q) * (Real.cosh (dist q (σ • q)) - 1) := by
  obtain ⟨g, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity σ (moebiusAtInfinity g OnePoint.infty) =
    moebiusAtInfinity g OnePoint.infty at hfix
  rw [cosh_dist_parabolic_smul hpar hfix, cosh_dist_parabolic_smul hpar hfix,
    add_sub_cancel_left, add_sub_cancel_left]
  have hp := (g⁻¹ • p).t_pos
  have hq := (g⁻¹ • q).t_pos
  have h := t_le_mul_exp_dist (g⁻¹ • q) (g⁻¹ • p)
  rw [dist_smul, dist_comm] at h
  have h2 : (g⁻¹ • q).t ^ 2 ≤ (g⁻¹ • p).t ^ 2 * Real.exp (2 * dist p q) := by
    rw [two_mul, Real.exp_add, ← sq, ← mul_pow]
    exact pow_le_pow_left₀ hq.le h 2
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (Complex.normSq_nonneg
    ((g⁻¹ * σ * g) 0 0 * (g⁻¹ * σ * g) 0 1))]

/-- **Segments between orbit points are near the orbit or in the cusps.** -/
theorem IsGeometricallyFiniteOn.exists_segment_dist_le_or_dist_smul_lt {Γ : Subgroup SL(2, ℂ)}
    [DiscreteTopology Γ] {Λ X : Set (OnePoint ℂ)} (hGF : IsGeometricallyFiniteOn Γ Λ X)
    (hΛ : IsClosed Λ) (hinv : ∀ γ ∈ Γ, ∀ x ∈ Λ, moebiusAtInfinity γ x ∈ Λ) (htwo : Λ.Nontrivial)
    {τ : OnePoint ℂ → SL(2, ℂ)}
    (hτ : ∀ x ∈ X, τ x ∈ Γ ∧ (τ x : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (τ x) x = x)
    {η : ℝ} (hη : 0 < η) :
    ∃ C, ∀ γ ∈ Γ, ∀ p,
      dist basePoint p + dist p (γ • basePoint) = dist basePoint (γ • basePoint) →
      (∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C) ∨
        ∃ x ∈ X, ∃ h ∈ Γ, dist p ((h * τ x * h⁻¹) • p) < η := by
  obtain ⟨R, hR⟩ := exists_dist_chords_le_of_between hinv htwo
  have hm : 1 < 1 + (Real.cosh η - 1) * Real.exp (-(2 * R)) :=
    lt_add_of_pos_right _ (mul_pos (sub_pos.2 (Real.one_lt_cosh.2 hη.ne')) (Real.exp_pos _))
  set η' := Real.arcosh (1 + (Real.cosh η - 1) * Real.exp (-(2 * R)))
  have hη' : 0 < η' := Real.arcosh_pos hm
  obtain ⟨C, hC⟩ := hGF.exists_dist_le_or_dist_smul_lt hΛ hinv hτ hη'
  refine ⟨C + R, fun γ hγ p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := hR γ hγ p hp
  rcases hC q hq with ⟨δ, hδ, hd⟩ | ⟨x, hx, h, hh, hd⟩
  · exact Or.inl ⟨δ, hδ, (dist_triangle _ q _).trans (add_le_add hd (dist_comm p q ▸ hpq))⟩
  · refine Or.inr ⟨x, hx, h, hh, ?_⟩
    obtain ⟨-, hpar, hfix⟩ := hτ x hx
    have hpar' : ((h * τ x * h⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
      simpa using (isParabolic_conj_iff' h⁻¹ (τ x)).2 hpar
    have hfix' : moebiusAtInfinity (h * τ x * h⁻¹) (moebiusAtInfinity h x) =
        moebiusAtInfinity h x := by
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hfix]
    have hle := cosh_dist_parabolic_smul_sub_one_le hpar' hfix' p q
    have hcd : Real.cosh (dist q ((h * τ x * h⁻¹) • q)) <
        1 + (Real.cosh η - 1) * Real.exp (-(2 * R)) := by
      rw [← Real.cosh_arcosh hm.le, Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hη']
      exact hd
    have hexp : Real.exp (2 * dist p q) * Real.exp (-(2 * R)) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith)
    have hlt : Real.cosh (dist p ((h * τ x * h⁻¹) • p)) < Real.cosh η := by
      nlinarith [Real.exp_pos (2 * dist p q), Real.exp_pos (-(2 * R)),
        mul_le_mul_of_nonneg_left hexp (sub_nonneg.2 (Real.one_le_cosh η))]
    rwa [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hη] at hlt

end Kleinian
