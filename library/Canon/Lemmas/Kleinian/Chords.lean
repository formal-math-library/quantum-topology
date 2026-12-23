/-
Chords of a closed set of the Riemann sphere.
-/
import Canon.Lemmas.Kleinian.ConicalCriterion

/-!
# Chords

The chords of a set `J` of the Riemann sphere are the geodesics of hyperbolic space with both
ends in `J`; their union lies in the convex hull of `J` and serves as a wall.  A geodesic whose
ends are separated by a closed set meets a chord of that set.

## Main results

* `Kleinian.chords`: the union of the chords.
* `Kleinian.smul_mem_chords`: equivariance.
* `Kleinian.normSq_add_sq_le_of_mem_chords`: chords of a set in a disc lie in its hemisphere.
* `Kleinian.exists_axis_mem_chords`: a closed set separating `0` from `∞` has a chord meeting the
  vertical axis.
-/

open Filter Topology Matrix Complex
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The union of the geodesics with both ends in `J`. -/
def chords (J : Set (OnePoint ℂ)) : Set UpperHalfSpace :=
  {p | ∃ (g : SL(2, ℂ)) (t : ℝ) (ht : 0 < t),
    SpecialLinearGroup.toGL g • ((0 : ℂ) : OnePoint ℂ) ∈ J ∧
      SpecialLinearGroup.toGL g • (OnePoint.infty : OnePoint ℂ) ∈ J ∧
      g • UpperHalfSpace.mk 0 t ht = p}

/-- A matrix carries chords to chords. -/
theorem smul_mem_chords {J J' : Set (OnePoint ℂ)} {γ : SL(2, ℂ)} {p : UpperHalfSpace}
    (hp : p ∈ chords J) (hJ : ∀ x ∈ J, SpecialLinearGroup.toGL γ • x ∈ J') :
    γ • p ∈ chords J' := by
  obtain ⟨g, t, ht, h0, h1, rfl⟩ := hp
  exact ⟨γ * g, t, ht, by rw [map_mul, mul_smul]; exact hJ _ h0,
    by rw [map_mul, mul_smul]; exact hJ _ h1, mul_smul _ _ _⟩

/-- Chords of a subset of a disc about `0` lie under the hemisphere over it. -/
theorem normSq_add_sq_le_of_mem_chords {J : Set (OnePoint ℂ)} {R : ℝ}
    (hJ : ∀ x ∈ J, ∃ w : ℂ, x = (w : OnePoint ℂ) ∧ ‖w‖ ≤ R) {p : UpperHalfSpace}
    (hp : p ∈ chords J) : normSq p.z + p.t ^ 2 ≤ R ^ 2 := by
  obtain ⟨g, t, ht, h0, h1, rfl⟩ := hp
  obtain ⟨w, hw, hwR⟩ := hJ _ h0
  obtain ⟨v, hv, hvR⟩ := hJ _ h1
  rw [toGL_smul_coe, mul_zero, mul_zero, zero_add, zero_add] at hw
  rw [toGL_smul_infty] at hv
  have hd : g 1 1 ≠ 0 := fun e => by simp [e] at hw
  have hc : g 1 0 ≠ 0 := fun e => by simp [e] at hv
  rw [if_neg hd, OnePoint.coe_eq_coe] at hw
  rw [if_neg hc, OnePoint.coe_eq_coe] at hv
  have hb : normSq (g 0 1) ≤ R ^ 2 * normSq (g 1 1) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← hw, norm_div, div_le_iff₀ (norm_pos_iff.2 hd)] at hwR
    exact hwR
  have ha : normSq (g 0 0) ≤ R ^ 2 * normSq (g 1 0) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← hv, norm_div, div_le_iff₀ (norm_pos_iff.2 hc)] at hvR
    exact hvR
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  set q := UpperHalfSpace.mk 0 t ht with hq
  have hN := denom_pos g q
  have hNe : denom g q = normSq (g 1 1) + normSq (g 1 0) * t ^ 2 := by simp [denom, hq]
  have key : normSq (g 0 1 * (starRingEnd ℂ) (g 1 1) +
      g 0 0 * (starRingEnd ℂ) (g 1 0) * (t : ℂ) ^ 2) + t ^ 2 =
      (normSq (g 0 0) * t ^ 2 + normSq (g 0 1)) * denom g q := by
    have h1 : ((normSq (g 0 1 * (starRingEnd ℂ) (g 1 1) +
        g 0 0 * (starRingEnd ℂ) (g 1 0) * (t : ℂ) ^ 2) + t ^ 2 : ℝ) : ℂ) =
        (((normSq (g 0 0) * t ^ 2 + normSq (g 0 1)) * denom g q : ℝ) : ℂ) := by
      rw [hNe]
      push_cast
      simp only [← mul_conj, map_add, map_mul, map_pow, conj_ofReal, conj_conj]
      have h2 := congrArg (starRingEnd ℂ) hdet
      simp only [map_sub, map_mul, map_one] at h2
      linear_combination (-(t : ℂ) ^ 2 * ((starRingEnd ℂ) (g 0 0) * (starRingEnd ℂ) (g 1 1) -
        (starRingEnd ℂ) (g 0 1) * (starRingEnd ℂ) (g 1 0))) * hdet - (t : ℂ) ^ 2 * h2
    exact_mod_cast h1
  rw [smul_z, smul_t, normSq_div, normSq_ofReal]
  simp only [hq, mk_z, mk_t, mul_zero, zero_add] at key ⊢
  rw [← hq] at key ⊢
  rw [div_pow, ← sq, ← add_div, key, div_le_iff₀ (by positivity), sq (denom g q), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN.le
  rw [hNe]
  nlinarith [sq_nonneg t]

/-- **A separating closed set has a chord across the axis**: if the closed set `J` contains
neither `0` nor `∞` and meets every connected set that contains both, then some point of the
vertical axis lies on a chord of `J`. -/
theorem exists_axis_mem_chords {J : Set (OnePoint ℂ)}
    (h0 : ((0 : ℂ) : OnePoint ℂ) ∉ J) (hinf : (OnePoint.infty : OnePoint ℂ) ∉ J)
    (hsep : ∀ S : Set (OnePoint ℂ), IsPreconnected S → ((0 : ℂ) : OnePoint ℂ) ∈ S →
      (OnePoint.infty : OnePoint ℂ) ∈ S → (S ∩ J).Nonempty) :
    ∃ (t : ℝ) (ht : 0 < t), UpperHalfSpace.mk 0 t ht ∈ chords J := by
  have hray : ∀ σ : ℝ, |σ| = 1 → ∃ r : ℝ, 0 < r ∧ (((σ * r : ℝ) : ℂ) : OnePoint ℂ) ∈ J := by
    intro σ hσ
    set f : ℝ → OnePoint ℂ := fun r => (((σ * r : ℝ) : ℂ) : OnePoint ℂ) with hf
    have hfc : Continuous f :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const_mul σ))
    have hlim : Tendsto f atTop (𝓝 OnePoint.infty) := by
      rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨M, hM⟩ := hs.isBounded.exists_norm_le
      filter_upwards [eventually_gt_atTop M, eventually_ge_atTop 0] with r hr hr0
      refine Or.inl ⟨((σ * r : ℝ) : ℂ), fun hmem => ?_, rfl⟩
      have := hM _ hmem
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_nonneg hr0] at this
      linarith
    have hS : IsPreconnected (insert OnePoint.infty (f '' Set.Ici 0)) :=
      (isPreconnected_Ici.image f hfc.continuousOn).subset_closure (Set.subset_insert _ _)
        (Set.insert_subset (mem_closure_of_tendsto hlim
          ((eventually_ge_atTop 0).mono fun r hr => Set.mem_image_of_mem f hr)) subset_closure)
    obtain ⟨x, hx, hxJ⟩ := hsep _ hS
      (Or.inr ⟨0, Set.self_mem_Ici, by simp [hf]⟩) (Or.inl rfl)
    rcases hx with rfl | ⟨r, hr, rfl⟩
    · exact absurd hxJ hinf
    · refine ⟨r, lt_of_le_of_ne hr fun e => h0 ?_, hxJ⟩
      simpa [hf, ← e] using hxJ
  obtain ⟨a, ha, haJ⟩ := hray 1 abs_one
  obtain ⟨b, hb, hbJ⟩ := hray (-1) (by simp)
  rw [one_mul] at haJ
  rw [neg_mul, one_mul] at hbJ
  have hab : 0 < a + b := by linarith
  set s : ℝ := Real.sqrt (Real.sqrt (b / a)) with hs
  have hba : 0 < b / a := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 (Real.sqrt_pos.2 hba)
  have hs4 : s ^ 4 * a = b := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hba.le, div_mul_cancel₀ _ ha.ne']
  set k : ℝ := (Real.sqrt (a + b))⁻¹ with hk
  have hk2 : k * k * (a + b) = 1 := by
    rw [hk, ← mul_inv, Real.mul_self_sqrt hab.le, inv_mul_cancel₀ hab.ne']
  have hk0 : k ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 hab)
  let g : SL(2, ℂ) := ⟨!![((k * a * s : ℝ) : ℂ), ((-(k * b / s) : ℝ) : ℂ);
    ((k * s : ℝ) : ℂ), ((k / s : ℝ) : ℂ)], by
      rw [det_fin_two_of, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.ofReal_eq_one]
      field_simp
      linear_combination hk2⟩
  have e : g 0 0 = ((k * a * s : ℝ) : ℂ) ∧ g 0 1 = ((-(k * b / s) : ℝ) : ℂ) ∧
      g 1 0 = ((k * s : ℝ) : ℂ) ∧ g 1 1 = ((k / s : ℝ) : ℂ) := ⟨rfl, rfl, rfl, rfl⟩
  have hsne := hs0.ne'
  refine ⟨(g • basePoint).t, (g • basePoint).t_pos, g, 1, one_pos, ?_, ?_, ?_⟩
  · rw [toGL_smul_coe, e.1, e.2.1, e.2.2.1, e.2.2.2, mul_zero, mul_zero, zero_add, zero_add,
      if_neg (Complex.ofReal_ne_zero.2 (div_ne_zero hk0 hsne)), ← Complex.ofReal_div]
    convert hbJ using 3
    field_simp
  · rw [toGL_smul_infty, e.1, e.2.2.1,
      if_neg (Complex.ofReal_ne_zero.2 (mul_ne_zero hk0 hsne)), ← Complex.ofReal_div]
    convert haJ using 3
    field_simp
  · rw [show UpperHalfSpace.mk 0 1 one_pos = basePoint from rfl]
    refine UpperHalfSpace.ext ?_ rfl
    rw [smul_z, e.1, e.2.1, e.2.2.1, e.2.2.2, mk_z]
    simp only [basePoint_z, basePoint_t, mul_zero, zero_add, Complex.conj_ofReal, one_pow,
      Complex.ofReal_one, mul_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_div,
      Complex.ofReal_eq_zero, div_eq_zero_iff]
    left
    field_simp
    linear_combination k ^ 2 * hs4

end Kleinian
