/-
The sign of `det (Φ - 1)` for the monodromy `Φ` of a family of periodic linear equations in the
plane without periodic solutions.
-/
import Canon.Lemmas.Analysis.BoundedLinearEquation
import Canon.Lemmas.Analysis.LinearEquationLine
import Mathlib.Analysis.Complex.Basic

/-!
# Monodromy of periodic linear equations in the plane

For `ω` continuous of period one with values in the real linear maps of the plane, let `G` solve
`G' = ω G`, `G 0 = 1`.  If `ξ' = ω ξ` has no periodic solution but zero, then `G 1 - 1` is
injective, and along a continuous family of such equations the sign of its determinant is
constant.

## Main results

* `FarFloer.Taubes.planeDet_mul_pos`: the constant sign.
* `FarFloer.Taubes.planeDet_sub_one_nonneg`: it is not negative for a complex linear equation.
-/

open Set Filter Topology

noncomputable section

namespace FarFloer.Taubes

/-- The determinant of a real linear map of the plane. -/
def planeDet (L : ℂ →L[ℝ] ℂ) : ℝ :=
  (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re

theorem apply_eq_re_im (L : ℂ →L[ℝ] ℂ) (z : ℂ) : L z = z.re • L 1 + z.im • L Complex.I := by
  have h : z = z.re • (1 : ℂ) + z.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul]

/-- A map of determinant zero kills a non-zero vector. -/
theorem exists_apply_eq_zero {L : ℂ →L[ℝ] ℂ} (h : planeDet L = 0) : ∃ z, z ≠ 0 ∧ L z = 0 := by
  unfold planeDet at h
  have key : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → x * (L 1).re + y * (L Complex.I).re = 0 →
      x * (L 1).im + y * (L Complex.I).im = 0 → ∃ z, z ≠ 0 ∧ L z = 0 := by
    intro x y hxy h1 h2
    refine ⟨⟨x, y⟩, fun h0 => ?_, ?_⟩
    · rcases hxy with hx | hy
      · exact hx (by simpa using congrArg Complex.re h0)
      · exact hy (by simpa using congrArg Complex.im h0)
    · rw [apply_eq_re_im]
      apply Complex.ext <;> simpa
  by_cases h0 : (L Complex.I).re = 0 ∧ (L 1).re = 0
  · by_cases h1 : (L Complex.I).im = 0 ∧ (L 1).im = 0
    · exact key 1 0 (Or.inl one_ne_zero) (by simp [h0]) (by simp [h1])
    · refine key (L Complex.I).im (-(L 1).im) ?_ (by simp [h0]) (by ring)
      simpa [or_iff_not_imp_left] using h1
  · refine key (L Complex.I).re (-(L 1).re) ?_ (by ring) ?_
    · simpa [or_iff_not_imp_left] using h0
    · linear_combination -h

theorem continuous_planeDet : Continuous planeDet := by
  unfold planeDet
  fun_prop

/-- Two solutions of a periodic linear equation with one initial value agree. -/
theorem eq_of_linearEquation {ω : ℝ → ℂ →L[ℝ] ℂ} (hω : Continuous ω) (hp : Function.Periodic ω 1)
    {f g : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (ω t (f t)) t) (hg : ∀ t, HasDerivAt g (ω t (g t)) t)
    (h0 : f 0 = g 0) : f = g := by
  obtain ⟨K, hK⟩ := (hp.isBounded_of_continuous one_ne_zero hω).exists_norm_le
  funext t
  have h := BoundedLinearEquation.norm_le (f := fun t => f t - g t)
    (f' := fun t => ω t (f t - g t)) (M := K)
    (fun t => ((hf t).fun_sub (hg t)).congr_deriv (map_sub _ _ _).symm)
    (fun t => ((ω t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hK _ (mem_range_self t)) (norm_nonneg _))) t
  simpa [h0, sub_eq_zero] using h

/-- A solution curve of the matrix equation moves every vector along the equation. -/
theorem hasDerivAt_apply {ω G : ℝ → ℂ →L[ℝ] ℂ} (hG : ∀ t, HasDerivAt G (ω t * G t) t) (z : ℂ)
    (t : ℝ) : HasDerivAt (fun t => G t z) (ω t (G t z)) t :=
  ((ContinuousLinearMap.apply ℝ ℂ z).hasFDerivAt.comp_hasDerivAt t (hG t))

/-- If the equation has no periodic solution but zero, `G 1 - 1` has non-zero determinant. -/
theorem planeDet_sub_one_ne_zero {ω G : ℝ → ℂ →L[ℝ] ℂ} (hω : Continuous ω)
    (hp : Function.Periodic ω 1) (hG0 : G 0 = 1) (hG : ∀ t, HasDerivAt G (ω t * G t) t)
    (hnd : ∀ ξ : ℝ → ℂ, Function.Periodic ξ 1 → (∀ t, HasDerivAt ξ (ω t (ξ t)) t) → ξ = 0) :
    planeDet (G 1 - 1) ≠ 0 := fun h => by
  obtain ⟨z, hz, hz'⟩ := exists_apply_eq_zero h
  have hz1 : G 1 z = z := sub_eq_zero.1 hz'
  have hshift : ∀ t, HasDerivAt (fun t => G (t + 1) z) (ω t (G (t + 1) z)) t := fun t => by
    have h1 := (hasDerivAt_apply hG z (t + 1)).comp_add_const t 1
    rwa [hp t] at h1
  have hper : Function.Periodic (fun t => G t z) 1 := congrFun
    (eq_of_linearEquation hω hp hshift (hasDerivAt_apply hG z) (by simp [hG0, hz1]))
  exact hz (by simpa [hG0] using congrFun (hnd _ hper (hasDerivAt_apply hG z)) 0)

/-- For a complex linear equation the determinant of `G 1 - 1` is not negative. -/
theorem planeDet_sub_one_nonneg {ω G : ℝ → ℂ →L[ℝ] ℂ} (hω : Continuous ω)
    (hp : Function.Periodic ω 1) (hI : ∀ t z, ω t (Complex.I * z) = Complex.I * ω t z)
    (hG0 : G 0 = 1) (hG : ∀ t, HasDerivAt G (ω t * G t) t) : 0 ≤ planeDet (G 1 - 1) := by
  have h1 := congrFun (eq_of_linearEquation hω hp (hasDerivAt_apply hG Complex.I)
    (fun t => ((hasDerivAt_apply hG 1 t).const_mul Complex.I).congr_deriv (hI t _).symm)
    (by simp [hG0])) 1
  have h2 : (G 1 - 1) Complex.I = Complex.I * (G 1 - 1) 1 := by
    simp only [sub_apply, h1, one_apply_eq_self, mul_sub, mul_one]
  rw [planeDet, h2]
  simp
  nlinarith [sq_nonneg ((G 1) 1 - 1 : ℂ).re, sq_nonneg ((G 1) 1).im]

/-- Along a continuous family of periodic equations without periodic solutions the sign of the
determinant of `G 1 - 1` is constant. -/
theorem planeDet_mul_pos {ω G : ℝ → ℝ → ℂ →L[ℝ] ℂ} (hω : Continuous fun q : ℝ × ℝ => ω q.1 q.2)
    (hp : ∀ r ∈ Icc (0 : ℝ) 1, Function.Periodic (ω r) 1) (hG0 : ∀ r, G r 0 = 1)
    (hG : ∀ r t, HasDerivAt (G r) (ω r t * G r t) t)
    (hnd : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ξ : ℝ → ℂ, Function.Periodic ξ 1 →
      (∀ t, HasDerivAt ξ (ω r t (ξ t)) t) → ξ = 0) :
    0 < planeDet (G 0 1 - 1) * planeDet (G 1 1 - 1) := by
  have hωr : ∀ r, Continuous (ω r) := fun r => hω.comp (continuous_const.prodMk continuous_id)
  have hne : ∀ r ∈ Icc (0 : ℝ) 1, planeDet (G r 1 - 1) ≠ 0 := fun r hr =>
    planeDet_sub_one_ne_zero (hωr r) (hp r hr) (hG0 r) (hG r) (hnd r hr)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hω.continuousOn
  have hcont : ContinuousOn (fun r => G r 1) (Icc (0 : ℝ) 1) := by
    intro r₀ _
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      (continuous_iff_continuousAt.2 fun t => (hG r₀ t).continuousAt).continuousOn
    have hlim : Tendsto (fun ε : ℝ => gronwallBound 0 K ε (1 - 0)) (𝓝 0) (𝓝 0) := by
      have := (gronwallBound_continuous_ε 0 K ((1 : ℝ) - 0)).tendsto 0
      simpa [gronwallBound_ε0] using this
    obtain ⟨e, he, heb⟩ := Metric.tendsto_nhds_nhds.1 hlim η hη
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
    have hu : ∀ᶠ r in 𝓝 r₀, ∀ t ∈ Icc (0 : ℝ) 1, ‖ω r t - ω r₀ t‖ < e / 2 / (B + 1) := by
      have h := isCompact_Icc.mem_uniformity_of_prod (k := Icc (0 : ℝ) 1) (s := univ)
        (f := ω) (u := {p | dist p.1 p.2 < e / 2 / (B + 1)}) hω.continuousOn (mem_univ r₀)
        (Metric.dist_mem_uniformity (by positivity))
      obtain ⟨v, hv, hv'⟩ := h
      refine Filter.mem_of_superset (nhdsWithin_univ r₀ ▸ hv) fun r hr t ht => ?_
      rw [← dist_eq_norm]
      exact hv' r hr t ht
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hu
    refine ⟨δ, hδ, fun {r} hr hd => ?_⟩
    have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => G r t - G r₀ t)
      (f' := fun t => ω r t * (G r t - G r₀ t) + (ω r t - ω r₀ t) * G r₀ t) (δ := 0) (K := K)
      (ε := e / 2) (a := 0) (b := 1)
      (fun t _ => ((hG r t).continuousAt.sub (hG r₀ t).continuousAt).continuousWithinAt)
      (fun t _ => (((hG r t).fun_sub (hG r₀ t)).congr_deriv
        (by rw [mul_sub, sub_mul]; abel)).hasDerivWithinAt)
      (by simp [hG0]) (fun t ht => by
        refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hK (r, t) ⟨hr, ht.1, ht.2.le⟩) (norm_nonneg _)))
          ((norm_mul_le _ _).trans ?_))
        calc ‖ω r t - ω r₀ t‖ * ‖G r₀ t‖ ≤ e / 2 / (B + 1) * (B + 1) :=
              mul_le_mul (hδ' hd t ⟨ht.1, ht.2.le⟩).le
                ((hB t ⟨ht.1, ht.2.le⟩).trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = e / 2 := by field_simp)
      1 (right_mem_Icc.2 zero_le_one)
    have h2 : dist (gronwallBound 0 K (e / 2) (1 - 0)) 0 < η :=
      heb (by rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith)
    rw [dist_eq_norm]
    refine hb.trans_lt (lt_of_le_of_lt (le_abs_self _) ?_)
    simpa [dist_zero_right] using h2
  have hd : ContinuousOn (fun r => planeDet (G r 1 - 1)) (Icc (0 : ℝ) 1) :=
    continuous_planeDet.comp_continuousOn (hcont.sub continuousOn_const)
  by_contra hle
  have h0 := hne 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hne 1 (right_mem_Icc.2 zero_le_one)
  have hmem : (0 : ℝ) ∈ uIcc (planeDet (G 0 1 - 1)) (planeDet (G 1 1 - 1)) := by
    rcases lt_or_gt_of_ne h0 with ha | ha <;> rcases lt_or_gt_of_ne h1 with hb | hb <;>
      first
      | exact absurd (by nlinarith) hle
      | exact mem_uIcc.2 (by first | exact Or.inl ⟨ha.le, hb.le⟩ | exact Or.inr ⟨hb.le, ha.le⟩)
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc (f := fun r => planeDet (G r 1 - 1))
    (by rwa [uIcc_of_le zero_le_one]) hmem
  exact hne r (by rwa [uIcc_of_le zero_le_one] at hr) hr0

end FarFloer.Taubes

end
