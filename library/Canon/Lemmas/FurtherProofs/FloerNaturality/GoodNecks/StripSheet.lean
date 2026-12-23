/-
A singled out sheet of a disc on the torus side of the neck is constant, read on the strip.
-/
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.ConstantSheet

/-!
# Singled out sheets on the strip

The theorem on singled out sheets of a disc in the model of a stabilised surface, with the
conditions read on the strip.

## Main results

* `FurtherProofs.FloerNaturality.one_sub_normSq_stripMap_le`: the points near an edge of the strip
  are near the circle, uniformly.
* `FurtherProofs.FloerNaturality.forall_constantSheet_strip`: the theorem.
-/

open Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.TR FloerAnalysis.Stab
open scoped Real

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The points near an edge of the strip are near the circle, uniformly. -/
theorem one_sub_normSq_stripMap_le {w : ℂ} (h : w.re ∈ Icc (0 : ℝ) 1) :
    1 - Complex.normSq (stripMap w) ≤ 2 * π * w.re := by
  have hE := exp_pi_I_mul_add_I_ne_zero h.1 h.2
  have h1 := one_sub_normSq_stripMap hE
  have h2 : 1 - Complex.I * stripMap w =
      2 * Complex.I / (Complex.exp (π * Complex.I * w) + Complex.I) := by
    rw [HeegaardFloer.stripMap]
    generalize Complex.exp (π * Complex.I * w) = a at hE ⊢
    field_simp
    linear_combination (a - Complex.I) * Complex.I_mul_I
  have h3 : Complex.normSq (Complex.exp (π * Complex.I * w) + Complex.I) =
      Complex.normSq (Complex.exp (π * Complex.I * w)) + 1 +
        2 * (Complex.exp (π * Complex.I * w)).im := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    ring
  have h4 : Complex.normSq (Complex.exp (π * Complex.I * w)) =
      Real.exp (-(π * w.im)) * Real.exp (-(π * w.im)) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, sq]
    simp
  have h5 := im_exp_pi_I_mul w
  set a := Real.exp (-(π * w.im))
  have ha : 0 < a := Real.exp_pos _
  have hs : 0 ≤ Real.sin (π * w.re) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le h.1) (mul_le_of_le_one_right Real.pi_pos.le h.2)
  have hs' : Real.sin (π * w.re) ≤ π * w.re := Real.sin_le (mul_nonneg Real.pi_pos.le h.1)
  have hq : Complex.normSq (2 * Complex.I) = 4 := by norm_num [Complex.normSq_apply]
  rw [h1, h2, Complex.normSq_div, h3, h4, h5, hq, ← mul_div_assoc,
    div_le_iff₀ (by nlinarith [mul_nonneg ha.le hs])]
  have h6 : 2 * a ≤ a * a + 1 + 2 * (a * Real.sin (π * w.re)) := by
    nlinarith [mul_nonneg ha.le hs, sq_nonneg (a - 1)]
  calc a * Real.sin (π * w.re) * 4 ≤ 2 * (π * w.re) * (2 * a) := by nlinarith
    _ ≤ 2 * π * w.re * (a * a + 1 + 2 * (a * Real.sin (π * w.re))) := by
      rw [mul_assoc 2 π]
      exact mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_two (hs.trans hs'))

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- **A singled out sheet on the torus side is constant**, read on the strip. -/
theorem forall_constantSheet_strip {x y : (modelDiagram D c hc hdis).Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : IsWhitneyDisk (lowerTorus (modelDiagram D c hc hdis))
      (upperTorus (modelDiagram D c hc hdis)) x.1 y.1 u) {E : Set (ℝ × ℝ)} (hE : E.Finite)
    {R : ℝ × ℝ → ModelSurface c → Prop}
    (hR : ∀ q ∈ openStrip, ∀ e, R q e → e ∈ points (stripForm u q) ∧ e ∈ torusSide c)
    (huniq : ∀ q ∈ openStrip \ E, ∀ e e', R q e → R q e' → e = e')
    (hloc : ∀ q ∈ openStrip \ E, ∀ e ∈ points (stripForm u q), e ∈ torusSide c →
      ∃ b : ℝ × ℝ → ModelSurface c, ContinuousAt b q ∧ b q = e ∧
        ((∀ᶠ q' in 𝓝 q, b q' = e) ∨ 𝓝 e ≤ map b (𝓝 q)) ∧
        ∃ M ∈ 𝓝 e, ∀ᶠ q' in 𝓝 q, b q' ∈ points (stripForm u q') ∧
          (∀ e' ∈ M, e' ∈ points (stripForm u q') → e' = b q') ∧ (R q' (b q') ↔ R q e))
    (hedge : ∀ δ > (0 : ℝ), ∃ q ∈ openStrip, q.1 < δ ∧ ∃ e ∈ torusBand c, R q e)
    {q : ℝ × ℝ} (hq : q ∈ openStrip \ E) : R q (newMap c (AngleTorus.mk 1 1)) := by
  set xy := Complex.equivRealProdCLM
  set σ : ℂ → ℝ × ℝ := fun z => xy (stripInv z) with hσ
  set τ : ℝ × ℝ → ℂ := fun q => stripMap (xy.symm q) with hτ
  have hre : ∀ q : ℝ × ℝ, (xy.symm q).re = q.1 := StripDisc.re_equivRealProdCLM_symm
  have hτσ : ∀ z ∈ ball (0 : ℂ) 1, τ (σ z) = z := fun z hz => by
    simp only [hτ, hσ, ContinuousLinearEquiv.symm_apply_apply]
    exact stripMap_stripInv (mem_ball_zero_iff.1 hz)
  have hστ : ∀ q ∈ openStrip, σ (τ q) = q := fun q hq => by
    simp only [hτ, hσ]
    rw [stripInv_stripMap (by rw [hre]; exact Ioo_subset_Icc_self hq.1),
      ContinuousLinearEquiv.apply_symm_apply]
  have hσm : ∀ z ∈ ball (0 : ℂ) 1, σ z ∈ openStrip := fun z hz => by
    have h := mem_ball_zero_iff.1 hz
    exact ⟨⟨re_stripInv_pos h, re_stripInv_lt_one h⟩, mem_univ _⟩
  have hτm : ∀ q ∈ openStrip, τ q ∈ ball (0 : ℂ) 1 := fun q hq =>
    StripDisc.stripMap_mem_ball (by rw [hre]; exact hq.1)
  have hval : ∀ z ∈ ball (0 : ℂ) 1, stripForm u (σ z) = diskExtension u z := fun z hz => by
    rw [StripDisc.stripForm_eq]
    exact congrArg _ (hτσ z hz)
  have hσc : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt σ z := fun z hz =>
    xy.continuous.continuousAt.comp
      (differentiableOn_stripInv.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))
  have hτc : ∀ q ∈ openStrip, ContinuousAt τ q := fun q hq =>
    ContinuousAt.comp (g := stripMap) (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero
      (by rw [hre]; exact hq.1.1.le) (by rw [hre]; exact hq.1.2.le))).continuousAt
      xy.symm.continuous.continuousAt
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, 𝓝 (σ z) ≤ map σ (𝓝 z) := fun z hz s hs => by
    have h1 := (hτc _ (hσm z hz)).preimage_mem_nhds (by rw [hτσ z hz]; exact hs)
    filter_upwards [h1, isOpen_openStrip.mem_nhds (hσm z hz)] with q' h2 h3
    rw [← hστ q' h3]
    exact h2
  have hEm : ∀ z ∈ ball (0 : ℂ) 1 \ τ '' (E ∩ openStrip), σ z ∈ openStrip \ E := fun z hz =>
    ⟨hσm z hz.1, fun hE' => hz.2 ⟨_, ⟨hE', hσm z hz.1⟩, hτσ z hz.1⟩⟩
  have key := forall_constantSheet hu ((hE.inter_of_left openStrip).image τ)
    (R := fun z e => z ∈ ball (0 : ℂ) 1 ∧ R (σ z) e)
    (fun z hz e h => hval z hz ▸ hR _ (hσm z hz) e h.2)
    (fun z hz e e' h h' => huniq _ (hEm z hz) e e' h.2 h'.2)
    (fun z hz e he heT => ?_) (fun r hr => ?_) (τ q) ⟨hτm q hq.1, ?_⟩
  · have h := key.2
    rwa [hστ q hq.1] at h
  · obtain ⟨b, hb, hbe, hop, M, hM, hev⟩ := hloc (σ z) (hEm z hz) e
      (hval z hz.1 ▸ he) heT
    refine ⟨b ∘ σ, hb.comp (hσc z hz.1), hbe, hop.imp (fun h => (hσc z hz.1).eventually h)
      (fun h => h.trans ((map_mono (hmap z hz.1)).trans_eq map_map)), M, hM, ?_⟩
    filter_upwards [(hσc z hz.1).eventually hev, isOpen_ball.mem_nhds hz.1] with z' h1 hz'
    rw [hval z' hz'] at h1
    exact ⟨h1.1, h1.2.1, (and_iff_right hz').trans (h1.2.2.trans (and_iff_right hz.1).symm)⟩
  · have hr' : max r 0 < 1 := max_lt hr one_pos
    have h0 : 0 ≤ max r 0 := le_max_right r 0
    obtain ⟨q', hq', hδ, e, he, hRe⟩ := hedge ((1 - max r 0 ^ 2) / (2 * π))
      (div_pos (by nlinarith) (by positivity))
    refine ⟨τ q', (le_max_left r 0).trans_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_),
      mem_ball_zero_iff.1 (hτm q' hq'), e, he, hτm q' hq', (hστ q' hq').symm ▸ hRe⟩
    have h1 := one_sub_normSq_stripMap_le (w := xy.symm q')
      (by rw [hre]; exact Ioo_subset_Icc_self hq'.1)
    rw [hre, Complex.normSq_eq_norm_sq] at h1
    rw [lt_div_iff₀ (by positivity)] at hδ
    have h2 : 1 - ‖τ q'‖ ^ 2 ≤ 2 * π * q'.1 := h1
    linarith
  · rintro ⟨q', ⟨hq', hq''⟩, he⟩
    rw [← hστ q hq.1, ← he, hστ q' hq''] at hq
    exact hq.2 hq'

end FurtherProofs.FloerNaturality

end
