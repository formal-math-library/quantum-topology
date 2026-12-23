/-
Translations of a coordinate disc of a Riemann surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.StretchFlow

/-!
# Translations of a disc

A smooth family of diffeomorphisms of a Riemann surface with a complex parameter: small parameters
translate a smaller disc of a coordinate disc, and all maps are the identity outside a larger one.

## Main results

* `FurtherProofs.FloerNaturality.exists_discTranslation`.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Translations of a disc of the plane** in one direction. -/
theorem exists_planeTranslation {v : ℂ} (hv : ‖v‖ = 1) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ F : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) ∧ (∀ z, F 0 z = z) ∧
      (∀ s t z, F (s + t) z = F s (F t z)) ∧ (∀ t z, b ≤ ‖z‖ → F t z = z) ∧
      ∀ t z, ‖z‖ + |t| < a → F t z = z + t * v := by
  have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set χ : ℂ → ℝ := fun z => Real.smoothTransition ((b ^ 2 - ‖z‖ ^ 2) / (b ^ 2 - a ^ 2)) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hχ1 : ∀ z, ‖z‖ ≤ a → χ z = 1 := fun z hz => Real.smoothTransition.one_of_one_le
    ((one_le_div hba).2 (by nlinarith [norm_nonneg z]))
  have hχ0 : ∀ z, b ≤ ‖z‖ → χ z = 0 := fun z hz => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) hba.le)
  have hws : ContDiff ℝ ∞ fun z => χ z • v := hχs.smul contDiff_const
  have hwc : HasCompactSupport fun z => χ z • v := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) b) fun z hz => by
      rw [mem_closedBall_zero_iff]
      by_contra h
      exact hz (by simp [hχ0 z (not_le.1 h).le])
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hws hwc
  refine ⟨Θ, hΘ, h0, hadd, fun t z hz => hfix t z (by simp [hχ0 z hz]), fun t z hz => ?_⟩
  obtain ⟨K, -, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hws.of_le (by simp)) hwc
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ z => χ z • v) (s := fun _ => univ) (t₀ := 0)
    (a := ‖z‖ - a) (b := a - ‖z‖) (f := fun t => Θ t z) (g := fun t : ℝ => z + t * v)
    (fun _ _ => hK.lipschitzOnWith) ?_ (fun t _ => ⟨hd t z, mem_univ _⟩)
    (fun t ht => ⟨?_, mem_univ _⟩) (by simp [h0])
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  · have h1 := abs_nonneg t
    exact ⟨by linarith, by linarith⟩
  · have h1 : χ (z + t * v) = 1 := hχ1 _ ((norm_add_le _ _).trans (by
      rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩
      linarith))
    rw [h1, one_smul]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Translations of a disc** of a Riemann surface. -/
theorem exists_discTranslation (c : BoundaryCoordinates S 1) (hc : (c.coord 0).target = ball 0 4) :
    ∃ φ : ℂ → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × S => φ p.1 p.2) ∧
      (∀ x, φ 0 x = x) ∧ (∀ p x, x ∉ (c.coord 0).source ∨ 3 ≤ ‖c.coord 0 x‖ → φ p x = x) ∧
      (∀ᶠ p in 𝓝 (0 : ℂ), ∀ x ∈ (c.coord 0).source, ‖c.coord 0 x‖ < 2 →
        φ p x ∈ (c.coord 0).source ∧ c.coord 0 (φ p x) = c.coord 0 x + p) ∧
      ∀ p, IsOrientationPreservingOn (φ p) univ := by
  have h5 : (5 / 2 : ℝ) < 3 := by norm_num
  obtain ⟨F, hF, hF0, hFadd, hFfix, hFv⟩ := exists_planeTranslation (v := 1) (by simp)
    (by norm_num) h5
  obtain ⟨G, hG, hG0, hGadd, hGfix, hGv⟩ := exists_planeTranslation (v := Complex.I) (by simp)
    (by norm_num) h5
  obtain ⟨φ, hφ, hid, hval, hφo⟩ := exists_discFamily (F := fun p : ℂ => F p.re ∘ G p.im)
    (hF.comp ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk
      (hG.comp ((Complex.imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd))))
    (fun p => by
      obtain ⟨f, hf, hfF⟩ := isOrientedDiffeo_flow hF hF0 hFadd p.re
      obtain ⟨g, hg, hgG⟩ := isOrientedDiffeo_flow hG hG0 hGadd p.im
      exact ⟨g.trans f, hg.trans hf, fun z => (hfF _).trans (congrArg (F p.re) (hgG z))⟩)
    (fun p z hz => (congrArg (F p.re) (hGfix _ _ hz)).trans (hFfix _ _ hz)) c hc (by norm_num)
  refine ⟨φ, hφ, fun x => ?_, hid, ?_, hφo⟩
  · by_cases hx : x ∈ (c.coord 0).source
    · refine (c.coord 0).injOn (hval 0 x hx).1 hx ((hval 0 x hx).2.trans ?_)
      rw [Function.comp_apply, Complex.zero_re, Complex.zero_im, hF0, hG0]
    · exact hid 0 x (.inl hx)
  · filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with p hp x hx hx2
    rw [mem_ball_zero_iff] at hp
    have h1 := (Complex.abs_re_le_norm p).trans_lt hp
    have h2 := (Complex.abs_im_le_norm p).trans_lt hp
    refine ⟨(hval p x hx).1, (hval p x hx).2.trans ?_⟩
    rw [Function.comp_apply, hGv _ _ (by linarith), hFv, mul_one, add_assoc, add_comm _ (p.re : ℂ),
      Complex.re_add_im]
    refine (add_le_add_left (norm_add_le _ _) _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith

end FurtherProofs.FloerNaturality
