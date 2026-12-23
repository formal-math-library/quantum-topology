/-
Holomorphic functions along solutions of the linearised equation of a holomorphic strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicStrips
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.LinearisedMaps

/-!
# Variations of holomorphic functions

Let `J` be a path of almost complex structures, `f` a function that is holomorphic for all `J_s`,
and `ξ` a solution of the linearised equation along a `J`-holomorphic strip.  Then the derivative of
`f` along `ξ` is a holomorphic function of the strip.  It is continuous up to the edges, and at the
ends it tends to zero with `ξ`.

## Main results

* `SeidelSmith.differentiableAt_variation`: the derivative is holomorphic.
* `SeidelSmith.continuousWithinAt_variation`: it is continuous.
* `SeidelSmith.exists_norm_variation_le`: it is bounded by `ξ` at the ends.
-/

open Filter Set Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Scaling (mulI)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {f : X → V} {N : Set X} {r : StripRep d X} {ξ : ℝ × ℝ → Fin d → ℂ} {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **Holomorphic functions have holomorphic variations** along solutions of the linearised
equation. -/
theorem differentiableAt_variation (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) (hr : r.IsOver φ)
    (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) (hlin : r.IsLinearization J)
    (hN : IsOpen N) (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f N)
    (hh : IsHolomorphicForOn J f N) (hξ : ξ ∈ stripSections d) (hk : r.operator J ξ = 0)
    {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) (hzN : r.map (z.re, z.im) ∈ N) :
    DifferentiableAt ℂ (fun z : ℂ => variation f r ξ (z.re, z.im)) z := by
  obtain ⟨h1, h2⟩ := variation_equation (A := fun _ => mulI V) hJ hu hr hmap hlin hN hf
    (p := (z.re, z.im)) ⟨hz, trivial⟩ hzN (differentiableAt_const _) (fun x hx v => by
      obtain ⟨D, hD, hI⟩ := hh x hx
      rw [hD.mfderiv]
      exact hI _ (Ioo_subset_Icc_self hz) v) hξ
  have h0 : variation f r (r.operator J ξ) (z.re, z.im) = 0 := by
    rw [hk]
    exact (congrArg _ (map_zero _)).trans (map_zero (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) f _))
  rw [h0, fderiv_const_apply, zero_apply, zero_apply, add_zero] at h2
  set D := fderiv ℝ (variation f r ξ) (z.re, z.im)
  have hd : HasFDerivAt (fun z : ℂ => variation f r ξ (z.re, z.im))
      (D.comp (Complex.reCLM.prod Complex.imCLM)) z :=
    HasFDerivAt.comp (g := variation f r ξ) z h1.hasFDerivAt
      (Complex.reCLM.prod Complex.imCLM).hasFDerivAt
  refine (hd.complexOfReal_hasFDerivAt ?_).differentiableAt
  have h3 : D (1, 0) = -(Complex.I • D (0, 1)) := eq_neg_of_add_eq_zero_left h2
  simp [h3, smul_smul]

/-- Smooth functions read in a chart are smooth. -/
theorem contDiffAt_comp_symm (hN : IsOpen N) (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f N)
    {x₀ : X} {w : Fin d → ℂ} (hw : w ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
    (hwN : (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm w ∈ N) :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) w :=
  ((hf.contMDiffAt (hN.mem_nhds hwN)).comp w ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hw))).contDiffAt

/-- Variations are continuous up to the edges of the strip. -/
theorem continuousWithinAt_variation (hr : r.IsOver φ) (hN : IsOpen N)
    (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f N) (hξ : ξ ∈ stripTargets d) {q : ℝ × ℝ}
    (hq : q ∈ strip) (hqN : r.map q ∈ N) : ContinuousWithinAt (variation f r ξ) strip q := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) with he
  have hqm : r.map q ∈ e.source := mem_extChartAt_source _
  obtain ⟨hfr, hsrc⟩ := Orientation.contDiffWithinAt_frameInChart hr hq hqm
  have h1 : ContinuousWithinAt (fun p => e (r.map p)) strip q :=
    (Conjugation.contDiffWithinAt_extChartAt_map hr hq hqm).continuousWithinAt
  have h2 : ContinuousAt (fderiv ℝ (f ∘ e.symm)) (e (r.map q)) :=
    ((contDiffAt_comp_symm hN hf (e.map_source hqm) (by rwa [e.left_inv hqm])).fderiv_right
      (m := ∞) le_rfl).continuousAt
  refine ((ContinuousAt.comp_continuousWithinAt (f := fun p => e (r.map p)) h2 h1).clm_apply
    (hfr.continuousWithinAt.clm_apply (hξ.2.1.continuousOn q hq))).congr_of_eventuallyEq_of_mem
      ?_ hq
  filter_upwards [hsrc, ((Conjugation.contMDiffOn_map hr).continuousOn q hq) (hN.mem_nhds hqN)]
    with p hp hpN
  exact variation_eq_fderiv ((hf.contMDiffAt (hN.mem_nhds hpN)).mdifferentiableAt (by simp)) hp

/-- At an end of the strip variations are bounded by the section. -/
theorem exists_norm_variation_le (hN : IsOpen N)
    (hf : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f N) {z : X} {σ : ℤˣ} (he : r.HasEnd z σ)
    (hz : z ∈ N) : ∃ C R : ℝ, ∀ q ∈ strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q ∈ N ∧ ∀ ξ, ‖variation f r ξ q‖ ≤ C * ‖ξ q‖ := by
  obtain ⟨l, l', -, hl, ⟨R, hR⟩, hm, hfr, -⟩ := he
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with he
  have hzs : z ∈ e.source := mem_extChartAt_source _
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hl.continuousOn
  have h2 : ContinuousAt (fderiv ℝ (f ∘ e.symm)) (e z) :=
    ((contDiffAt_comp_symm hN hf (e.map_source hzs) (by rwa [e.left_inv hzs])).fderiv_right
      (m := ∞) le_rfl).continuousAt
  have h3 : ∀ᶠ w in 𝓝 (e z), ‖fderiv ℝ (f ∘ e.symm) w‖ < ‖fderiv ℝ (f ∘ e.symm) (e z)‖ + 1 ∧
      e.symm w ∈ N :=
    (h2.norm.eventually_lt_const (lt_add_one _)).and
      ((continuousAt_extChartAt_symm z).preimage_mem_nhds (hN.mem_nhds (by rwa [e.left_inv hzs])))
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff_ball.1 h3
  obtain ⟨R₁, hR₁⟩ := Orientation.exists_norm_sub_le_of_convergesAtEnd hm (half_pos hρ)
  obtain ⟨R₂, hR₂⟩ := Orientation.exists_norm_sub_le_of_convergesAtEnd hfr one_pos
  refine ⟨(‖fderiv ℝ (f ∘ e.symm) (e z)‖ + 1) * (B + 1), max R (max R₁ R₂), fun q hq hqR => ?_⟩
  have hs := hR q hq ((le_max_left _ _).trans hqR)
  have h4 := hρ' (e (r.map q)) (mem_ball_iff_norm.2 ((hR₁ q hq
    (((le_max_left _ _).trans (le_max_right _ _)).trans hqR)).trans_lt (half_lt_self hρ)))
  have h5 := hR₂ q hq (((le_max_right _ _).trans (le_max_right _ _)).trans hqR)
  rw [e.left_inv hs] at h4
  refine ⟨h4.2, fun ξ => ?_⟩
  rw [variation_eq_fderiv ((hf.contMDiffAt (hN.mem_nhds h4.2)).mdifferentiableAt (by simp)) hs,
    mul_assoc]
  have h6 : ‖r.frameInChart z q‖ ≤ B + 1 := by
    have := norm_le_norm_add_norm_sub' (r.frameInChart z q) (l q.1)
    have := hB q.1 hq.1
    linarith
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h4.1.le
    ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)) (norm_nonneg _) (by positivity))

end SeidelSmith
