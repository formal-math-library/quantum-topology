import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.StripMap
import Canon.Published3.HeegaardFloer.LinearisedOperator

/-!
# The linearised equation of holomorphic strips

In a family of charts along a holomorphic disc `u` the equation of holomorphic strips for a path `J`
of almost complex structures is a differential equation for sections.  Its derivative at the section
of `u` is `FloerAnalysis.TR.linearisation`.  Read in the charts, this is the official linearised
operator `D_u`.

## Main results

* `Published2.Links.FloerAnalysis.isLinearizedAt_iff`: the linearised equation at one point.
* `Published2.Links.FloerAnalysis.fibreDeriv_linearisation`: the operator of the proofs on smooth
  sections.
-/

open MeasureTheory Set Metric Filter
open scoped ENNReal Manifold ContDiff Topology

namespace Published2.Links.FloerAnalysis

open _root_.FloerAnalysis TR HeegaardFloer

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At a point in the interior of the strip the operator of `r` is the linearised equation in the
sense of the proofs exactly when it is the official linearised operator, read in the frame. -/
theorem isLinearizedAt_iff {r : StripRep d X} {ξ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ}
    (hq : q ∈ interior strip) (hr : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map q) :
    Orientation.IsLinearizedAt r J ξ q ↔ r.frame q (r.operator J ξ q) =
      Published3.linearisedOperator J r.map (fun q => (r.frame q (ξ q) : Fin d → ℂ)) q := by
  have hs : strip ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 hq
  have h : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map strip q =
      fderivWithin ℝ (fun q' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map q')) strip q := by
    refine hr.mdifferentiableWithinAt.mfderivWithin.trans ?_
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  simp only [Orientation.IsLinearizedAt, ← fderivWithin_of_mem_nhds hs, ← h]
  rfl

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **The linearised equation.**  Let the disc `u` be given by the section `ξ` in the charts `Φ`,
and let it be holomorphic for the path `J`.  For a smooth section `η` the derivative of the charts
sends the value of the operator of the proofs to the value of the official operator `D_u` on the
vector field along `u` that `η` stands for. -/
theorem fibreDeriv_linearisation (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    {u : C(closedBall (0 : ℂ) 1, X)} (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u)
    (hu : ∀ q ∈ interior strip,
      DelBar.delbar 𝓘(ℝ, Fin d → ℂ) (fun s _ => J s) strip (fun q => Φ (q, CR.rep ξ q)) q = 0)
    {η : StripSections d p} {σ : ℝ × ℝ → Fin d → ℂ} (hσ : σ ∈ stripSections d)
    (hη : EqOn (CR.rep η) σ strip) :
    ∀ᵐ q ∂volume.restrict strip, GLUB.fibreDeriv Φ (q, CR.rep ξ q) (linearisation Φ J ξ η q) =
      Published3.linearisedOperator J (fun q => Φ (q, CR.rep ξ q))
        (fun q => (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (σ q) : Fin d → ℂ)) q := by
  obtain ⟨r, hrρ, hr⟩ := hξ.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have ⟨hb, _⟩ := Transverse.exists_bounds_section h hsm hends hξ
  have hf : ContDiffOn ℝ ∞ (CR.rep ξ) strip := (hb.1 ()).of_le le_rfl
  have hsmall : ∀ q ∈ strip, ‖CR.rep ξ q‖ < ρ := fun q _ => (hr q).trans_lt hrρ
  have hP := Transverse.hasUniformDerivBounds_chartPotential h hJ hab hr0 hrρ hb fun q _ => hr q
  obtain ⟨C, hC⟩ := hP.2 0 bot_le
  -- the coefficients are continuous and bounded
  have hwc : ContinuousOn (fun q => fderivWithin ℝ (CR.rep ξ) strip q (0, 1)) strip :=
    (hf.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)).clm_apply continuousOn_const
  have hw0 : ∀ ε > 0, ∃ T, ∀ q ∈ strip, T ≤ |q.2| →
      ‖fderivWithin ℝ (CR.rep ξ) strip q (0, 1)‖ ≤ ε := fun ε hε => by
    obtain ⟨T, hT⟩ := (hξ.smooth_decay h hsm hends).2 ε hε
    refine ⟨T, fun q hq hqT => ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (hT q hq hqT).2⟩
    exact mul_le_of_le_one_right (norm_nonneg _) (by simp [Prod.norm_def])
  obtain ⟨hA, -, ⟨C', hC'⟩, -⟩ := TR.linCoeff_props hab hp hp'
    (z := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⟨trivial, r, hrρ, hr⟩ hwc hw0
  have hlin : linearisation Φ J ξ = _ :=
    Transverse.linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ
  have h1 := linOperator_ae_eq hA (hP.1 ()).continuousOn ⟨max C C', fun q hq =>
    ⟨(hC' q hq).1.trans (le_max_right _ _), by
      simpa using (hC () q hq).trans (le_max_left C C')⟩⟩ η
  have hσ1 : ContDiffOn ℝ 1 σ (interior strip) :=
    (hσ.1.2.1.of_le (by exact_mod_cast le_top)).mono interior_subset
  filter_upwards [h1, jet_ae_eq_of_interior η hσ1 fun q hq => hη (interior_subset hq),
    StripMap.ae_mem_interior] with q h1 h2 hq
  have hqs := interior_subset hq
  have hqo : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by rwa [← CR.interior_strip]
  have hqV := Transverse.mk_mem_source h hqs (hsmall q hqs)
  have hΦ := Transverse.mdifferentiableAt_chart h hqV
  have hn := mem_interior_iff_mem_nhds.1 hq
  have hfd := ((hf.differentiableOn (by simp) q hqs).differentiableAt hn)
  have heq := (DiscEquation.discEquation_eq_zero_iff hΦ (h.isInvertible _ hqV)
    hfd.differentiableWithinAt hqs).2 (hu q hq)
  rw [FarFloer.Signs.discEquation, fderivWithin_of_mem_nhds hn] at heq
  have h3 := (isLinearizedAt_iff hq ?_).1
    (Transverse.isLinearizedAt_chartRep h hJ hf hsmall hσ hqo heq)
  · refine Eq.trans (congrArg _ ?_) h3
    rw [hlin, Transverse.operator_chartRep _ _ _ _ hqs, fderivWithin_of_mem_nhds hn]
    exact h1.trans (by rw [h2]; rfl)
  · exact MDifferentiableAt.comp (g := Φ) (f := fun q => (q, CR.rep ξ q)) q hΦ
      (differentiableAt_id.prodMk hfd).mdifferentiableAt

end Published2.Links.FloerAnalysis
