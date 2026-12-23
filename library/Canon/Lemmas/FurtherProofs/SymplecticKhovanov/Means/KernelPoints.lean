/-
Coordinates of the kernel of a linearised equation by values at points of an open set.
-/
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.LocalSign

/-!
# Coordinates of the kernel at points of an open set

A solution of the linearised equation at a holomorphic disc vanishes if it does so near a point of
the strip.  So forms at points of any open part of the strip are coordinates of the kernel.

## Main results

* `SeidelSmith.eqOn_zero_of_equation`: unique continuation on the strip.
* `SeidelSmith.exists_pointForms_kernel`: coordinates of the kernel.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith

/-- **Unique continuation on the strip.**  A solution of a linear equation of first order on the
open strip, with a field of complex structures as leading coefficient, vanishes if it does so near
a point. -/
theorem eqOn_zero_of_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : ℝ × ℝ → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A openStrip)
    (hA2 : ∀ q ∈ openStrip, ∀ v, A q (A q v) = -v) (hB : ContinuousOn B openStrip)
    {v : ℝ × ℝ → E} (hv : ContDiffOn ℝ ∞ v openStrip) (heq : ∀ q ∈ openStrip,
      fderiv ℝ v q (1, 0) + A q (fderiv ℝ v q (0, 1)) + B q (v q) = 0) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ openStrip) (h0 : ∀ᶠ q in 𝓝 q₀, v q = 0) : EqOn v 0 openStrip := by
  have hO := isOpen_openStrip
  have key : openStrip ⊆ interior {q | v q = 0} := by
    refine isPreconnected_openStrip.subset_of_closure_inter_subset isOpen_interior
      ⟨q₀, hq₀, mem_interior_iff_mem_nhds.2 h0⟩ fun z hz => ?_
    have hn := hO.mem_nhds hz.2
    refine mem_interior_iff_mem_nhds.2 (eventually_zero_of_dbar_le_prod (J := A)
      (C := ‖B z‖ + 1) ?_ (mem_of_superset hn hA2) ?_ ?_ hz.1)
    · filter_upwards [hn] with q hq using (hA.contDiffAt (hO.mem_nhds hq)).of_le
        (WithTop.coe_le_coe.2 le_top)
    · filter_upwards [hn] with q hq using (hv.contDiffAt (hO.mem_nhds hq)).of_le
        (WithTop.coe_le_coe.2 le_top)
    · filter_upwards [hn, (hB.continuousAt hn).norm.eventually_lt continuousAt_const
        (lt_add_one _)] with q hq hqB
      rw [eq_neg_of_add_eq_zero_left (heq q hq), norm_neg]
      exact (B q).le_of_opNorm_le hqB.le _
  exact fun q hq => (interior_subset (key hq) : q ∈ {q | v q = 0})

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
  {K : FramedTori (d := d) Tα Tβ} {S : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {v : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}

/-- A section in the kernel of the linearised equation at a disc vanishes if it does so near a
point. -/
theorem eq_zero_of_fderiv_equation (hS : IsOrbitSetting p K J S φ)
    (hc : IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hξ : IsSectionOf Φ ρ ξ v)
    {ζ : StripSections d p} (h0 : fderiv ℝ (equation (p := p) Φ fun _ => J) ξ ζ = 0) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ openStrip) (hz : ∀ᶠ q in 𝓝 q₀, CR.rep ζ q = 0) : ζ = 0 := by
  have hf := hS.isDecayingSection hc hv hξ
  obtain ⟨hζ, h0⟩ := FarFloer.Signs.kernel_mem_stripSections hS.two_lt hS.ne_top hS.extendsLocally
    hS.straight hc hv.2.1 hf hξ.2 h0
  rw [Orientation.fieldOperator_familyLead_const] at h0
  have hpair : ContDiffOn ℝ ∞ (fun q => (q, CR.rep ξ q)) openStrip :=
    contDiffOn_id.prodMk (hf.contDiffOn.mono TR.openStrip_subset_strip)
  have hmem : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ HeegaardFloer.strip ×ˢ ball (0 : Fin d → ℂ) ρ :=
    fun q hq => ⟨TR.openStrip_subset_strip hq, hξ.mem_ball q⟩
  have key := eqOn_zero_of_equation (A := fun q => GLUB.chartA Φ J (q, CR.rep ξ q))
    (B := Transverse.chartPotential Φ J (CR.rep ξ)) (v := CR.rep ζ)
    ((Transverse.contDiffOn_chartPotential hc hS.isPath).1.comp hpair hmem)
    (fun q hq => (hS.isStripCoeff hc).sq_lead q (hmem q hq).1 (0, _) ⟨mem_univ _, (hmem q hq).2⟩)
    ((hS.isOver_chartRep hc hv hξ).2.2.2.1.continuousOn.mono TR.openStrip_subset_strip)
    (hζ.1.2.1.mono TR.openStrip_subset_strip) (fun q hq => ?_) hq₀ hz
  · refine Orientation.eq_zero_of_rep (funext fun q => ?_)
    by_cases hq : q ∈ HeegaardFloer.strip
    · exact key.of_subset_closure (CR.continuousOn_rep ζ) continuousOn_const
        TR.openStrip_subset_strip Orientation.strip_subset_closure_interior hq
    · exact CR.rep_of_notMem _ hq
  · have h1 := congrFun h0 q
    have hn : HeegaardFloer.strip ∈ 𝓝 q :=
      mem_of_superset (isOpen_openStrip.mem_nhds hq) TR.openStrip_subset_strip
    rw [show (memberRep Φ (fun _ => J) (CR.rep ξ)).operator J (CR.rep ζ) q = _ from
      Transverse.operator_chartRep Φ J (CR.rep ξ) (CR.rep ζ) (hmem q hq).1,
      fderivWithin_of_mem_nhds hn] at h1
    exact h1

/-- **Coordinates of the kernel** by forms at points of an open set that meets the strip. -/
theorem exists_pointForms_kernel (hS : IsOrbitSetting p K J S φ)
    (hc : IsDiscChart Tα Tβ (x : X) y Φ Ψ V W ρ R)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hξ : IsSectionOf Φ ρ ξ v)
    [FiniteDimensional ℝ (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).ker]
    (hn : Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).ker = n) {A : Set (ℝ × ℝ)}
    (hA : IsOpen A) (hA' : (A ∩ openStrip).Nonempty) :
    ∃ (q : Fin n → ℝ × ℝ) (ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ), (∀ i, q i ∈ A ∩ openStrip) ∧
      Function.Bijective fun ζ : (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).ker =>
        fun i => ℓ i (CR.rep ζ.1 (q i)) := by
  obtain ⟨q₀, hq₀⟩ := hA'
  exact exists_pointForms_mem _ hn fun ζ hζ h0 => eq_zero_of_fderiv_equation hS hc hv hξ hζ hq₀.2
    (mem_of_superset ((hA.inter isOpen_openStrip).mem_nhds hq₀) h0)

end SeidelSmith
