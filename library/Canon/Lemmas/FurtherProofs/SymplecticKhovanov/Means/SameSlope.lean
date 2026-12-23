/-
Two means of one function on the discs have one derivative.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.KernelCurve
import Canon.Lemmas.FloerApplications.Signs.OrbitSetting
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Functional
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Members
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Smooth

/-!
# Two means of one function

A function on the discs of a class can be the mean of different conditions.  At a regular disc the
vectors of the kernel of the linearised equation are velocities of curves of sections of discs, so
the derivatives of these means along the kernel are equal.

## Main results

* `SeidelSmith.MeanCondition.IsGermAt.slope_eq`.
* `SeidelSmith.MeanCondition.IsGermAt.isRegularAt`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf stripMap stripDomain chartLead
  chartZero linearisation)
open FarFloer.Signs (IsOrbitSetting)

noncomputable section

namespace SeidelSmith

variable {d k n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {w : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {T : ℝ}

/-- **Two means of one function** have one derivative on the kernel at a regular disc. -/
theorem MeanCondition.IsGermAt.slope_eq (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hS : IsOrbitSetting p F J T φ)
    (hc : IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (hξ : IsSectionOf Φ ρ ξ w)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w n) {h h' : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    (hh' : h'.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    {v : StripSections d p} (hv : linearisation Φ J ξ v = 0) :
    (h.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) =
      h'.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q) := by
  have hp := hS.two_lt
  have hp' := hS.ne_top
  obtain ⟨hsurj, hfin, -⟩ := hreg Φ Ψ V W ρ R hc ξ hξ
  let P := EuclideanSpace ℝ (Fin 0)
  have hab := hT.isStripCoeff_const hJ hc P
  set f : StripSections d p → Lp (Fin d → ℂ) p (volume.restrict strip) :=
    fun η => stripMap (p := p) (chartLead Φ fun _ : P => J) (chartZero Φ fun _ : P => J) (0, η)
  have hdom := TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set P)) ρ
  have hf : HasStrictFDerivAt f (linearisation Φ J ξ) ξ :=
    (((TR.contDiffOn_stripMap (p := p) hp hp' hab).contDiffAt (hdom.mem_nhds
      (show ((0 : P), ξ) ∈ _ from ⟨mem_univ _, hξ.1⟩))).hasStrictFDerivAt (by simp)).comp ξ
        ((hasStrictFDerivAt_const (0 : P) ξ).prodMk (hasStrictFDerivAt_id ξ))
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨γ, hγ0, hγ, hγz⟩ := BorderedFloer.Strips.exists_zeros_of_ker hf hsurj
    (TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : P => J) hc hJ.1.1 hw.2.2.2 hξ) hv
  have hval (h : MeanCondition d X k) {η : StripSections d p} {u : C(closedBall (0 : ℂ) 1, X)}
      (hη : IsSectionOf Φ ρ η u) : h.value (stripForm u) = h.value fun q => Φ (q, CR.rep η q) :=
    h.value_congr fun q hq => hη.2 q (h.support_subset_strip hq)
  -- the sections of the curve are those of discs of the class
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ), (h'.value fun q => Φ (q, CR.rep (γ t) q)) =
      h.value fun q => Φ (q, CR.rep (γ t) q) := by
    obtain ⟨O, hO, hOG⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hh.2.and hh'.2)
    have h1 : Tendsto γ (𝓝 0) (𝓝 ξ) := hγ0 ▸ hγ.continuousAt.tendsto
    filter_upwards [h1.eventually (TR.eventually_forall_disc_mem hc hp hp' hw.2.1 hξ
      (inter_mem hO (hS.eventually_class w hw.2.1))), h1.eventually
        ((hdom.preimage (by fun_prop : Continuous fun η => ((0 : P), η))).mem_nhds
          ⟨mem_univ _, hξ.1⟩), hγz] with t ht1 ht2 ht3
    obtain ⟨u, hu, huJ, huγ⟩ := TR.exists_disc_of_stripMap_eq_zero (J := fun _ : P => J) hp hp' hc
      (c := 0) hJ.1 a.2 a'.2 ht2.2 ht3
    obtain ⟨huO, huc⟩ := ht1 u hu huγ
    obtain ⟨h2, h3⟩ := hOG ⟨huO, hw.1, hu, (huc hu).trans hw.2.2.1, huJ⟩
    rw [← hval h huγ, ← hval h' huγ, ← h2, h3]
  have hder (h : MeanCondition d X k) (hh : h.IsDefinedAt (stripForm w)) :
      HasDerivAt (fun t => h.value fun q => Φ (q, CR.rep (γ t) q))
        (h.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) 0 := by
    obtain ⟨hD, hs, hd⟩ := h.contDiffOn_value hp hp' hc
    have h1 : ∀ q ∈ h.support, stripForm w q = Φ (q, CR.rep ξ q) :=
      fun q hq => hξ.2 q (h.support_subset_strip hq)
    have h2 := fun q hq => And.intro (hc.rep_mem_source hξ (h.support_subset_strip hq))
      (h1 q hq ▸ hh q hq)
    rw [h.slope_congr h1 fun _ _ => rfl, ← hd ξ h2 v]
    exact ((hs.contDiffAt (hD.mem_nhds h2)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  exact ((hder h hh.1).congr_of_eventuallyEq heq).unique (hder h' hh'.1)

/-- So if one of the means is cut out transversally, the other one is too. -/
theorem MeanCondition.IsGermAt.isRegularAt (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hS : IsOrbitSetting p F J T φ)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w n) {h h' : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    (hh' : h'.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    (hr : h.IsRegularAt p Tα Tβ J (a : X) a' w) : h'.IsRegularAt p Tα Tβ J (a : X) a' w := by
  rintro Φ Ψ V W ρ R hc ξ hξ ⟨f, z⟩
  obtain ⟨Λ, -, hΛ⟩ := h'.exists_slopeForm hS.two_lt hS.ne_top hc hξ hh'.1
  obtain ⟨η, rfl⟩ := (hreg Φ Ψ V W ρ R hc ξ hξ).1 f
  obtain ⟨κ, hκ⟩ := hr Φ Ψ V W ρ R hc ξ hξ (0, z - Λ η)
  have h0 : linearisation Φ J ξ κ = 0 := congrArg Prod.fst hκ
  have h1 : Λ κ = z - Λ η :=
    (hΛ κ).trans ((hh'.slope_eq hT hJ hS hc hw hξ hreg hh h0).trans (congrArg Prod.snd hκ))
  exact ⟨η + κ, Prod.ext (by simp [h0]) ((hΛ _).symm.trans (by rw [map_add, h1, add_sub_cancel]))⟩

end SeidelSmith
