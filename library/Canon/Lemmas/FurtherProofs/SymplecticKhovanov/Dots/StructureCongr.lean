/-
Conditions on the centre of a disc depend on the structures along the disc only.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.RegularValues

/-!
# The linearised equation along a disc

The linearised equation at a disc uses the values of the path of almost complex structures at the
points of the disc and their first derivatives.  So a condition on the centre that is cut out
transversally stays so when the path is changed away from a subset in which the disc lies.

## Main results

* `SeidelSmith.IsStraightPair.linearisation_congr`
* `SeidelSmith.PointCondition.IsRegularAt.congr`
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation chartLead chartZero
  jetExpr)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The linearised equation** depends on the structures near the disc only: it is enough that they
agree on a set whose interior comes close to the disc. -/
theorem IsStraightPair.linearisation_congr (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hJ' : IsTamedPath Tα Tβ J') (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    {S : Set X} (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, J s q = J' s q)
    (hu : ∀ z, u z ∈ closure (interior S)) : linearisation Φ J ξ = linearisation Φ J' ξ := by
  let P := EuclideanSpace ℝ (Fin 0)
  have hab := hT.isStripCoeff_const hJ hΦ P
  have hab' := hT.isStripCoeff_const hJ' hΦ P
  have hz : ((0 : P), ξ) ∈ TR.stripDomain (d := d) (p := p) (univ : Set P) ρ := ⟨mem_univ _, hξ.1⟩
  refine ContinuousLinearMap.ext fun η => Lp.ext ?_
  refine (TR.fderiv_stripMap_ae hp hp' hab hz (0, η)).trans (EventuallyEq.trans ?_
    (TR.fderiv_stripMap_ae hp hp' hab' hz (0, η)).symm)
  filter_upwards [TR.ae_mem_openStrip, CR.rep_ae_eq ξ] with q hq hqξ
  refine congrArg (fun L : P × TR.Jet d →L[ℝ] Fin d → ℂ => L (0, CR.jet η q)) ?_
  have hqs := TR.openStrip_subset_strip hq
  have hqV : (q, CR.rep ξ q) ∈ V := hΦ.rep_mem_source hξ hqs
  set D : Set (P × TR.Jet d) := univ ×ˢ (ball 0 ρ ×ˢ univ) with hD
  have hDo : IsOpen D := isOpen_univ.prod (isOpen_ball.prod isOpen_univ)
  have hsm {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hK : IsTamedPath Tα Tβ K) :
      ContDiffOn ℝ ∞ (jetExpr (chartLead Φ fun _ : P => K) (chartZero Φ fun _ : P => K) q) D :=
    (TR.contDiffOn_jetExpr (hT.isStripCoeff_const hK hΦ P)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hq, hz⟩
  set V' : Set (P × TR.Jet d) := D ∩ {z | Φ (q, z.2.1) ∈ interior S}
  have hV' : IsOpen V' := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hDo isOpen_interior
    exact hΦ.contMDiffOn.continuousOn.comp (by fun_prop) fun z hz =>
      hΦ.subset_source ⟨hqs, hz.2.1⟩
  have heq : EqOn (jetExpr (chartLead Φ fun _ : P => J) (chartZero Φ fun _ : P => J) q)
      (jetExpr (chartLead Φ fun _ : P => J') (chartZero Φ fun _ : P => J') q) V' := fun z hz => by
    have h := hS q.1 hqs.1 _ (interior_subset hz.2)
    simp only [jetExpr, chartLead, chartZero, GLUB.chartA, GLUB.chartB, GLUB.flatPath, h]
  have hfd : EqOn (fderiv ℝ (jetExpr (chartLead Φ fun _ : P => J) (chartZero Φ fun _ : P => J) q))
      (fderiv ℝ (jetExpr (chartLead Φ fun _ : P => J') (chartZero Φ fun _ : P => J') q)) V' :=
    fun z hz => (heq.eventuallyEq_of_mem (hV'.mem_nhds hz)).fderiv_eq
  refine hfd.of_subset_closure
    (((hsm hJ).continuousOn_fderiv_of_isOpen hDo (by simp)).mono inter_subset_left)
    (((hsm hJ').continuousOn_fderiv_of_isOpen hDo (by simp)).mono inter_subset_left)
    (t := D ∩ closure V') (fun z hz => ⟨hz.1, subset_closure hz⟩) inter_subset_right ⟨?_, ?_⟩
  · exact ⟨mem_univ _, by rw [hqξ]; exact hξ.mem_ball q, mem_univ _⟩
  · have h1 := hΦ.left_inv _ hqV
    have h2 : Φ (q, CR.rep ξ q) ∈ closure (interior S) := by
      rw [← hξ.2 q hqs, ← StripPath.stripArc_eq_stripForm u q.2 ⟨q.1, hqs.1⟩]
      exact hu _
    have h3 : IsOpen (Prod.mk q ⁻¹' (W ∩ Ψ ⁻¹' ball 0 ρ)) :=
      (hΦ.contMDiffOn_inverse.continuousOn.isOpen_inter_preimage hΦ.isOpen_target
        isOpen_ball).preimage (Continuous.prodMk_right q)
    have h4 : ContinuousAt (fun m => ((0 : P), Ψ (q, m), (CR.jet ξ q).2)) (Φ (q, CR.rep ξ q)) :=
      continuousAt_const.prodMk (((hΦ.contMDiffOn_inverse.continuousOn.continuousAt
        (hΦ.isOpen_target.mem_nhds h1.1)).comp (Continuous.prodMk_right q).continuousAt).prodMk
          continuousAt_const)
    have h5 := h4.continuousWithinAt.mem_closure (h3.inter_closure
      ⟨⟨h1.1, show Ψ (q, Φ (q, CR.rep ξ q)) ∈ ball 0 ρ from h1.2.symm ▸ hξ.mem_ball q⟩, h2⟩)
      (t := V') fun m hm => ⟨⟨mem_univ _, hm.1.2, mem_univ _⟩,
        show Φ (q, Ψ (q, m)) ∈ interior S from (hΦ.right_inv _ hm.1.1).2.symm ▸ hm.2⟩
    rwa [h1.2, ← hqξ] at h5

/-- A condition on the centre that is cut out transversally stays so if the structures are changed
away from a set whose interior comes close to the disc. -/
theorem PointCondition.IsRegularAt.congr {h : PointCondition d X}
    (hh : h.IsRegularAt p Tα Tβ J x y u) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hJ' : IsTamedPath Tα Tβ J') (hp : 2 < p) (hp' : p ≠ ⊤) {S : Set X}
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, J s q = J' s q)
    (hu : ∀ z, u z ∈ closure (interior S)) : h.IsRegularAt p Tα Tβ J' x y u :=
  fun Φ Ψ V W ρ R hΦ ξ hξ =>
    hT.linearisation_congr hJ hJ' hp hp' hΦ hξ hS hu ▸ hh Φ Ψ V W ρ R hΦ ξ hξ

end SeidelSmith
