/-
The equations of twisted curves at a section with the readings of a transferred pair.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTransferZero
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleZeroDisc
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.LiftEquation

/-!
# Sections with the readings of a pair of a twisted curve

A section whose values on two merging sheets are the logarithms of a transferred pair and which
stands for the moved twisted curve off the discs, with small readings there, is a matched zero of
the equations of twisted curves.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.isMatchedZero_of_hasPairValues`: the zero.
-/

open scoped Manifold ContDiff Topology ComplexConjugate ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Strips.East.DoublePair Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ × ℝ} {η : Bool → ℂ → ℂ}
  {θ : Fin M.cover.size → TR.StripSections 1 p}
  {r : ℝ} {b : M.data.Parameter} {β : ℝ} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] {u' : X' → H.Surface} {v' : X' → ℂ}
  {Pm' Pp' E' : Set X'} {Φ : X → X'}

/-- **The zero.**  If a section with the values of a transferred pair stands for the moved twisted
curve off the discs, with small readings there, it is a matched zero. -/
theorem isMatchedZero_of_hasPairValues [BorderedRiemannSurface X] [CompactSpace X]
    (h : D.HasPairValues s η θ r) (hr : D.cut.rOut < r) (hrR : r < D.radius)
    (hT : D.IsTransfer b β s η u' v' Pm' Pp' E' Φ) {hv : IsStripMap v Pm Pp}
    {hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)}
    (hp' : p ≠ ⊤) {K : H.StructureFamily} {x' y' : H.Generator}
    {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h' : IsSimpleCurve H K x' y' ρ' Pm' Pp' E' u' v') {c : P}
    (hc : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) = J c) (hcb : (c, b) ∈ M.domain)
    (hreg : M.data.IsRegular b)
    (hadapt : let w := M.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w)
    (hE : E.Finite)
    (hθ : ∀ i, ∀ z, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p θ i) z‖ < M.radius)
    (hpoint : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∉ E → q ∈ D.far D.cut.rOut →
      M.point i q (M.cover.patch (M.cover.frameChange M.centre) θ i q) = u' (Φ q)) :
    D.IsMatchedZero hv hbd s ((c, b), θ) := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  obtain ⟨hρ0, hρ3, hρR⟩ := D.gluingRadius_spec
  have hfar : D.far D.cut.rOut ⊆ D.far D.gluingRadius :=
    far_anti (by linarith [D.cut.rIn_lt_rOut])
  refine ⟨hT.small, ⟨hcb, hreg⟩, fun q hq => ?_, (h.matchValue_eq hr hrR hT).symm, fun i => ?_⟩
  · by_cases hqf : q ∈ D.far D.gluingRadius
    · have hnP : q ∉ Pm ∪ Pp := fun hP => hq (hv.subset_boundary hP)
      rw [← hT.map q hqf hnP]
      have := h'.source.1
      have := h'.source.2
      exact h'.isStripMap.re_mem_Ioo fun hb => hq ((hT.boundary_iff q hqf).1 hb)
    obtain ⟨k, w, ⟨hw, hwi⟩, rfl⟩ : ∃ k, q ∈ D.sheet k '' (closedBall 0 D.gluingRadius ∩
        {w | 0 ≤ w.im}) := by
      by_contra hne
      exact hqf fun k hk => hne ⟨k, hk⟩
    have hwb : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨closedBall_subset_ball (by linarith) hw, hwi⟩
    have hlt := (hv.re_mem_Ioo hq)
    rw [(D.sheet_spec k hwb).2.2, eastPoint_re] at hlt
    rw [hT.shift k w hwb, eastPoint_re]
    exact hlt
  have hlift := M.ae_jetExpr_eq_zero_of_lift (u' := u') (Φ := Φ) hv hK h' hreg hadapt
    (isOpen_far D.cut_lt) (hT.continuousOn.mono hfar) (hT.injOn.mono hfar)
    (fun a ha => ⟨(hT.mem_iff a (hfar ha)).1, (hT.mem_iff a (hfar ha)).2.1⟩)
    (fun a ha => hT.boundary_iff a (hfar ha)) (fun a ha => hT.map a (hfar ha)) hbd hE hcb.2 θ i
    fun z hz hzΩ => by
      obtain ⟨hzs, hq, hqE⟩ := M.of_mem_offEast hz.1
      refine ⟨hθ i z, ?_⟩
      have hrep : CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p θ i) z =
          M.cover.patch (M.cover.frameChange M.centre) θ i
            (chartPoint (M.cover.chart i) z) := by
        rw [← M.patch_eq_rep hv hp' (M.isFrame hbd hv) θ hq (subset_tsupport _ hz.2),
          (M.chartPoint_mem hzs).2, ContinuousLinearEquiv.apply_symm_apply]
      rw [hrep]
      exact hpoint i _ hq hqE hzΩ
  have hdisc := fun k => (ae_restrict_iff' (isOpen_openMergeRegion t₀ r).measurableSet).1
    (h.ae_disc_equation hr hrR hT (hv := hv) (hbd := hbd) hp' hcb k)
  have hint : ∀ᵐ x ∂volume.restrict strip, x.1 < 1 := by
    rw [← FloerAnalysis.TR.restrict_interior_strip]
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    rw [show (strip : Set (ℝ × ℝ)) = Icc (0 : ℝ) 1 ×ˢ univ from rfl, interior_prod_eq,
      interior_Icc] at hx
    exact hx.1.2
  filter_upwards [hlift, hint, ae_restrict_of_ae (hdisc true), ae_restrict_of_ae (hdisc false)]
    with x hx hx1 hdt hdf htgt hψ
  set q := chartPoint (M.cover.chart i) x
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = x := by
    rw [show (M.cover.chart i).toFun q = toC x from (M.cover.chart i).right_inv' htgt,
      ContinuousLinearEquiv.apply_symm_apply]
  by_cases hqΩ : q ∈ D.far D.cut.rOut
  · have hterm : D.chartTerm s θ i x = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hl
      · subst hl
        rcases lt_or_ge D.cut.rOut ‖edgeCoord t₀ x‖ with hw | hw
        · simp [sheetTerm, D.cutDerivative_bump_eq_zero hw]
        · refine absurd ?_ (hqΩ l)
          refine ⟨edgeCoord t₀ x, ⟨mem_closedBall_zero_iff.2 hw,
            edgeCoord_im_nonneg hx1.le⟩, ?_⟩
          rw [sheet, planePoint_edgeCoord]
      · rfl
    rw [hterm, map_zero, add_zero, M.lead_eq_pathLead, M.zero_eq_pathZero]
    have := hx htgt hψ hqΩ
    rw [hc] at this
    exact this
  obtain ⟨k, w, ⟨hw, hwi⟩, hqw⟩ : ∃ k, q ∈ D.sheet k '' (closedBall 0 D.cut.rOut ∩
      {w | 0 ≤ w.im}) := by
    by_contra hne
    exact hqΩ fun k hk => hne ⟨k, hk⟩
  obtain ⟨hd, hcw, -⟩ := D.sheet_spec k ⟨closedBall_subset_ball D.cut_lt hw, hwi⟩
  rw [hqw] at hd hcw
  obtain rfl : i = D.chart k := by
    by_contra hne
    exact hψ ((D.weights_of_mem hd).1 i hne).1
  have hxO : x ∈ openMergeRegion t₀ r := by
    refine ⟨hx1, ?_⟩
    rw [coordOf, hxq] at hcw
    rw [hcw]
    exact (mem_closedBall_zero_iff.1 hw).trans_lt hr
  rw [M.lead_of_east (D.not_disjoint_chart k), M.zero_of_east (D.not_disjoint_chart k)]
  cases k
  · exact hdf hxO
  · exact hdt hxO

end BorderedFloer.Isotopy.East.DoublePair
