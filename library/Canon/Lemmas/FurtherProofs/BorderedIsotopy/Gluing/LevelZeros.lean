/-
The zeros near the twisted curve of a level are translates.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.ZeroTautological
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Constancy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.StructureZeros

/-!
# The zeros near the twisted curve of a level

Where the tautological maps of a class near each one are its translates, the zeros near the
section of an embedded curve of the class are curves with the tautological maps of translates of
its own: they are embedded curves with nearby tautological maps, so of the same class.  This is
what the normalisation of a level asks of them.

## Main results

* `BorderedFloer.Isotopy.CurveModel.eventually_translate_of_solves`: nearby zeros are translates.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy.CurveModel

open Strips Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ)
  {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Nearby zeros are translates.**  If the tautological maps of the class near each one are its
translates, a zero near the section of an embedded curve of the class is a curve with the
tautological map of a translate. -/
theorem eventually_translate_of_solves (hV : V ∈ 𝓝 H.puncture)
    (hc : H.IsCurve J x y ρs Pm Pp E u v) (hn : H.IsDomain Pm Pp u v n)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJp : Jp p₀ = (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)) (hv : IsStripMap v Pm Pp)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {ξ : Fin M.cover.size → TR.StripSections 1 p} (hu : M.curve ξ = u)
    (hrep : ∀ i z,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ i) z‖ ≤ c)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w)
    (hdisc : ∀ w : tautMaps H J x y n ρs, ∀ᶠ w' in 𝓝 w, ∃ τ, translate τ w.1 = w'.1) :
    ∀ᶠ zb in 𝓝 ((0 : M.data.Parameter), ξ),
      M.SolvesPathEquations hv hc.boundary (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) zb →
        let U := M.curve zb.2
        let d := M.data.deform zb.1
        ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
          (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (τ : ℝ),
          @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d ∧
            IsTautological H.1 Pm Pp U d (translate τ w) := by
  have hs := isSimpleCurve_of_isCurve hc
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hPm : Pm.ncard = H.genus := by
    rw [← hc.asymptotic.1.1.ncard_image, hc.asymptotic.1.2, CurveProjection.ncard_generator]
  have hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u :=
    isEmbeddedReference_of_isCurve M.data hc hV hJ rfl
  -- the continuous tautological map
  obtain ⟨W, hW, T, hT, hTt⟩ :=
    M.exists_continuousOn_tautological hv hc.boundary hPm hp hp' hδ hcδ hrep
  have hT0 : T (0, ξ) = w := by
    refine IsTautological.unique ?_ hw
    have := hTt _ (mem_of_mem_nhds hW)
    rwa [hu, M.data.deform_zero] at this
  have hTlim : Tendsto T (𝓝 ((0 : M.data.Parameter), ξ)) (𝓝 w) :=
    hT0 ▸ ((hT _ (mem_of_mem_nhds hW)).continuousAt hW).tendsto
  -- translates among the maps of the class
  have hmem : w ∈ tautMaps H J x y n ρs := ⟨fun a ha => Adjunction.hasWindingAt_domain hw hn ha,
    X, _, cs, Pm, Pp, E, u, v, hc, hw⟩
  have hdisc' := hdisc ⟨w, hmem⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at hdisc'
  -- curves
  have hK : (⟨Jp p₀, M.split p₀ M.isOpen_params.2.1⟩ : H.structuresSplitOver V) =
      ⟨(J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface), hJ⟩ := Subtype.ext hJp
  have hev := M.eventually_isCurve_path hv hc.boundary hV hR hp hp' hδ hcδ hrep hu
  rw [hK] at hev
  have hpath := ((tendsto_const_nhds.prodMk_nhds tendsto_id :
      Tendsto (fun zb => ((⟨(J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface), hJ⟩ :
        H.structuresSplitOver V), zb)) (𝓝 ((0 : M.data.Parameter), ξ)) _)).eventually hev
  filter_upwards [hpath, hW, hTlim.eventually (hs.eventually_isDomain hw hn),
    hTlim.eventually hdisc',
    (continuous_fst.tendsto ((0 : M.data.Parameter), ξ)).eventually
      (M.data.eventually_exists_adapted hv)] with zb hcurve hzW hdom htr ⟨C, hC, _⟩ hz
  have hcz := hcurve hz C hC
  have hsz := @isSimpleCurve_of_isCurve k Z H X _ C J x y ρs Pm Pp E _ _ hcz
  have hdz := @hdom X _ C H.twist H.connected_support H.free_below J x y ρs Pm Pp E _ _ hsz
    (hTt _ hzW)
  obtain ⟨τ, hτ⟩ := htr ⟨T zb, fun a ha => Adjunction.hasWindingAt_domain (hTt _ hzW) hdz ha,
    X, _, C, Pm, Pp, E, _, _, hcz, hTt _ hzW⟩ rfl
  exact ⟨C, J, x, y, ρs, τ, hsz, hτ ▸ hTt _ hzW⟩

end BorderedFloer.Isotopy.CurveModel
