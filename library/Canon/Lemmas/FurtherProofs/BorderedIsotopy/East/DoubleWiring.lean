/-
The end at two merging sheets of a twisted curve from a regular model.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleWiring
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleCurve
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleEnd
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNearness
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleSetup

/-!
# The end at two merging sheets of a twisted curve from a regular model

In a model at a twisted curve with two merging sheets the unknowns of an end are the parameters of
the deformations and the sections, at the fixed structure.  Where the derivative of the equation is
bijective, so is that of the equation with the terms of the pair, and the glued curves form one end.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.exists_regular_equation`: the equation in the unknowns.
* `BorderedFloer.Isotopy.CurveModel.exists_isEndAt_of_set`: the end at a weak splitting or shuffle.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis Function

open private contDiffAt_projected from Canon.Lemmas.BorderedFloer.Strips.East.DoubleWiring
open private gluedMap_fixed from Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleNearness

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Linear
open Strips.East.DoublePair (gluedProj unknowns contDiff_unknowns)

set_option maxSynthPendingDepth 3

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cX : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The equation in the unknowns.**  At a zero of the equation of a structure at which its
derivative is bijective, the equation with the terms of the pair is smooth in the unknowns, has a
bijective derivative in them and vanishes exactly at the solutions. -/
theorem exists_regular_equation (hp : 2 < p) (hp' : p ≠ ⊤) {Js : H.structuresSplitOver V}
    (hJs : J p₀ = Js.1) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    (ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p)
    (hξ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) x‖ ≤ c)
    (K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (hzero : M.structureEquation hv (M.isFrame hbd hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp' (.id ℝ M.data.Parameter) Js
      (0, ξ) = 0)
    (hbij : Bijective (M.structureDeriv hv (M.isFrame hbd hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK) hp' (.id ℝ M.data.Parameter) Js
      (0, ξ))) :
    ∃ Φ : (ℝ × ℝ) × (M.data.Parameter × (M.cover.system hv (M.isFrame hbd hv)).sections p) →
        (M.cover.system hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK)).values p,
      ContDiffAt ℝ 1 Φ (0, (0, ξ)) ∧ Φ (0, (0, ξ)) = 0 ∧
      Bijective (fderiv ℝ Φ (0, (0, ξ)) ∘L .inr ℝ (ℝ × ℝ) _) ∧
      ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)),
        Φ a = 0 ↔ D.SolvesEquations hv hbd a.1 (unknowns (M := M.toCurveModel) hv hbd a.2) := by
  have hδr : c < M.radius := hc.trans_le hδ.le_radius
  have hL := M.isFrame hbd hv
  have L' := SourceCover.isFrame_valueFrame hv hL hK
  let idP := ContinuousLinearMap.id ℝ M.data.Parameter
  refine Exists.elim (D.exists_doubleMap hv hbd hp hp' hδ hc ξ.1 hξ K hK hKeq) fun ε h₁ =>
    Exists.elim h₁.2 fun Φ h₂ => ?_
  have hε := h₁.1
  have hΦ := h₂.1
  have hΦ0 := h₂.2.1
  have hΦv := h₂.2.2.1
  have hΦz := h₂.2.2.2
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  let π := M.valueProjection (p := p) (hv := hv) L'
  let e := unknowns (M := M.toCurveModel) (p := p) hv hbd
  have hec : ContDiff ℝ ∞ e := contDiff_unknowns hv hbd
  have hdom' : (M.base, ξ.1) ∈
      gluedDomain (M.cover.reading hv hL) M.domain fun _ => M.radius :=
    mem_gluedDomain_of_bound M.isOpen_domain.2 (fun _ => hδr) hξ
  have hdom : ((0 : M.data.Parameter), ξ) ∈ M.structureDomain (p := p) hv hL idP :=
    mem_gluedDomain_of_bound M.isOpen_params.2.2.2 (fun _ => hδr) hξ
  have hO : ball (0 : ℝ × ℝ) ε ×ˢ gluedDomain (M.cover.reading hv hL) M.domain
      (fun _ => M.radius) ∈ 𝓝 ((0 : ℝ × ℝ), e (0, ξ)) :=
    (isOpen_ball.prod (isOpen_gluedDomain hp hp' _ M.isOpen_domain.1 _)).mem_nhds
      ⟨mem_ball_self hε, hdom'⟩
  -- without merging it is the equation of the structure
  have hslice : ∀ w, π (Φ (0, e w)) = M.structureEquation hv hL L' hp' idP Js w := fun w => by
    rw [hΦ0]
    refine (congrArg π ?_).trans
      (M.valueProjection_coe hp' (M.structureEquation hv hL L' hp' idP Js w))
    refine Eq.trans ?_ (M.coe_structureEquation Js w).symm
    exact gluedMap_fixed M hJs _ _ (w.1, w.2.1)
  have hsm := contDiffAt_projected hΦ hO hec π
  refine ⟨fun a => π (Φ (a.1, e a.2)), hsm, (hslice _).trans hzero, ?_, ?_⟩
  · have h1 := (hsm.differentiableAt one_ne_zero).hasFDerivAt.comp ((0 : M.data.Parameter), ξ)
      (hasFDerivAt_prodMk_right (0 : ℝ × ℝ) _)
    rw [(h1.congr_of_eventuallyEq (.of_forall fun w => (hslice w).symm)).unique
      (M.hasFDerivAt_structureEquation hp Js hdom)]
    exact hbij
  have hb : ∀ᶠ a : (ℝ × ℝ) × (M.data.Parameter × (M.cover.system hv hL).sections p) in
      𝓝 (0, (0, ξ)), a.1 ∈ ball (0 : ℝ × ℝ) ε :=
    continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  have hz := ((hec.continuous.comp continuous_snd).tendsto'
    ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)) (M.base, ξ.1) rfl).eventually hΦz
  filter_upwards [hb, hz] with a ha hz
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (hz.2 a.1 ha)
  · have := congrArg Subtype.val h
    exact (congrArg Subtype.val (M.valueProjection_coe hp' ⟨_, hΦv a.1 (e a.2)⟩)).symm.trans this
  · show π _ = 0
    rw [show Φ (a.1, e a.2) = 0 from h, map_zero]

end BorderedFloer.Isotopy.East.DoublePair

namespace BorderedFloer.Isotopy.CurveModel

open Strips Linear Isotopy.East
open Strips.East.DoublePair (gluedProj unknowns contDiff_unknowns)

set_option maxSynthPendingDepth 3

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cX : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end at a weak splitting or shuffle.**  Let a twisted curve with the chords `ρs.set l τ`,
`τ` a weak splitting or shuffle of `ρs[l]`, of index one less than that of `ρs`, carry a model in
which the derivative of the equation is bijective.  If for the small pairs of its merging sheets the
maps with chords `ρs` near its tautological map are those of nearby matched zeros, the maps near it
are one end. -/
theorem exists_isEndAt_of_set (hv : IsStripMap v Pm Pp) {Js : H.structuresSplitOver V}
    (hJs : J p₀ = Js.1) (hV : V ∈ 𝓝 H.puncture) {A : H.Surface → ℂ} (hA : IsAngularField H A)
    {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ} {hl : l < ρs.length}
    {τ : Finset (Fin (4 * k) × Fin (4 * k))} (hτ : IsWeakSplitting ρs[l] τ ∨ IsWeakShuffle ρs[l] τ)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hchart : ∀ w : tautMaps H (Js.1 : H.StructureFamily) x y n ρs,
      ∃ Θ : OpenPartialHomeomorph (tautMaps H (Js.1 : H.StructureFamily) x y n ρs) ℝ,
        w ∈ Θ.source)
    (hc : H.IsCurve (Js.1 : H.StructureFamily) x y (ρs.set l τ) Pm Pp E u v)
    (hn : H.IsDomain Pm Pp u v n)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : IsTautological H.1 Pm Pp u v v₀)
    (hindex : H.embeddedIndex x y n ρs = H.embeddedIndex x y n (ρs.set l τ) + 1)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u) {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (hzero : M.structureEquation hv (M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ) = 0)
    (hbij : Bijective (M.structureDeriv hv (M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ)))
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hnear : ∀ (t : Fin (ρs.set l τ).length → ℝ)
      (lab : E → Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k)))
      (i₀ : Fin (ρs.set l τ).length) (D : DoublePair M (t i₀))
      (cs : Bool → Fin (4 * k) × Fin (4 * k)), StrictMono t →
      BijOn lab univ {e : Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k)) |
        e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]'e.1.2} →
      (∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2) →
      (i₀ : ℕ) = l → D.radius ≤ R₀ → D.HasChords (ρs[l]'hl) τ cs →
      (∀ b, ∃ hb : D.puncture b ∈ E, lab ⟨D.puncture b, hb⟩ = (i₀, cs b)) →
      ∀ U ∈ 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)), ∀ᶠ w' in 𝓝 v₀,
      w' ∈ tautMaps H (Js.1 : H.StructureFamily) x y n ρs →
      ∃ a ∈ U, D.IsMatchedZero hv hc.boundary a.1 ((p₀, a.2.1), a.2.2.1) ∧
        ∃ (β : ℝ) (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 2) X')
          (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1 β a.1 f i j ∧
          IsTautological H.1 (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2.1 i j) (gluedProj f) w') :
    ∃ N L, Orbits.IsEndAt (M := Orbits.timed (tautMaps H (Js.1 : H.StructureFamily) x y n ρs))
      (v₀.prodMk Orbits.clock) N L := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  let L' := SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK
  have := (M.cover.system hv (M.isFrame hc.boundary hv)).completeSpace_sections hp hp'
  have := (M.cover.system hv L').completeSpace_values (p := p) hp'
  have : CompleteSpace M.data.Parameter := FiniteDimensional.complete ℝ _
  have hs := isSimpleCurve_of_isCurve hc
  have hEb : E ⊆ (𝓡∂ 2).boundary X := fun q hq => hc.punctures.2.1 (.inr hq)
  have hne : ρs.set l τ ≠ ρs := fun h => by
    simp [h] at hindex
  -- the pair
  obtain ⟨t, lab, ht, hlab, hch⟩ := hc.chords
  obtain ⟨i₀, D, cs, hi₀, hR, hD, hpair⟩ := exists_doublePair M hl hs hV Js.2 hτ hlab hch
    (lt_min hR₀ (show (0 : ℝ) < 1 / 2 by norm_num))
  have hR2 : D.radius ≤ 1 / 2 := hR.trans (min_le_right _ _)
  have hcurve := D.eventually_isCurve_gluedCurve hv hc.boundary hc hn hV hA Js.2 hindex
    hρs hp hp' ht hlab hch hi₀ hD hpair hδ hcδ hξ hu
  have hnear' := hnear t lab i₀ D cs ht hlab hch hi₀ (hR.trans (min_le_left _ _)) hD hpair
  -- its equation and tautological maps in the unknowns
  refine Exists.elim (D.exists_regular_equation hv hc.boundary hp hp' hJs hδ hcδ ξ hξ K hK hKeq
    hzero hbij) fun Φ hΦ => ?_
  refine Exists.elim (D.exists_continuousOn_tautological hv hc.boundary hp hp' hR2 hs hδ hcδ hξ
    hu) fun O hOT => Exists.elim hOT.2 fun T hT => ?_
  have hO := hOT.1
  let e := unknowns (M := M.toCurveModel) (p := p) hv hc.boundary
  let E' := fun a : (ℝ × ℝ) × (M.data.Parameter ×
    (M.cover.system hv (M.isFrame hc.boundary hv)).sections p) => (a.1, e a.2)
  have he : Continuous E' := continuous_fst.prodMk
    ((contDiff_unknowns (M := M.toCurveModel) (p := p) (m := 1) hv hc.boundary).continuous.comp
      continuous_snd)
  have he0 := he.tendsto' ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)) (0, M.base, ξ.1) rfl
  refine D.exists_isEndAt hs hne hchart ⟨fun a ha => Adjunction.hasWindingAt_domain hv₀ hn ha,
    X, _, _, Pm, Pp, E, u, v, hc, hv₀⟩ hv hc.boundary hp hp'
    (contDiff_unknowns (M := M.toCurveModel) (p := p) hv hc.boundary) (w₀ := (0, ξ)) rfl
    hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2 (T := fun a => T (E' a)) (he0 hO) ?_ ?_ ?_ ?_
  · exact ContinuousOn.comp hT.1 he.continuousOn fun a ha => ha
  · refine (hT.2.1 (E' (0, 0, ξ)) (mem_of_mem_nhds hO) rfl).unique ?_
    show IsTautological H.1 Pm Pp (M.curve ξ.1) (M.data.deform 0) v₀
    rw [hu, M.data.deform_zero]
    exact hv₀
  · filter_upwards [((continuous_fst.comp continuous_snd).tendsto' _ (0 : M.data.Parameter)
      rfl).eventually (M.data.eventually_exists_adapted hv), he0 hO, he0.eventually hcurve]
      with a had haO hcu hm
    obtain ⟨β, X', _, _, f, i, j, hg⟩ := D.exists_isGlued hEb hm.regular.1.2 hR2 hm.small.1
      hm.small.2.1 hm.small.2.2.1 hm.small.2.2.2 (had.imp fun C hC =>
        ⟨@BorderedRiemannSurface.IsAdapted.surface X _ C cX _ hC.1, hC.2⟩)
    have hcu' := hcu hm β X' f i j hg
    have h1 := hcu'.1
    rw [show J (E' a).2.1.1 = Js.1 from hJs] at h1
    exact ⟨β, X', _, _, f, i, j, hg, h1, hcu'.2, hT.2.2 _ haO hm β X' f i j hg⟩
  · intro U hU
    refine (hnear' _ (inter_mem hU (he0 hO))).mono fun w' hw' hmem => ?_
    refine Exists.elim (hw' hmem) fun a ha => ⟨a, ha.1.1, ha.2.1, ?_⟩
    obtain ⟨β, X', _, _, f, i, j, hg, hw⟩ := ha.2.2
    exact (hT.2.2 _ ha.1.2 ha.2.1 β X' f i j hg).unique hw

end BorderedFloer.Isotopy.CurveModel
