/-
Motion by translation of the kernels of models at the map of a twisted curve, from a regular zero.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.CentredRegular
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Immersed

/-!
# Motion by translation of twisted curves

At a point of a space of tautological maps of twisted curves the kernel of the derivative of any
model centred at a curve of the map is made of velocities of translates by allowed amounts, if a
model has a regular zero there whose nearby zeros are the nearby solutions, and these are translates
of the map by allowed amounts.  So pieces of zeros can carry this property to the maps of a generic
structure.

## Main results

* `BorderedFloer.Isotopy.MovesByTranslation`: the property.
* `BorderedFloer.Isotopy.CurveModel.movesByTranslation_of_regular`: it holds at a regular zero.
* `BorderedFloer.Isotopy.MovesByTranslation.surjective_and_finrank_ker`: **regularity** of every
  model centred at a curve of index one that is not trivial, if the twist does not depend on the
  height.
* `BorderedFloer.Isotopy.MovesByTranslation.bijective`: **regularity** of every model centred at a
  curve of index zero, if the map is isolated.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Asymptotics Function HeegaardFloer FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open Strips Strips.Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}

/-- **The kernels at a map move by translation**, by amounts in `R`.  For every model centred at an
embedded curve of `K` with tautological map `w`, whose small zeros have nearby tautological maps
among the solutions `Sol` and whose derivative is Fredholm and completed by finitely many
directions, the vectors of the kernel are velocities of translates. -/
def MovesByTranslation
    (Sol : H.structuresSplitOver V →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) (R : Set ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : H.structuresSplitOver V)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
    {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hc : H.IsCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v) (hv : IsStripMap v Pm Pp)
    (hp' : p ≠ ⊤) {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L') {δ δ₁ : ℝ} (_ : M.IsChangeRadius δ) (_ : 0 ≤ δ₁) (_ : δ₁ < δ)
    {ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p}
    (_ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤ δ₁)
    (_ : M.curve ξ.1 = u) (_ : IsTautological H.1 Pm Pp u v w)
    (_ : ((0 : M.data.Parameter), ξ) ∈
      M.structureDomain hv (M.isFrame hc.boundary hv) (ContinuousLinearMap.id ℝ M.data.Parameter))
    (_ : M.structureEquation hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) = 0)
    (_ : ((M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ M.data.Parameter _)).IsFredholm)
    {m : ℕ} (Y : Fin m → DirectionOf H.1 V)
    (_ : ∀ l, ∃ (c : Fin m → ℝ)
      (a : M.data.Parameter × (M.cover.system hv (M.isFrame hc.boundary hv)).sections p),
        M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
            (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) a +
          ∑ i, c i • M.structureDirection hv (M.isFrame hc.boundary hv) hL' hp'
            (ContinuousLinearMap.id ℝ M.data.Parameter) (Y i) K (0, ξ) = l)
    (_ : ∀ U ∈ 𝓝 w, ∀ᶠ a in 𝓝 (K, ((0 : M.data.Parameter), ξ)),
      M.structureEquation hv (M.isFrame hc.boundary hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) a.1 a.2 = 0 →
        ∃ w'' ∈ U, w'' ∈ Sol a.1 ∧
          IsTautological H.1 Pm Pp (M.curve a.2.2.1) (M.data.deform a.2.1) w'')
    (a : M.data.Parameter × (M.cover.system hv (M.isFrame hc.boundary hv)).sections p)
    (_ : M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) a = 0),
    M.IsTranslation R ξ.1 a.1 a.2.1

namespace MovesByTranslation

variable {Sol : H.structuresSplitOver V →
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {R : Set ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : H.structuresSplitOver V}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X] {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {U₀ : Set P} {p₀ : P} {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type}
  [Fintype ι] [Fintype κ] (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hc : H.IsCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v) (hv : IsStripMap v Pm Pp)
  (hp : 2 < p) (hp' : p ≠ ⊤)
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L') {δ δ₁ : ℝ} (hδ : M.IsChangeRadius δ) (hδ₁ : 0 ≤ δ₁) (hlt : δ₁ < δ)
  {ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p}
  (hread : ∀ i a,
    ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤ δ₁)
  (hu : M.curve ξ.1 = u) (hw : IsTautological H.1 Pm Pp u v w)
  (hdom : ((0 : M.data.Parameter), ξ) ∈
    M.structureDomain hv (M.isFrame hc.boundary hv) (ContinuousLinearMap.id ℝ M.data.Parameter))
  (hzero : M.structureEquation hv (M.isFrame hc.boundary hv) hL' hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) = 0)
  (hfred : ((M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ M.data.Parameter _)).IsFredholm)
  {m : ℕ} (Y : Fin m → DirectionOf H.1 V)
  (hdir : ∀ l, ∃ (c : Fin m → ℝ)
    (a : M.data.Parameter × (M.cover.system hv (M.isFrame hc.boundary hv)).sections p),
      M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) a +
        ∑ i, c i • M.structureDirection hv (M.isFrame hc.boundary hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) (Y i) K (0, ξ) = l)
  (hsol : ∀ U ∈ 𝓝 w, ∀ᶠ a in 𝓝 (K, ((0 : M.data.Parameter), ξ)),
    M.structureEquation hv (M.isFrame hc.boundary hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) a.1 a.2 = 0 →
      ∃ w'' ∈ U, w'' ∈ Sol a.1 ∧
        IsTautological H.1 Pm Pp (M.curve a.2.2.1) (M.data.deform a.2.1) w'')
  (hlevel : ∀ l, ∃ q ∈ E, v q = M.data.centre l)
  (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
    (closedBall (M.data.centre l') (M.data.bump l').rOut))
  (hpatch : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < M.radius)
include hp hδ hδ₁ hlt hread hu hw hdom hzero hfred hdir hsol hlevel hsep hpatch

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 800000 in
/-- **Regularity at a map whose kernels move by translation.**  If the twist does not depend on the
height, in a model centred at an embedded curve of the map that is not trivial, with index one,
small zeros of nearby structures among the solutions and finitely many directions completing the
derivative, the derivative is onto and its kernel is a line. -/
theorem surjective_and_finrank_ker (hmv : MovesByTranslation Sol R p K w)
    (hH : ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (hindex : (((M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ M.data.Parameter _)).toLinearMap.index : ℤ) +
      Module.finrank ℝ M.data.Parameter = 1)
    (hne : ∃ q, u q ∉ x.1) :
    Surjective (M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)) ∧
      Module.finrank ℝ (M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).ker = 1 := by
  obtain ⟨c, hcP, hcv, r, hr, hrb, hI⟩ :=
    (isSimpleCurve_of_isCurve hc).exists_moving_point hH K.2 M.data hne
  exact M.surjective_and_finrank_ker_of_motion hv hc.boundary hp hp' hc K.2 hL' hu hfred Y hdir
    (fun a => hmv M hc hv hp' hL' hδ hδ₁ hlt hread hu hw hdom hzero hfred Y hdir hsol a) hindex
    hlevel hsep hpatch (fun i hi => injective_mfderiv_surface M.data hc
      (fun s hs => (K.2.2 s hs).1) hi)
    hcP hcv hr hrb hI

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 800000 in
/-- **Regularity at a map whose kernels do not move.**  In a model centred at an embedded curve of
the map with index zero, small zeros of nearby structures among the solutions and finitely many
directions completing the derivative, the derivative is bijective. -/
theorem bijective (hmv : MovesByTranslation Sol {0} p K w)
    (hindex : (((M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ M.data.Parameter _)).toLinearMap.index : ℤ) +
      Module.finrank ℝ M.data.Parameter = 0) :
    Bijective (M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)) :=
  M.bijective_of_motion hv hc.boundary hp hp' hc K.2 hL' hu hfred Y hdir
    (fun a => hmv M hc hv hp' hL' hδ hδ₁ hlt hread hu hw hdom hzero hfred Y hdir hsol a) hindex
    hlevel hsep hpatch fun _ hi => injective_mfderiv_surface M.data hc
      (fun s hs => (K.2.2 s hs).1) hi

end MovesByTranslation

namespace CurveModel

variable {X' : Type} [TopologicalSpace X'] [cs' : ChartedSpace (EuclideanHalfSpace 2) X']
  [BorderedRiemannSurface X'] [CompactSpace X'] {P' : Type} [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀' : Set P'} {p₀' : P'}
  {u' : X' → H.Surface} {v' : X' → ℂ} {Pm' Pp' E' : Set X'} {ι' κ' : Type} [Fintype ι']
  [Fintype κ'] (M' : CurveModel H V J' U₀' p₀' u' v' Pm' Pp' E' ι' κ') {p : ℝ≥0∞} [Fact (1 ≤ p)]

-- unifying the spaces of sections of both models is slow
set_option maxHeartbeats 800000 in
/-- **A regular zero makes the kernels move by translation.**  At a small zero with derivative
onto of the equation of `K`, with tautological maps continuous near it, that lifts the nearby
solutions to nearby zeros, where the solutions of `K` near its map are its translates by small
amounts in `R`. -/
theorem movesByTranslation_of_regular (hp : 2 < p) (hp' : p ≠ ⊤) (hv' : IsStripMap v' Pm' Pp')
    (hbd' : ∀ q ∈ (𝓡∂ 2).boundary X' \ (Pm' ∪ Pp' ∪ E'),
      ((v' q).re = 1 ∧ u' q ∈ H.alphaSet) ∨ ((v' q).re = 0 ∧ u' q ∈ H.betaSet))
    (hPm' : Pm'.ncard = H.genus) (hEb' : E' ⊆ (𝓡∂ 2).boundary X')
    {L'' : Fin M'.cover.size → Fin M'.cover.size → X' → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL'' : M'.cover.IsFrame L'') {δ' δ₁' : ℝ} (hδ' : M'.IsChangeRadius δ') (hδ₁' : 0 ≤ δ₁')
    (hlt' : δ₁' < δ') {K : H.structuresSplitOver V}
    {z₀ : M'.data.Parameter × (M'.cover.system hv' (M'.isFrame hbd' hv')).sections p}
    (hread' : ∀ i a,
      ‖CR.rep (combine (M'.cover.reading hv' (M'.isFrame hbd' hv')) p z₀.2.1 i) a‖ ≤ δ₁')
    (hadapt' : ∀ᶠ b in 𝓝 z₀.1, let g := M'.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X',
        BorderedRiemannSurface.IsAdapted C (cy := cs') g ∧ @IsStripMap X' _ C g Pm' Pp')
    (hdom' : z₀ ∈
      M'.structureDomain hv' (M'.isFrame hbd' hv') (ContinuousLinearMap.id ℝ M'.data.Parameter))
    (hzero' : M'.structureEquation hv' (M'.isFrame hbd' hv') hL'' hp'
      (ContinuousLinearMap.id ℝ M'.data.Parameter) K z₀ = 0)
    (hsurj' : Surjective (M'.structureDeriv hv' (M'.isFrame hbd' hv') hL'' hp'
      (ContinuousLinearMap.id ℝ M'.data.Parameter) K z₀))
    [FiniteDimensional ℝ (M'.structureDeriv hv' (M'.isFrame hbd' hv') hL'' hp'
      (ContinuousLinearMap.id ℝ M'.data.Parameter) K z₀).ker]
    {Sol : H.structuresSplitOver V →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {Φ : M'.data.Parameter × (M'.cover.system hv' (M'.isFrame hbd' hv')).sections p →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hΦ : ∀ᶠ z in 𝓝 z₀, IsTautological H.1 Pm' Pp' (M'.curve z.2.1) (M'.data.deform z.1) (Φ z))
    (hΦc : ContinuousAt Φ z₀)
    (hmem : ∀ᶠ a in 𝓝 (K, z₀), M'.structureEquation hv' (M'.isFrame hbd' hv') hL'' hp'
      (ContinuousLinearMap.id ℝ M'.data.Parameter) a.1 a.2 = 0 → Φ a.2 ∈ Sol a.1)
    (hlifts : ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (K, Φ z₀), q.2 ∈ Sol q.1 →
      ∃ z, dist z z₀ < ε ∧ M'.structureEquation hv' (M'.isFrame hbd' hv') hL'' hp'
        (ContinuousLinearMap.id ℝ M'.data.Parameter) q.1 z = 0 ∧ Φ z = q.2)
    {R : Set ℝ} (hR : 0 ∈ R)
    (horbit : ∀ ε > (0 : ℝ), ∀ᶠ a in 𝓝 (Φ z₀), a ∈ Sol K →
      ∃ τ : ℝ, |τ| < ε ∧ τ ∈ R ∧ translate τ (Φ z₀) = a) :
    MovesByTranslation Sol R p K (Φ z₀) := by
  intro X _ cs _ _ P _ _ J U₀ p₀ u v Pm Pp E ι κ _ _ M x y ρs hc hv hp'' L' hL' δ δ₁ hδ hδ₁ hlt ξ
    hread hu hw hdom hzero hfred m Y hdir hsol a ha
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hw' := hΦ.self_of_nhds
  refine M.exists_translate_motion hv hc.boundary hp hp' hc K.2 hL' hδ hδ₁ hlt hread hu hdom
    hzero hfred Y hdir hw M' hv' hbd' hPm' hEb' hL'' hδ' hδ₁' hlt' hread' hadapt' hdom' hzero'
    hsurj' hw' (fun ε hε => ?_) hR (fun ε hε => ?_) ha
  · -- nearby solutions of the centred model are nearby zeros
    obtain ⟨r, hr, hrΦ⟩ := Metric.eventually_nhds_iff.1 hΦ
    obtain ⟨N, hN, U, hU, hNU⟩ := mem_nhds_prod_iff.1 (hlifts (min ε r) (lt_min hε hr))
    filter_upwards [hsol U hU, (continuous_fst.tendsto _).eventually hN] with q hq hqN h0
    obtain ⟨w'', hw''U, hw''S, hw''T⟩ := hq h0
    obtain ⟨z, hz, hz0, (hzw : Φ z = w'')⟩ := hNU (mk_mem_prod hqN hw''U) hw''S
    exact ⟨z, hz.trans_le (min_le_left _ _), hz0, w'', hw''T,
      hzw ▸ hrΦ (hz.trans_le (min_le_right _ _))⟩
  · -- nearby zeros at the structure are translates by little
    have hK : Tendsto (fun z => (K, z)) (𝓝 z₀) (𝓝 (K, z₀)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hΦc.tendsto.eventually (horbit ε hε), hK.eventually hmem, hΦ]
      with z hz hzS hzT h0
    obtain ⟨τ, hτε, hτR, hτ⟩ := hz (hzS h0)
    exact ⟨τ, hτε, hτR, hτ ▸ hzT⟩

end CurveModel

end BorderedFloer.Isotopy
