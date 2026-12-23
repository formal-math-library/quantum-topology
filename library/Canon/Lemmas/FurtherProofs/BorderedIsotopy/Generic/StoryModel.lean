/-
The regular model centred at a twisted curve of index zero, or of index one below or above.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveIndex
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.CentredTransfer
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.EmbeddedChart
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Index.CentreIndex

/-!
# The regular model at a twisted curve

In a model at an embedded twisted curve, below a change radius, the small zeros of nearby
structures have tautological maps near that of the curve in its class.  So if the kernels at the
map move by translation, as at a generic structure, and finitely many directions complete the
derivative at the section of the curve, that derivative is onto.  At a curve of index zero of any
twist it is bijective, and at one of index one its kernel is a line if the twist does not depend on
the height.

## Main results

* `BorderedFloer.Isotopy.translate_mem_tautMaps_of_eq`: the maps of a twist moved up.
* `BorderedFloer.Isotopy.translate_mem_tautMaps`: translations act if the twist is the same at all
  heights.
* `BorderedFloer.Isotopy.CurveModel.eventually_exists_mem_tautMaps`: the small zeros.
* `BorderedFloer.Isotopy.CurveModel.surjective_and_finrank_ker_at_curve`,
  `BorderedFloer.Isotopy.CurveModel.bijective_at_curve`: **regularity**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open ContinuousLinearMap (IsFredholm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}

section Translate

variable {H : AnalyticBorderedDiagram Z} {T T' : Twist H}
  {c : IsConnected (H.alphaSet ∪ T.support)ᶜ ∧
    IsConnected ({H.puncture} ∪ H.betaSet ∪ T.support)ᶜ}
  {c' : IsConnected (H.alphaSet ∪ T'.support)ᶜ ∧
    IsConnected ({H.puncture} ∪ H.betaSet ∪ T'.support)ᶜ}
  {f : ∀ a ∈ H.alphaSet, a ∈ T.bot 0 '' H.betaSet → a ∉ T.support}
  {f' : ∀ a ∈ H.alphaSet, a ∈ T'.bot 0 '' H.betaSet → a ∉ T'.support}
  {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {r : ℝ}

/-- The tautological maps of a twist, moved up, are those of the twist moved up. -/
theorem translate_mem_tautMaps_of_eq (hT : ∀ z, T' (z + r * Complex.I) = T z)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : w ∈ tautMaps ⟨H, T, c, f⟩ J x y n ρs) :
    translate (-r) w ∈ tautMaps ⟨H, T', c', f'⟩ J x y n ρs := by
  obtain ⟨hn, X, _, _, Pm, Pp, E, u, v, hc, hw⟩ := h
  exact ⟨fun a ha => hasWindingAt_translate (hn a ha) (fun z hz =>
    Adjunction.notMem_points_sphere (isSimpleCurve_of_isCurve hc) hw ha hz) (-r),
    X, _, _, Pm, Pp, E, u, _, hc.translate_of_eq hT, isTautological_translate hw r⟩

end Translate

variable {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
  {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ} {V : Set H.Surface}

/-- **Translations act on the tautological maps** for a twist that is the same at all heights. -/
theorem translate_mem_tautMaps {J : H.StructureFamily}
    (hH : ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a) (τ : ℝ) :
    ∀ w ∈ tautMaps H J x y n ρs, translate τ w ∈ tautMaps H J x y n ρs := fun w hw => by
  simpa using translate_mem_tautMaps_of_eq (T' := H.twist) (c' := H.connected_support)
    (f' := H.free_below) (fun z => funext fun a => hH z a (-τ)) hw

namespace CurveModel

open Linear

variable [CompactSpace X] [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {U₀ : Set P} {p₀ : P} {ι : Type} [Fintype ι]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin ρs.length)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hc : H.IsCurve (J p₀ : H.StructureFamily) x y ρs Pm Pp E u v) (hn : H.IsDomain Pm Pp u v n)
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  (hw : IsTautological H.1 Pm Pp u v w) (hV : V ∈ 𝓝 H.puncture)
  (hp : 2 < p) (hp' : p ≠ ⊤) {δ : ℝ} (hδ : M.IsChangeRadius δ)
  (ξ : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
    (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p)
  (hcurve : M.curve ξ.1 = u)
  (hsm : ∀ i, IsSmoothDecaying (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i)))
  (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ δ / 2)
  (hread : ∀ i a, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
    (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p ξ.1 i) a‖ ≤ δ / 2)
  (hdom' : (M.base, ξ.1) ∈ gluedDomain
    (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) M.domain
    fun _ => M.radius)
  (hL' : M.cover.IsFrame
    (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ.1)))

include hn hw hV hp hδ hcurve hsm hξ hread in
omit [FiniteDimensional ℝ P] in
/-- **The small zeros have nearby maps in the class.** -/
theorem eventually_exists_mem_tautMaps
    {U : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} (hU : U ∈ 𝓝 w) :
    ∀ᶠ a : H.structuresSplitOver V × (M.data.Parameter ×
        (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p) in
      𝓝 (⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩, (0, ξ)),
      M.structureEquation (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) a.1 a.2 = 0 →
        ∃ w'' ∈ U, w'' ∈ tautMaps H (a.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs ∧
          IsTautological H.1 Pm Pp (M.curve a.2.2.1) (M.data.deform a.2.1) w'' := by
  have hv := (isSimpleCurve_of_isCurve hc).isStripMap
  have hbd := hc.boundary
  have hL := M.isFrame hbd hv
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  have hsplit := M.split p₀ M.isOpen_params.2.1
  have hR := isEmbeddedReference_of_isCurve M.data hc hV hsplit rfl
  have hPm : Pm.ncard = H.genus := by
    rw [← hc.asymptotic.1.1.ncard_image, hc.asymptotic.1.2, CurveProjection.ncard_generator]
  obtain ⟨O, hO, Φ, hΦc, hΦ⟩ :=
    M.exists_continuousOn_tautological hv hbd hPm hp hp' hδ hδ2 hread
  have hΦ₀ : Φ (0, ξ.1) = w := by
    have h0 : IsTautological H.1 Pm Pp u v (Φ (0, ξ.1)) := by
      simpa only [hcurve, DeformationData.deform_zero] using hΦ _ (mem_of_mem_nhds hO)
    exact h0.unique hw
  have hfib := M.isFibreStructure_valueStructure hv hbd hδ (fun i => (hsm i).smooth)
    fun i q hq => (hξ i q hq).trans_lt hδ2
  have hbr := M.eventually_gluedMap_path_eq_zero_iff hv hbd hp hp' hδ hδ2 hread hfib
    fun i q hq hψ hqE => M.lead_eq_valueStructure hv hq hqE
      (M.cutoff_one i q hq (subset_tsupport _ (by
        rw [Function.mem_support,
          (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one i) q hψ).self_of_nhds]
        exact one_ne_zero)))
      ((hξ i q hq).trans_lt (hδ2.trans_le hδ.le_radius))
  let Λ := sectionIncl (M.cover.system hv hL) p (ContinuousLinearMap.id ℝ M.data.Parameter)
  have hΛ : Λ ((0 : M.data.Parameter), ξ) = ((0 : M.data.Parameter), ξ.1) := by
    simp only [Λ, sectionIncl_apply, map_zero]
  have hT : Tendsto (fun a : H.structuresSplitOver V ×
      (M.data.Parameter × (M.cover.system hv hL).sections p) => (a.1, Λ a.2))
      (𝓝 (⟨J p₀, hsplit⟩, ((0 : M.data.Parameter), ξ)))
      (𝓝 (⟨J p₀, hsplit⟩, ((0 : M.data.Parameter), ξ.1))) := by
    have h := (continuous_fst.prodMk (Λ.continuous.comp continuous_snd)).tendsto
      ((⟨J p₀, hsplit⟩ : H.structuresSplitOver V), ((0 : M.data.Parameter), ξ))
    simp only [Function.comp_def, hΛ] at h
    exact h
  have hlim : Tendsto Φ (𝓝 ((0 : M.data.Parameter), ξ.1)) (𝓝 w) :=
    hΦ₀ ▸ (hΦc.continuousAt hO).tendsto
  have hev := M.eventually_mem_tautMaps_of_solves hc hn hw hV hR hp hp' hδ hδ2 hread hcurve hO hΦ
    hΦc
  filter_upwards [hT.eventually hev, hT.eventually hbr,
    hT.eventually ((continuous_snd.tendsto _).eventually hO),
    hT.eventually ((continuous_snd.tendsto _).eventually (hlim.eventually hU))]
    with a hmem hiff hOa hUa h0
  have h1 := (M.coe_structureEquation (hv := hv) (hL := hL) (hL' := hL') (hp' := hp')
    (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) a.1 a.2).symm.trans (congrArg Subtype.val h0)
  have hΛa : Λ a.2 = (a.2.1, a.2.2.1) := by
    simp only [Λ, sectionIncl_apply, ContinuousLinearMap.id_apply]
  have hT' := hΦ _ hOa
  have hm := hmem (hiff.1 h1)
  simp only [hΛa] at hT' hm hUa
  exact ⟨Φ (a.2.1, a.2.2.1), hUa, hm, hT'⟩

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 800000 in
include hn hw hV hp hδ hcurve hsm hξ hread hdom' in
/-- **Regularity at a curve of index one** in a model centred at it, where the kernels move by
translation, for a twist that is the same at all heights. -/
theorem surjective_and_finrank_ker_at_curve {R : Set ℝ}
    (hmv : MovesByTranslation
      (fun K : H.structuresSplitOver V =>
        tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) R p
      ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ w)
    (hH : ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (hindex : H.embeddedIndex x y n ρs = 1) (hg : 0 < H.genus) {Va : H.Surface → ℂ}
    (hVa : IsAngularField H Va) (hord : ∀ i, 2 ≤ M.data.order i)
    (hcentre : ∀ q, M.centre =ᶠ[𝓝 q] u ∨ Va (u q) ≠ 0 ∧ Va (M.centre q) ≠ 0)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    (hdom : ((0 : M.data.Parameter), ξ) ∈
      M.structureDomain (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
        (ContinuousLinearMap.id ℝ M.data.Parameter))
    (hzero : M.structureEquation (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ (0, ξ) = 0)
    (hL₀ : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre)
      (M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p))))
    (hne : ∃ q, u q ∉ x.1)
    {m : ℕ} (Y : Fin m → DirectionOf H.1 V)
    (hdir : ∀ l, ∃ (c : Fin m → ℝ) (a : M.data.Parameter ×
        (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p),
      M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter)
          ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ) a +
        ∑ i, c i • M.structureDirection (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) (Y i)
          ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ) = l) :
    Surjective (M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter)
        ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ)) ∧
      Module.finrank ℝ (M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter)
        ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ)).ker = 1 := by
  have hs := isSimpleCurve_of_isCurve hc
  have hv := hs.isStripMap
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  obtain ⟨_, -, hT, hF, -⟩ := M.exists_isFredholm_structureDeriv hv hc.boundary
    (ContinuousLinearMap.id ℝ M.data.Parameter) hp hp' hδ ξ hsm hδ2 hξ hdom' hL₀
  have hsplit := M.split p₀ M.isOpen_params.2.1
  have hi := M.index_operator_add_finrank_eq_levelWeight hv hc.boundary hs hV hsplit hn hVa hg hord
    (Fintype.card_fin _) hcentre hp hp' hδ hsm hδ2 hξ hdom' hL'
  rw [← embeddedIndex_eq_levelWeight hc hn hV hsplit hVa, hindex] at hi
  refine hmv.surjective_and_finrank_ker M hc hv hp hp' hL' hδ (half_pos hδ.pos).le hδ2 hread hcurve
    hw hdom hzero ((iff_of_eq (congrArg (fun T => IsFredholm T) hT)).2 hF) Y hdir
    (fun U hU => M.eventually_exists_mem_tautMaps hc hn hw hV hp hp' hδ ξ hcurve hsm hξ hread hL'
      hU) (exists_centre_east hc hE) hsep
    (fun i q hq => (hξ i q hq).trans_lt (hδ2.trans_le hδ.le_radius)) hH ?_ hne
  rw [congrArg (fun T : _ →L[ℝ] _ => T.toLinearMap.index) hT]
  exact_mod_cast hi

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 800000 in
include hn hw hV hp hδ hcurve hsm hξ hread hdom' in
/-- **Regularity at a curve of index zero** in a model centred at it, where the kernels do not
move. -/
theorem bijective_at_curve
    (hmv : MovesByTranslation
      (fun K : H.structuresSplitOver V =>
        tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) {0} p
      ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ w)
    (hindex : H.embeddedIndex x y n ρs = 0) (hg : 0 < H.genus) {Va : H.Surface → ℂ}
    (hVa : IsAngularField H Va) (hord : ∀ i, 2 ≤ M.data.order i)
    (hcentre : ∀ q, M.centre =ᶠ[𝓝 q] u ∨ Va (u q) ≠ 0 ∧ Va (M.centre q) ≠ 0)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    (hdom : ((0 : M.data.Parameter), ξ) ∈
      M.structureDomain (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
        (ContinuousLinearMap.id ℝ M.data.Parameter))
    (hzero : M.structureEquation (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ (0, ξ) = 0)
    (hL₀ : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre)
      (M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p))))
    {m : ℕ} (Y : Fin m → DirectionOf H.1 V)
    (hdir : ∀ l, ∃ (c : Fin m → ℝ) (a : M.data.Parameter ×
        (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p),
      M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter)
          ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ) a +
        ∑ i, c i • M.structureDirection (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) (Y i)
          ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ) = l) :
    Bijective (M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter)
      ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ)) := by
  have hs := isSimpleCurve_of_isCurve hc
  have hv := hs.isStripMap
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  obtain ⟨_, -, hT, hF, -⟩ := M.exists_isFredholm_structureDeriv hv hc.boundary
    (ContinuousLinearMap.id ℝ M.data.Parameter) hp hp' hδ ξ hsm hδ2 hξ hdom' hL₀
  have hsplit := M.split p₀ M.isOpen_params.2.1
  have hi := M.index_operator_add_finrank_eq_levelWeight hv hc.boundary hs hV hsplit hn hVa hg hord
    (Fintype.card_fin _) hcentre hp hp' hδ hsm hδ2 hξ hdom' hL'
  rw [← embeddedIndex_eq_levelWeight hc hn hV hsplit hVa, hindex] at hi
  refine hmv.bijective M hc hv hp hp' hL' hδ (half_pos hδ.pos).le hδ2 hread hcurve
    hw hdom hzero ((iff_of_eq (congrArg (fun T => IsFredholm T) hT)).2 hF) Y hdir
    (fun U hU => M.eventually_exists_mem_tautMaps hc hn hw hV hp hp' hδ ξ hcurve hsm hξ hread hL'
      hU) (exists_centre_east hc hE) hsep
    (fun i q hq => (hξ i q hq).trans_lt (hδ2.trans_le hδ.le_radius)) ?_
  rw [congrArg (fun T : _ →L[ℝ] _ => T.toLinearMap.index) hT]
  exact_mod_cast hi

end CurveModel

end BorderedFloer.Isotopy
