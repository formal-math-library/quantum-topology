/-
The chords of the glued curves of two merging sheets of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueChords
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGlueFacts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.SimpleCriterion

/-!
# The chords of the glued curves of two merging sheets of a twisted curve

A point of the glued surface at east infinity is either an old puncture off the two discs, near
which the glued map is that of the model and so keeps the chord, or one of the punctures of the
piece of the half-plane, with the chords between the outer ends of the two chords of the pair.
The twist moves nothing near the puncture of the diagram, so that there the glued map itself is
holomorphic.  So with the moved heights the glued map carries the chords of the set which the pair
resolves.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.eventually_glued_chords`: the chords.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover DiscBranchedCover FloerAnalysis
open BorderedRiemannSurface EuclideanHalfSpace

open private continuousOn_invFunOn sheet_zero_eq rims isClosed_rims of_notMem_rims notMem_rims
  mem_east_outer_iff mem_boundary_left hasChord_right exists_labels from
  Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueChords

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Linear
open Strips.East.DoublePair (gluedProj)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ}
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- Near a puncture the maps of families near that of the curve are it times the exponential of
something small. -/
private theorem exists_exp_nhd (h : IsCurveData H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    (∀ᶠ η in 𝓝 η₀, (∀ q, M.curve η q = H.puncture ↔ q ∈ E) ∧
        ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
          ((v q).re = 1 ∧ M.curve η q ∈ H.alphaSet) ∨
            ((v q).re = 0 ∧ M.curve η q ∈ H.betaSet)) ∧
      ∀ q ∈ E, ∀ ε > (0 : ℝ), ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        (∀ r ∈ O, r ∉ Pm ∪ Pp ∧ (r ∈ E → r = q) ∧ u r ∈ H.endChart.source) ∧
        ∀ᶠ η in 𝓝 η₀, ∀ r ∈ O, M.curve η r ∈ V ∧ ∃ w : ℂ, ‖w‖ < ε ∧
          M.curve η r ∈ H.endChart.source ∧
            H.endChart (M.curve η r) = H.endChart (u r) * Complex.exp w := by
  have := ‹BorderedRiemannSurface X›.toT2Space
  have : SecondCountableTopology (EuclideanHalfSpace 2) := by
    unfold EuclideanHalfSpace
    infer_instance
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) X
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hcc : c ≤ c' := (le_max_left c 0).trans hc'.le
  have hnear := M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
    fun i x => (hη₀ i x).trans (le_max_left c 0)
  refine ⟨hnear.mono fun η hη => M.curve_facts hv hbd hp' hδ hc'δ hη, fun q hq ε hε => ?_⟩
  have hqP : q ∉ Pm ∪ Pp := fun hP => disjoint_left.1 h.punctures.2.2.2 hP hq
  have hsrc : u q ∈ H.endChart.source := (h.eq_puncture_iff q).2 hq ▸ H.endChart_spec.1
  have hVev : ∀ᶠ a in 𝓝 η₀ ×ˢ 𝓝 q, M.curve a.1 a.2 ∈ V := by
    have h1 := (M.continuousAt_curve hv hbd hp hp' hδ hc hη₀ q).tendsto
    rw [nhds_prod_eq, hu, (h.eq_puncture_iff q).2 hq] at h1
    exact h1.eventually hV
  have hwev : ∀ᶠ a : (Fin M.cover.size → TR.StripSections 1 p) × X in 𝓝 η₀ ×ˢ 𝓝 q,
      ∃ w : ℂ, ‖w‖ < ε ∧ M.curve a.1 a.2 ∈ H.endChart.source ∧
        H.endChart (M.curve a.1 a.2) = H.endChart (u a.2) * Complex.exp w := by
    by_contra hn
    obtain ⟨ns, hns, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
    obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 hns
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually hnear)
    have hshift := tendsto_add_atTop_nat N
    have h3 := M.isExpNear_curve hv hbd h.punctures.2.2.2 hp hp' hδ hc'δ
      (fun i x => (hη₀ i x).trans hcc) hu (h1.comp hshift)
      (fun n => hN (n + N) (Nat.le_add_left N n)) q hq ε hε
    obtain ⟨n, hn'⟩ := ((tendsto_id.prodMk (h2.comp hshift)).eventually h3).exists
    exact hbad (n + N) hn'
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 (hVev.and hwev)
  refine ⟨interior ({r | pb r} ∩ u ⁻¹' H.endChart.source) ∩ (Pm ∪ Pp ∪ (E \ {q}))ᶜ,
    isOpen_interior.inter ?_, ⟨mem_interior_iff_mem_nhds.2 (inter_mem hpb
      (h.continuous.1.continuousAt.preimage_mem_nhds (H.endChart.open_source.mem_nhds hsrc))),
      fun h' => h'.elim hqP fun h'' => h''.2 rfl⟩, fun r hr => ⟨fun h' => hr.2 (.inl h'),
      fun hrE => by_contra fun hne => hr.2 (.inr ⟨hrE, hne⟩), (interior_subset hr.1).2⟩, ?_⟩
  · exact (h.punctures.1.subset (union_subset_union_right _ sdiff_subset)).isClosed.isOpen_compl
  · exact hpa.mono fun η hη r hr => hP hη (interior_subset hr.1).1

variable {t₀ : ℝ} {D : DoublePair M t₀} {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ} {X' : Type}
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'}
  {j : ℂ → X'}

omit [BorderedRiemannSurface X] [CompactSpace X] in
include hv hbd in
/-- **An old puncture keeps its chord.** -/
private theorem hasChord_left (h : D.IsGlued b β s f i j)
    (hd : IsCurveData H Js x y ρs Pm Pp E u v)
    {η : Fin M.cover.size → TR.StripSections 1 p} {K : H.StructureFamily}
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform b q).re ∈ Ioo (0 : ℝ) 1)
    (hU : Continuous (D.gluedCurve s η i j)) {B : Set ℂ} (hB : B.Finite)
    (hsec : ∀ O : Set ℂ, IsOpen O → (∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ sec : ℂ → X',
      ContinuousOn sec O → (∀ z ∈ O, sec z ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f (sec z) = z) →
        CauchyTransform.IsSurfaceCurveOn K (fun z => H.twist z (D.gluedCurve s η i j (sec z))) id O)
    (hpunct : ∀ q, M.curve η q = H.puncture ↔ q ∈ E)
    (hside : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ M.curve η q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ M.curve η q ∈ H.betaSet))
    {δ : ℝ} (hδ : δ ≤ 1) (hray : ∀ (a a' : H.Surface) (w : ℂ), ‖w‖ < δ →
      a ∈ H.endChart.source → a' ∈ H.endChart.source → a ≠ H.puncture →
      a ∈ H.alphaSet ∪ H.betaSet → a' ∈ H.alphaSet ∪ H.betaSet →
      H.endChart a' = H.endChart a * Complex.exp w →
        w.im = 0 ∧ ∀ i, a' ∈ range (H.arc i) ↔ a ∈ range (H.arc i))
    {O : Set X} (hO : IsOpen O) {q : X} (hq : q ∈ O) (hqE : q ∈ E) (hrims : Disjoint O (rims D))
    (hiso : ∀ r ∈ O, r ∉ Pm ∪ Pp ∧ (r ∈ E → r = q) ∧ u r ∈ H.endChart.source)
    (hrel : ∀ r ∈ O, M.curve η r ∈ V ∧ ∃ w : ℂ, ‖w‖ < δ ∧
      M.curve η r ∈ H.endChart.source ∧
        H.endChart (M.curve η r) = H.endChart (u r) * Complex.exp w)
    {c : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u q c) :
    H.HasChord (D.gluedCurve s η i j) (i q) c := by
  have : Nonempty X := ⟨q⟩
  have := h.surface.1
  have := h.surface.2
  set U := D.gluedCurve s η i j with hUdef
  have hout : O ⊆ D.outer := fun r hr =>
    (of_notMem_rims D (p := p) (disjoint_left.1 hrims hr)).1
  have hUi : ∀ r ∈ O, U (i r) = M.curve η r := fun r hr => by
    rw [hUdef, h.gluedCurve_left η (hout hr),
      (of_notMem_rims D (disjoint_left.1 hrims hr)).2 s η]
  have hio : ∀ O' ⊆ O, IsOpen O' → IsOpen (i '' O') := fun O' hO' hO'o =>
    h.isOpen_left O' hO'o fun l => (hrims.mono_left hO').mono_right <|
      subset_trans (image_mono (inter_subset_inter_left _ (closedBall_subset_closedBall (by
        obtain ⟨h1, h3, -⟩ := D.gluingRadius_spec
        linarith [D.cut.rIn_lt_rOut]))))
        (subset_iUnion (fun k => D.sheet k '' (closedBall 0 D.cut.rOut ∩ {w | 0 ≤ w.im})) l)
  have hinj : InjOn i O := h.injOn_left.mono hout
  have hinv : ∀ r ∈ O, Function.invFunOn i O (i r) = r := fun r hr => hinj.leftInvOn_invFunOn hr
  have hib : ∀ r ∈ O, i r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X := fun r hr =>
    mem_boundary_left h hv hre (hout hr) (hiso r hr).1
  have hN : i '' O ∈ 𝓝 (i q) := (hio O subset_rfl hO).mem_nhds ⟨q, hq, rfl⟩
  refine hasChord_of_exp (u := u ∘ Function.invFunOn i O) (N := i '' O)
    ((hib q hq).2 (hd.punctures.2.1 (.inr hqE)))
    (hasChord_image hO hq hinj (h.continuousOn_left.mono hout) hio hib
      (fun r hr => congrArg u (hinv r hr)) hc) hU
    ((hUi q hq).trans ((hpunct q).2 hqE)) hδ hray hN
    (hd.continuous.1.comp_continuousOn (continuousOn_invFunOn hO hinj hio)) ?_ ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    simp only [Function.comp_apply, hinv r hr, hUi r hr]
    refine ⟨(hiso r hr).2.2, fun hne e => hne ?_, (hrel r hr).2⟩
    rw [(hiso r hr).2.1 ((hd.eq_puncture_iff r).1 e)]
  · rintro _ ⟨r, hr, rfl⟩ hne hb
    simp only [Function.comp_apply, hinv r hr, hUi r hr]
    have hn : r ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E) := ⟨(hib r hr).1 hb, fun h' => h'.elim
      (hiso r hr).1 fun hrE => hne (congrArg i ((hiso r hr).2.1 hrE))⟩
    constructor
    · rcases hbd r hn with h' | h'
      exacts [.inl h'.2, .inr h'.2]
    · rcases hside r hn with h' | h'
      exacts [.inl h'.2, .inr h'.2]
  · intro e he z hz ht hzO
    obtain ⟨r, hr, hrz⟩ := hzO
    have hW : IsStripMap (gluedProj f) (i '' Pm) (i '' Pp) :=
      h.isDiscMap.1.isStripMap_stripInv h.isDiscMap.2 (fun _ => rfl)
        (fun _ => h.map_eq_one_iff.symm) fun _ => h.map_eq_neg_one_iff.symm
    have hmem : U (param e z) ∈ V ∧ U (param e z) ∈ H.endChart.source := by
      rw [← hrz, hUi r hr]
      obtain ⟨hV', w, -, hs, -⟩ := hrel r hr
      exact ⟨hV', hs⟩
    have hc' := isSurfaceCurveOn_param_of_sections (H := H.1) hW
      (TwistedDiagram.continuous_moving hW hU (fixed_gluedCurve h η hd.fixed)) hK hB
      (fun O' hO' hOB sec hs hsv => TwistedDiagram.isSurfaceCurveOn_moving
        (hsec O' hO' hOB sec hs hsv) hsv) he
    -- near the puncture nothing moves
    have hsame : ∀ q', U q' ∈ H.endChart.source →
        H.moving (i '' Pm) (i '' Pp) U (gluedProj f) q' = U q' := fun q' hq' => by
      by_cases hP : q' ∈ i '' Pm ∪ i '' Pp
      · exact TwistedDiagram.moving_of_mem hP
      · rw [TwistedDiagram.moving_of_notMem hP]
        exact H.twist.toFun_of_notMem _ _ fun h' => disjoint_left.1 H.twist.disjoint_support h' hq'
    have h0 := EastInfinity.differentiableAt_endChart_comp_of_eq (J := K)
      (U := H.moving (i '' Pm) (i '' Pp) U (gluedProj f) ∘ param e)
      ((hc'.smooth z ⟨hz, ht⟩).contMDiffAt (hc'.isOpen.mem_nhds ⟨hz, ht⟩))
      ((hK.2 _ (Ioo_subset_Icc_self (hc'.strip z ⟨hz, ht⟩))).2 _
        (by rw [Function.comp_apply, hsame _ hmem.2]; exact hmem.1))
      (hc'.equation z ⟨hz, ht⟩) (by rw [Function.comp_apply, hsame _ hmem.2]; exact hmem.2)
    refine h0.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (U ∘ param e) z := (hU.comp_continuousOn ((continuousOn_param e).mono
      fun a ha => ha.2)).continuousAt (hc'.isOpen.mem_nhds ⟨hz, ht⟩)
    filter_upwards [hcont.eventually_mem (H.endChart.open_source.mem_nhds hmem.2)] with a ha
    simp only [Function.comp_apply, hsame _ ha]

/-- **The glued map carries the chords of the set which the pair resolves**: near the parameter
and family of the curve, at every matched zero whose glued map is continuous, solves the equation
on the sections and is small on the piece. -/
theorem eventually_glued_chords {l : ℕ} {hl : l < ρs.length}
    {τ : Finset (Fin (4 * k) × Fin (4 * k))}
    (h : IsCurveData H Js x y (ρs.set l τ) Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hp : 2 < p) (hp' : p ≠ ⊤) {t : Fin (ρs.set l τ).length → ℝ}
    {lab : E → Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k))} (ht : StrictMono t)
    (hlab : BijOn lab univ {e | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    {i₀ : Fin (ρs.set l τ).length} (hi₀ : (i₀ : ℕ) = l) (D : DoublePair M (t i₀))
    {cs : Bool → Fin (4 * k) × Fin (4 * k)} (hD : D.HasChords ρs[l] τ cs)
    (hpair : ∀ b, ∃ hb : D.puncture b ∈ E, lab ⟨D.puncture b, hb⟩ = (i₀, cs b))
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)), D.IsMatchedZero hv hbd a.1 a.2 →
        (∀ z ∈ D.piece a.1, ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius) →
        ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
          (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
          Continuous (D.gluedCurve a.1 a.2.2 i j) →
          ∀ B : Set ℂ, B.Finite →
          (∀ O : Set ℂ, IsOpen O → (∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ sec : ℂ → X',
            ContinuousOn sec O → (∀ z ∈ O, sec z ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f (sec z) = z) →
              CauchyTransform.IsSurfaceCurveOn (J a.2.1.1)
                (fun z => H.twist z (D.gluedCurve a.1 a.2.2 i j (sec z))) id O) →
          ∃ (t' : Fin ρs.length → ℝ)
            (lab' : D.gluedEast a.1 i j → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
            StrictMono t' ∧ BijOn lab' univ {e | e.2 ∈ ρs[(e.1 : ℕ)]} ∧
              ∀ q : D.gluedEast a.1 i j, gluedProj f q = 1 + t' (lab' q).1 * Complex.I ∧
                H.HasChord (D.gluedCurve a.1 a.2.2 i j) q (lab' q).2 := by
  have := ‹BorderedRiemannSurface X›.toT2Space
  obtain ⟨r₀, hr₀, hr₁, hray⟩ := exists_ray_of_exp H.1
  obtain ⟨hglobal, hold⟩ := exists_exp_nhd hv hbd h hV hp hp' hδ hc hη₀ hu
  choose O hOo hqO hOiso hOev using fun q : E => hold q q.2 r₀ hr₀
  have := (h.punctures.1.subset (subset_union_right : E ⊆ _)).to_subtype
  have hη : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.2) (𝓝 (0, (M.base, η₀))) (𝓝 η₀) :=
    (continuous_snd.comp continuous_snd).tendsto' _ _ rfl
  have hbz : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.1.2.2) (𝓝 (0, (M.base, η₀))) (𝓝 0) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).tendsto'
      _ _ rfl
  filter_upwards [hη.eventually (hglobal.and (eventually_all.2 hOev)),
    hbz.eventually (eventually_strictMono_heightShift M.data.bump)]
    with a ⟨⟨hpunct, hside⟩, hrel⟩ hmono hz hsmall β X' _ _ f i j hg hU B hB hsec
  have hlen : (ρs.set l τ).length = ρs.length := List.length_set
  -- the levels of the old punctures and of the new ones
  have hlevel : ∀ q : E, (q : X) ∈ D.outer → gluedProj f (i q) =
      1 + ((heightShift M.data.bump a.2.1.2.2 (1 + t (lab q).1 * Complex.I)).im : ℂ) * Complex.I :=
    fun q hq => by
      rw [hg.gluedProj_left hq fun hP => disjoint_left.1 h.punctures.2.2.2 hP q.2,
        M.data.deform_of_mem_boundary _ (h.punctures.2.1 (.inr q.2)), (hch q).1]
      exact Complex.ext (by simp) (by simp)
  have hβ : (heightShift M.data.bump a.2.1.2.2 (1 + t i₀ * Complex.I)).im = t i₀ + β := by
    obtain ⟨hbE, -⟩ := hpair true
    have h1 := hg.shift true 0 ⟨mem_ball_self (D.spec true).radius.1,
      show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl⟩
    rw [sheet_zero_eq D true, M.data.deform_of_mem_boundary _ (h.punctures.2.1 (.inr hbE)),
      (D.spec true).puncture.2.2] at h1
    simp [h1, eastPoint]
  have hnew : ∀ z, z = (a.1.1 : ℂ) ∨ z = -(a.1.2 : ℂ) → gluedProj f (j z) =
      1 + ((heightShift M.data.bump a.2.1.2.2 (1 + t i₀ * Complex.I)).im : ℂ) * Complex.I :=
    fun z hz' => by
      obtain ⟨hzp, -, hc⟩ := hg.root_mem hz'
      rw [hg.gluedProj_right hzp, hc, hβ]
      simp [eastPoint]
  obtain ⟨hR, hR'⟩ := hasChord_right hg hD (hz.differentiableOn_reading hp hp') hz.matched hsmall
  obtain ⟨lab', hbij, hspec⟩ := exists_labels hg hlab hi₀ hD hpair
  refine ⟨fun m => (heightShift M.data.bump a.2.1.2.2 (1 + t (m.cast hlen.symm) * Complex.I)).im,
    lab', fun m m' hm => hmono (ht hm), hbij, fun q => ?_⟩
  rcases hspec q with ⟨r, hr, he, hq⟩ | ⟨he, hq⟩ | ⟨h0, he, hq⟩
  · obtain ⟨hrE, hrne⟩ := (mem_east_outer_iff D).1 ⟨r.2, hr⟩
    rw [hq, ← he]
    refine ⟨hlevel r hr, ?_⟩
    exact hasChord_left hv hbd hg h (M.split _ hz.regular.1.1) hz.re_mem hU hB hsec hpunct hside
        hr₁ hray (O := O r ∩ (rims D)ᶜ) ((hOo r).inter (isClosed_rims D).isOpen_compl)
        ⟨hqO r, notMem_rims D hrE hrne⟩ r.2 (disjoint_left.2 fun _ hx => hx.2)
        (fun x hx => hOiso r x hx.1) (fun x hx => hrel r x hx.1) (hch r).2
  · rw [hq, he]
    exact ⟨hnew _ (.inl rfl), hR⟩
  · rw [hq, he]
    exact ⟨hnew _ (.inr rfl), hR' h0⟩

end BorderedFloer.Isotopy.East.DoublePair

end
