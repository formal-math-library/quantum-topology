/-
A closed Kirby diagram presents a closed oriented four-manifold.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Closing
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Glue
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Outward
import Canon.Lemmas.Kirby.DottedConnected

/-!
# Capping a closed diagram

The handlebody of a diagram whose boundary is homeomorphic to a connected sum of copies of
`S¹ × S²` is closed up by a hollow ball: the thickening of the handlebody and four-space are glued
along the frontiers of rounded pieces, the flows becoming one, and a homeomorphism along its
orbits carries a smooth copy of the hollow ball onto the complement of the handlebody.

## Main results

* `Handlebody.exists_isDottedPresentation_closed`: the closed manifold, from the
  data of the link.
* `HandleCalculus.KirbyDiagram.exists_capping`: a closed diagram presents a closed manifold.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

open Kirby

namespace HandleCalculus.Handlebody

/-- The closed manifold with the data of a dotted link whose handlebody has the boundary of a
connected sum of copies of `S¹ × S²`. -/
theorem exists_isDottedPresentation_closed {n m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {d : Set (Fin n)}
    (T : Knot.Tube L.toLink) (c : Fin n → ℂ) (ε : ℝ) (f : Fin m ↪ Fin n)
    (hS : IsDotConfiguration (c '' d) ε) (hf : range f = dᶜ)
    (hd : ∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ‖secondCoord x - c i‖ ≤ ε})
    (hlk : ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) {k : ℕ}
    (b : ↥{x : Trace.hollow (fun j => attachingMap T (f j)) (c '' d) ε |
        (x : Trace fun j => attachingMap T (f j)) ∈
          Trace.hollowBoundary (fun j => attachingMap T (f j)) (c '' d) ε} ≃ₜ
      ↥(frontier (Trisection.model k))) :
    ∃ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier ∧
      ConnectedSpace X.carrier ∧ IsDottedPresentation L d X.carrier X.orientation := by
  have h : IsHollowData T f (c '' d) ε := by
    refine ⟨hS, fun j p a ha => lt_of_not_ge fun hle => ?_⟩
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨q, -, hq⟩ := (hd i hi).2.symm.subset (show T (f j) p ∈ _ from hle)
    obtain ⟨e, -, -⟩ := T.injective (s := q.1) (w := q.2) (t := p.1) (w' := p.2) hq
    exact (hf.subset (mem_range_self j)) (e ▸ hi)
  set S := c '' d with hSdef
  obtain ⟨Θ⟩ := nonempty_thickening T f
  obtain ⟨δ, ρ, φ, hr, hρ, hφ, hφ0, hφa, hB, hW, hBW, hWB⟩ :=
    Thickening.exists_outward (Θ := Θ) h
  obtain ⟨S', ε', ψ, R, hS', hψ, hψ0, hψa, hRc, hRn, hR, hRY, hY, ⟨T', hT'⟩, hfY, hRF, ⟨r⟩⟩ :=
    HandleCalculus.exists_closingPiece k
  set B := Θ.body S ε with hBdef
  set W₁ := ρ '' B with hW₁def
  obtain ⟨hemb, hrange, hBc⟩ := Θ.exists_closedEmbedding h
  have hBn : IsConnected B := by
    have hpc := Trace.isPreconnected_hollow (fun j => attachingMap T (f j)) S ε h.attachingMap_mem
      hS.isPreconnected_hollowBall ⟨_, hS.single_mem_hollowBall⟩
    refine ⟨⟨_, Or.inl (mem_image_of_mem Θ.ball hS.single_mem_hollowBall)⟩, ?_⟩
    rw [hBdef, ← Θ.image_hollow h]
    exact hpc.image _ Θ.continuous_traceMap.continuousOn
  -- the frontier of the rounded body is the boundary of the hollowed trace
  set A := {x : Trace.hollow (fun j => attachingMap T (f j)) S ε |
    (x : Trace fun j => attachingMap T (f j)) ∈
      Trace.hollowBoundary (fun j => attachingMap T (f j)) S ε}
  have hfr : frontier W₁ = ρ '' ((fun x : Trace.hollow (fun j => attachingMap T (f j)) S ε =>
      Θ.traceMap x) '' A) := by
    rw [hW.isClosed.frontier_eq]
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      rw [(Thickening.exists_rounded_chart h hr hρ hy).2, not_not] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact mem_image_of_mem ρ ⟨⟨x, hx.1⟩, hx, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hy : Θ.traceMap x ∈ B := hrange.subset (mem_range_self x)
      refine ⟨mem_image_of_mem ρ hy, fun hi => ?_⟩
      exact (Thickening.exists_rounded_chart h hr hρ hy).2.1 hi ⟨x, hx, rfl⟩
  let e₁ : ↥(frontier W₁) ≃ₜ ↥A := (Homeomorph.setCongr hfr).trans
    (((hemb.isEmbedding.homeomorphImage A).trans (ρ.image _)).symm)
  let glueMap : ↥(frontier W₁) ≃ₜ ↥(frontier R) := (e₁.trans b).trans r.symm
  have hF : IsConnected (frontier W₁) := by
    have := isConnected_iff_connectedSpace.1 hRF
    exact isConnected_iff_connectedSpace.2
      (glueMap.symm.surjective.connectedSpace glueMap.symm.continuous)
  -- glue
  obtain ⟨X, Φ, i₁, i₂, hXc, hXn, hΦ, hΦ0, hΦa, hi₁, hi₂, hinj₁, hinj₂, hcover, hmeet⟩ :=
    HandleCalculus.exists_glued_flows
      (X₂ := { carrier := EuclideanSpace ℝ (Fin 4)
               orientation := Manifold.Orientation.euclidean 4 })
      hφ hφ0 hφa hψ hψ0 hψa (hBc.image ρ.continuous) hW hRc hR
      (hBn.image _ ρ.continuous.continuousOn) hRn hF glueMap
  set reach₁ := {x | ∃ t, φ t x ∈ W₁}
  set reach₂ := {x | ∃ t, ψ t x ∈ R}
  have hBr : B ⊆ reach₁ := fun x hx => ⟨-1, hBW hx⟩
  have hWr : W₁ ⊆ reach₁ := fun x hx => ⟨0, by rwa [hφ0]⟩
  have hRr : R ⊆ reach₂ := fun x hx => ⟨0, by rwa [hψ0]⟩
  have hflow₁ : ∀ {x} t, x ∈ reach₁ → φ t x ∈ reach₁ := fun {x} t ⟨u, hu⟩ =>
    ⟨u - t, by rwa [← hφa, sub_add_cancel]⟩
  have hflow₂ : ∀ {x} t, x ∈ reach₂ → ψ t x ∈ reach₂ := fun {x} t ⟨u, hu⟩ =>
    ⟨u - t, by rwa [← hψa, sub_add_cancel]⟩
  have hback : ∀ s z, Φ (-s) (Φ s z) = z := fun s z => by rw [← hΦa, neg_add_cancel, hΦ0]
  have hi₁c : ∀ x ∈ reach₁, ContinuousAt i₁ x := fun x hx =>
    (hi₁ x hx).1.contMDiffAt.continuousAt
  -- the two pieces meet only in frontiers
  have hdisj : ∀ w ∈ interior W₁, ∀ x ∈ R, i₁ w ≠ i₂ x := fun w hw x hx e => by
    obtain ⟨w', hw', e'⟩ := hmeet.subset
      ⟨mem_image_of_mem i₁ (interior_subset hw), e ▸ mem_image_of_mem i₂ hx⟩
    exact hw'.2 (hinj₁ (hWr (hW.isClosed.frontier_subset hw')) (hWr (interior_subset hw)) e' ▸ hw)
  -- the body in the glued manifold
  set O := i₁ '' interior B
  have hO : IsOpen O :=
    isOpen_image_of_isLocalDiffeomorphAt isOpen_interior fun x hx =>
      (hi₁ x (hBr (interior_subset hx))).1
  set C := Oᶜ
  have hB₁ : IsCompact (i₁ '' B) :=
    hBc.image_of_continuousOn fun x hx => (hi₁c x (hBr hx)).continuousWithinAt
  have hclO : closure O = i₁ '' B := by
    refine Subset.antisymm (closure_minimal (image_mono interior_subset) hB₁.isClosed) ?_
    rintro _ ⟨x, hx, rfl⟩
    have ht : Tendsto (fun t => φ t x) (𝓝[<] (0 : ℝ)) (𝓝 x) :=
      ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
        (hφ0 x)).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto ((hi₁c x (hBr hx)).tendsto.comp ht)
      (eventually_of_mem self_mem_nhdsWithin fun t ht =>
        mem_image_of_mem i₁ (hB.mem_interior t ht x hx))
  have hCint : interior C = (i₁ '' B)ᶜ := by rw [interior_compl, hclO]
  have hCfr : frontier C = i₁ '' B ∩ C := by
    rw [hO.isClosed_compl.frontier_eq, hCint, Set.sdiff_eq, compl_compl, inter_comm]
  -- deep in the past the body is inside the rounded one, and the other way round
  have hdeepB : ∀ s ≤ (-2 : ℝ), MapsTo (φ s) W₁ (interior B) := fun s hs w hw => by
    rw [show s = s + 1 + -1 by ring, hφa]
    exact hB.mem_interior _ (by linarith) _ (hWB hw)
  have hdeepW : ∀ s ≤ (-2 : ℝ), MapsTo (φ s) B (interior W₁) := fun s hs w hw => by
    rw [show s = s + 1 + -1 by ring, hφa]
    exact hW.flow_mem_interior hφ hφ0 hφa (hBW hw) (by linarith)
  have hCR : ∀ x ∈ C, Φ 2 x ∈ i₂ '' R := fun x hx => by
    refine (hcover.symm.subset (mem_univ (Φ 2 x))).resolve_left ?_
    rintro ⟨w, hw, e⟩
    refine hx ⟨φ (-2) w, hdeepB _ le_rfl hw, ?_⟩
    rw [(hi₁ w (hWr hw)).2.2, e, hback]
  have hRC : ∀ s ≥ (2 : ℝ), ∀ x ∈ R, Φ s (i₂ x) ∈ C := fun s hs x hx => by
    rintro ⟨w, hw, e⟩
    refine hdisj _ (hdeepW (-s) (by linarith) (interior_subset hw)) x hx ?_
    rw [(hi₁ w (hBr (interior_subset hw))).2.2, e, hback]
  have hCforward : ∀ s, 0 < s → MapsTo (Φ s) C (interior C) := fun s hs x hx => by
    rw [hCint]
    rintro ⟨w, hw, e⟩
    refine hx ⟨φ (-s) w, hB.mem_interior _ (by linarith) _ hw, ?_⟩
    rw [(hi₁ w (hBr hw)).2.2, e, hback]
  -- the copy of the closing hollow ball
  set Y := hollowBall S' ε'
  set τ := |T'| + 2 with hτdef
  let copy : EuclideanSpace ℝ (Fin 4) → X.carrier := fun p => i₂ (ψ (-τ) p)
  have hYr : ∀ p ∈ Y, p ∈ reach₂ := fun p hp => ⟨T', hT' hp⟩
  have hψd : ∀ t, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (ψ t) := fun t =>
    ({ toFun := ψ t
       invFun := ψ (-t)
       left_inv := fun x => by rw [← hψa, neg_add_cancel, hψ0]
       right_inv := fun x => by rw [← hψa, add_neg_cancel, hψ0]
       contMDiff_toFun := hψ.comp (contMDiff_const.prodMk contMDiff_id)
       contMDiff_invFun := hψ.comp (contMDiff_const.prodMk contMDiff_id) } :
      EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)).isLocalDiffeomorph
  have hcopy : ∀ p ∈ reach₂, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ copy p := fun p hp =>
    (hψd (-τ) p).comp (𝓡 4) _ (hi₂ _ (hflow₂ _ hp)).1
  have hcopyinj : InjOn copy reach₂ := fun p hp q hq e => by
    have := congrArg (ψ τ) (hinj₂ (hflow₂ _ hp) (hflow₂ _ hq) e)
    rwa [← hψa, ← hψa, add_neg_cancel, hψ0, hψ0] at this
  have hΦcopy : ∀ p ∈ reach₂, ∀ s, Φ s (copy p) = i₂ (ψ (-s - τ) p) := fun p hp s => by
    have e := (hi₂ _ (hflow₂ (-τ) hp)).2 (-s)
    rw [neg_neg, ← hψa] at e
    exact e.symm
  have hYc : IsCompact Y := isCompact_hollowBall S' ε'
  have hcopyc : IsCompact (copy '' Y) := hYc.image_of_continuousOn fun p hp =>
    (hcopy p (hYr p hp)).contMDiffAt.continuousAt.continuousWithinAt
  have hcopyint : interior (copy '' Y) = copy '' interior Y := by
    refine Subset.antisymm (fun z hz => ?_) (interior_maximal (image_mono interior_subset)
      (isOpen_image_of_isLocalDiffeomorphAt isOpen_interior fun p hp =>
        hcopy p (hYr p (interior_subset hp))))
    obtain ⟨p, hp, rfl⟩ := interior_subset hz
    refine ⟨p, mem_interior_iff_mem_nhds.2 ?_, rfl⟩
    have hnear : ∀ᶠ q in 𝓝 p, q ∈ reach₂ := by
      have hi : ψ (-1) (ψ T' p) ∈ interior R :=
        hR.flow_mem_interior hψ hψ0 hψa (hT' hp) (by norm_num)
      rw [← hψa] at hi
      have hc : Continuous (ψ (-1 + T')) :=
        hψ.continuous.comp (continuous_const.prodMk continuous_id)
      filter_upwards [(isOpen_interior.preimage hc).mem_nhds hi] with q hq
      exact ⟨_, interior_subset hq⟩
    filter_upwards [hnear, (hcopy p (hYr p hp)).contMDiffAt.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hz)] with q hq hq'
    obtain ⟨q', hq'', e⟩ := interior_subset hq'
    exact hcopyinj (hYr q' hq'') hq e ▸ hq''
  have hYforward : ∀ s, 0 < s → MapsTo (Φ s) (copy '' Y) (interior (copy '' Y)) := by
    rintro s hs _ ⟨p, hp, rfl⟩
    rw [hcopyint]
    refine ⟨ψ (-s) p, hY (-s) (by linarith) hp, ?_⟩
    rw [hΦcopy p (hYr p hp)]
    show i₂ (ψ (-τ) (ψ (-s) p)) = _
    rw [← hψa]
    congr 2
    ring
  have hYC : copy '' Y ⊆ C := by
    rintro _ ⟨p, hp, rfl⟩
    show i₂ (ψ (-τ) p) ∈ C
    rw [show -τ = -(τ + T') + T' by ring, hψa, (hi₂ _ (hRr (hT' hp))).2, neg_neg]
    exact hRC _ (by rw [hτdef]; linarith [neg_abs_le T']) _ (hT' hp)
  have hCY : MapsTo (Φ (τ + 2)) C (copy '' Y) := fun x hx => by
    obtain ⟨y, hy, e⟩ := hCR x hx
    refine ⟨y, hRY hy, ?_⟩
    show i₂ (ψ (-τ) y) = _
    rw [(hi₂ y (hRr hy)).2, neg_neg, e, ← hΦa]
  -- the homeomorphism of the glued manifold that carries the copy onto the complement
  have hΦ' : Continuous fun q : ℝ × X.carrier => Φ (-q.1) q.2 :=
    hΦ.continuous.comp (f := fun q : ℝ × X.carrier => (-q.1, q.2))
      (continuous_fst.neg.prodMk continuous_snd)
  have hτ : 0 ≤ τ + 2 := by rw [hτdef]; positivity
  obtain ⟨G, hG⟩ := HandleCalculus.IsStrictDomain.exists_homeomorph
    (φ := fun t => Φ (-t)) hΦ' (fun x => by simp [hΦ0])
    (fun s t x => by rw [neg_add, hΦa])
    (D := copy '' Y) (E := C)
    ⟨hcopyc.isClosed, fun t ht => hYforward (-t) (neg_pos.2 ht)⟩ hcopyc
    ⟨hO.isClosed_compl, fun t ht => hCforward (-t) (neg_pos.2 ht)⟩ (T := τ + 2) hτ
    (fun x hx => by
      show Φ (- -(τ + 2)) x ∈ C
      rw [neg_neg]
      exact interior_subset (hCforward _ (by rw [hτdef]; positivity) (hYC hx)))
    (fun x hx => by
      show Φ (- -(τ + 2)) x ∈ copy '' Y
      rw [neg_neg]
      exact hCY hx)
  -- the presentation
  let emb : Trace.hollow (fun j => attachingMap T (f j)) S ε → X.carrier :=
    fun x => i₁ (Θ.traceMap x)
  let cap : Y → X.carrier := fun p => G (copy p)
  have hmem : ∀ x : Trace.hollow (fun j => attachingMap T (f j)) S ε, Θ.traceMap x ∈ B :=
    fun x => hrange.subset (mem_range_self x)
  have hrange_emb : range emb = i₁ '' B := by
    rw [hBdef, ← hrange, ← range_comp]
    rfl
  have hrange_cap : range cap = C := by
    rw [← hG, ← image_comp, image_eq_range]
    rfl
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc
  have : CompactSpace (Trace.hollow (fun j => attachingMap T (f j)) S ε) :=
    isCompact_iff_compactSpace.1 (Trace.isCompact_hollow _ _ _ h.attachingMap_mem)
  have hball : ∀ p ∈ hollowBall S ε, Θ.ball p ∈ reach₁ := fun p hp =>
    hBr (Or.inl (mem_image_of_mem Θ.ball hp))
  have hhandle : ∀ j, ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      Θ.handle j q ∈ reach₁ := fun j q hq => hBr (Or.inr (mem_iUnion.2 ⟨j, q, hq, rfl⟩))
  have hcapsphere : cap '' {p : Y | (p : EuclideanSpace ℝ (Fin 4)) ∈ hollowSphere S' ε'} =
      frontier C := by
    rw [← hG, ← G.image_frontier, hcopyc.isClosed.frontier_eq, hcopyint,
      ← (hcopyinj.mono hYr).image_sdiff_subset interior_subset, ← hYc.isClosed.frontier_eq, hfY,
      ← image_comp]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1⟩, hp, rfl⟩
  refine ⟨X, hXc, hXn, IsDottedPresentation.of_closed ⟨T, c, ε, m, f, S', ε', hS, hS', hf, hd, hlk,
    emb, cap, i₁ ∘ Θ.ball, fun j => i₁ ∘ Θ.handle j, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp => ?_,
    fun p hp => ?_, ?_, fun j q hq => ?_, fun j q hq => ?_, ?_⟩⟩
  · refine Continuous.isClosedEmbedding (continuous_iff_continuousAt.2 fun x =>
      (hi₁c _ (hBr (hmem x))).comp
        (f := fun x : Trace.hollow (fun j => attachingMap T (f j)) S ε => Θ.traceMap x)
        hemb.continuous.continuousAt) fun x y e => ?_
    exact hemb.injective (hinj₁ (hBr (hmem x)) (hBr (hmem y)) e)
  · refine Continuous.isClosedEmbedding (G.continuous.comp (continuous_iff_continuousAt.2
      fun p => (hcopy _ (hYr _ p.2)).contMDiffAt.continuousAt.comp
        continuous_subtype_val.continuousAt)) fun p q e => ?_
    exact Subtype.ext (hcopyinj (hYr _ p.2) (hYr _ q.2) (G.injective e))
  · rw [hrange_emb, hrange_cap, eq_univ_iff_forall]
    exact fun z => (em (z ∈ O)).imp (fun hz => image_mono interior_subset hz) id
  · rw [hrange_cap, hrange_emb]
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyC⟩
      obtain ⟨x, rfl⟩ := hrange.symm.subset hy
      refine ⟨x, ?_, rfl⟩
      by_contra hx
      refine hyC (mem_image_of_mem i₁ ((Thickening.mem_interior_body_iff h hr hy).2 ?_))
      rintro ⟨x', hx', e⟩
      exact hx (show (x : Trace fun j => attachingMap T (f j)) ∈ _ from
        Θ.injective_traceMap e ▸ hx')
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem i₁ (hmem x), ?_⟩
      rintro ⟨y, hy, e⟩
      obtain rfl := hinj₁ (hBr (interior_subset hy)) (hBr (hmem x)) e
      exact (Thickening.mem_interior_body_iff h hr (hmem x)).1 hy (mem_image_of_mem _ hx)
  · rw [hrange_cap, hrange_emb, hcapsphere, hCfr]
  · intro p x hx
    show i₁ (Θ.ball p) = i₁ (Θ.traceMap x)
    rw [hx]
    rfl
  · exact (hi₁ _ (hball p hp)).1.contMDiffAt.comp p
      (Θ.isLocalDiffeomorphAt_ball p (mem_ball_of_norm_le_one hp.1)).contMDiffAt
  · exact (hi₁ _ (hball p hp)).2.1.comp (Θ.preservesAt_ball p (mem_ball_of_norm_le_one hp.1))
      ((hi₁ _ (hball p hp)).1.contMDiffAt.mdifferentiableAt (by simp))
      ((Θ.isLocalDiffeomorphAt_ball p
        (mem_ball_of_norm_le_one hp.1)).contMDiffAt.mdifferentiableAt (by simp))
  · intro j q x hx
    show i₁ (Θ.handle j _) = i₁ (Θ.traceMap x)
    rw [hx]
    rfl
  · exact ((Θ.isLocalDiffeomorphAt_handle j q (mem_handleBox_of_mem_bidisc hq)).comp (𝓡 4) _
      (hi₁ _ (hhandle j q hq)).1).contMDiffAt
  · exact (((Θ.isLocalDiffeomorphAt_handle j q (mem_handleBox_of_mem_bidisc hq)).comp (𝓡 4) _
      (hi₁ _ (hhandle j q hq)).1).mfderivToContinuousLinearEquiv (by simp)).bijective
  · rw [hrange_cap]
    exact ⟨copy, Φ, fun p hp => (hcopy p (hYr p hp)).contMDiffAt,
      fun p hp => ((hcopy p (hYr p hp)).mfderivToContinuousLinearEquiv (by simp)).bijective,
      hcopyinj.mono hYr, hΦ, hΦ0, hΦa, hCforward, hYforward, hYC, τ + 2, hCY⟩

end HandleCalculus.Handlebody

namespace HandleCalculus.KirbyDiagram

/-- **A closed Kirby diagram presents a closed connected oriented 4-manifold.** -/
theorem exists_capping {D : KirbyDiagram} (hD : D.IsClosed) :
    ∃ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier ∧
      ConnectedSpace X.carrier ∧ D.Presents X.carrier X.orientation := by
  obtain ⟨W, ⟨D', hiso, -, T, c, ε, m, f, hS, hf, hd, hlk, φ, g, η, hemb, -, -, -, -, -, -,
    hcase⟩, k, ⟨b⟩⟩ := hD
  have hbd : (𝓡∂ 4).boundary W.carrier = φ '' {x | (x : Kirby.Trace fun j =>
      Kirby.attachingMap T (f j)) ∈ Kirby.Trace.hollowBoundary
        (fun j => Kirby.attachingMap T (f j)) (c '' D'.dotted) ε} := by
    rcases hcase with ⟨-, hbd, -⟩ | ⟨hempty, -⟩
    · exact hbd
    · obtain ⟨-, -, -, R, -, -, -, -, -, -, -, -, -, -, -, hRF, ⟨r⟩⟩ := exists_closingPiece k
      obtain ⟨z, hz⟩ := hRF.nonempty
      exact absurd (hempty.subset (b.symm (r ⟨z, hz⟩)).2) (notMem_empty _)
  obtain ⟨X, hXc, hXn, hX⟩ := Handlebody.exists_isDottedPresentation_closed T c ε f hS hf hd hlk
    (k := k) ((hemb.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr hbd.symm).trans b))
  exact ⟨X, hXc, hXn, D', hiso, hX⟩

end HandleCalculus.KirbyDiagram

end
