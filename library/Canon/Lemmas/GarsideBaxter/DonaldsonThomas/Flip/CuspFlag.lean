import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.FockGoncharov.Equivariance
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The flags at the cusps of a simply connected cover

On a simply connected space over a punctured surface the transport between two points is one
element.  So an end over a puncture has one flag in the fibre at each point: the flag of the
framing near the puncture, carried to the point.  It is the flag at every corner of every
triangulation whose lifted face runs into the end at this corner, whatever the triangulation.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.liftTransport`: the transport between two points of the cover.
* `GarsideBaxter.DonaldsonThomas.IsCuspEnd`: an end of the cover over the punctures.
* `GarsideBaxter.DonaldsonThomas.IsCuspFlag`: the flag of an end in the fibre at a point.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_isCuspFlag`: every end has a flag.
* `GarsideBaxter.DonaldsonThomas.isCornerFlag_iff_isCuspFlag`: it is the flag at the corners.
-/

open Surface FockGoncharov Filter Topology
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] {p : X → ↥((P : Set M)ᶜ)}
  {L : FramedLocalSystem K m P} {hp : Continuous p}

/-- The transport between the fibres over two points of a simply connected cover, along the image
of any path that joins them. -/
def liftTransport (L : FramedLocalSystem K m P) (hp : Continuous p) (z e : X) : PGL(m, K) :=
  transport L.localSystem ((PathConnectedSpace.somePath z e).map hp)

/-- Every path in the cover gives the same transport. -/
theorem transport_map_eq {z e : X} (γ : Path z e) :
    transport L.localSystem (γ.map hp) = liftTransport L hp z e := by
  rw [liftTransport, transport_eq_classTransport, transport_eq_classTransport]
  exact congrArg _ (Path.Homotopic.Quotient.eq.2
    ((SimplyConnectedSpace.paths_homotopic γ _).map ⟨p, hp⟩))

/-- Transports compose. -/
theorem liftTransport_trans (z e e' : X) :
    liftTransport L hp z e' = liftTransport L hp e e' * liftTransport L hp z e := by
  rw [← transport_map_eq ((PathConnectedSpace.somePath z e).trans
    (PathConnectedSpace.somePath e e')), Path.map_trans, transport_eq_classTransport,
    Path.Homotopic.Quotient.mk_trans, classTransport_trans]
  rfl

/-- Maps of the cover over the surface keep the transport. -/
theorem liftTransport_comp {φ : X → X} (hφ : Continuous φ) (hpφ : ∀ z, p (φ z) = p z) (z e : X) :
    liftTransport L hp (φ z) (φ e) = liftTransport L hp z e := by
  rw [← transport_map_eq ((PathConnectedSpace.somePath z e).map hφ)]
  exact transport_eq_of_forall _ _ _ (hpφ _) (hpφ _) fun t => hpφ _

/-- `l` is an end of the cover over the punctures: a proper filter that leaves the compact sets
of the surface and has connected bases. -/
structure IsCuspEnd (p : X → ↥((P : Set M)ᶜ)) (l : Filter X) : Prop where
  /-- The filter is proper. -/
  neBot : l.NeBot
  /-- It leaves the compact sets of the surface. -/
  tendsto : Tendsto p l (cocompact ↥((P : Set M)ᶜ))
  /-- It has connected bases. -/
  exists_isPreconnected : ∀ A ∈ l, ∃ B ∈ l, B ⊆ A ∧ IsPreconnected B

/-- The flag `G` in the fibre at the point `e` of the cover is **the flag of the end** `l`: the end
tends to a puncture and `G` is the flag of the framing at its points near it, carried to `e`. -/
def IsCuspFlag (L : FramedLocalSystem K m P) (hp : Continuous p) (l : Filter X) (e : X)
    (G : Flag K m) : Prop :=
  ∃ q : P, Tendsto (fun z => (p z : M)) l (𝓝 (q : M)) ∧
    ∀ᶠ z in l, G = liftTransport L hp z e • L.flag q (p z)

variable {l : Filter X} {e : X} {G G' : Flag K m}

/-- An end has one flag at a point. -/
theorem IsCuspFlag.unique [T2Space M] [l.NeBot] (h : IsCuspFlag L hp l e G)
    (h' : IsCuspFlag L hp l e G') : G = G' := by
  obtain ⟨q, hq, hG⟩ := h
  obtain ⟨q', hq', hG'⟩ := h'
  obtain rfl : q = q' := Subtype.ext (tendsto_nhds_unique hq hq')
  obtain ⟨z, hz, hz'⟩ := (hG.and hG').exists
  exact hz.trans hz'.symm

/-- The flags at different points differ by the transport. -/
theorem IsCuspFlag.move (h : IsCuspFlag L hp l e G) (e' : X) :
    IsCuspFlag L hp l e' (liftTransport L hp e e' • G) := by
  obtain ⟨q, hq, hG⟩ := h
  exact ⟨q, hq, hG.mono fun z hz => by rw [hz, smul_smul, ← liftTransport_trans]⟩

/-- A map of the cover over the surface carries flags to flags. -/
theorem IsCuspFlag.comp {φ : X → X} (hφ : Continuous φ) (hpφ : ∀ z, p (φ z) = p z)
    (h : IsCuspFlag L hp l e G) : IsCuspFlag L hp (map φ l) (φ e) G := by
  obtain ⟨q, hq, hG⟩ := h
  refine ⟨q, tendsto_map'_iff.2 (hq.congr fun z => by simp [Function.comp_apply, hpφ]),
    eventually_map.2 (hG.mono fun z hz => ?_)⟩
  rwa [liftTransport_comp hφ hpφ, hpφ]

variable [CompactSpace M] [T2Space M]

omit [SimplyConnectedSpace X] in
/-- An end tends to a puncture. -/
theorem IsCuspEnd.exists_tendsto (hp : Continuous p) (hl : IsCuspEnd p l) :
    ∃ q : P, Tendsto (fun z => (p z : M)) l (𝓝 (q : M)) := by
  have := hl.neBot
  have hP : IsClosed (P : Set M) := P.finite_toSet.isClosed
  -- the end avoids compact sets off the punctures
  have havoid : ∀ C : Set M, IsClosed C → Disjoint C (P : Set M) → ∀ᶠ z in l, (p z : M) ∉ C :=
    fun C hC hCP => hl.tendsto (mem_cocompact.2 ⟨Subtype.val ⁻¹' C,
      Topology.IsEmbedding.subtypeVal.isCompact_iff.2 (by
        rw [Set.image_preimage_eq_inter_range, Subtype.range_coe,
          Set.inter_eq_left.2 (show C ⊆ (P : Set M)ᶜ from fun x hx => Set.disjoint_left.1 hCP hx)]
        exact hC.isCompact), subset_rfl⟩)
  obtain ⟨q, hq⟩ := exists_clusterPt_of_compactSpace (map (fun z => (p z : M)) l)
  have hqP : q ∈ (P : Set M) := by
    by_contra h
    obtain ⟨C, hC, hCc, hCs⟩ := exists_mem_nhds_isClosed_subset (hP.isOpen_compl.mem_nhds h)
    have h1 := havoid C hCc (Set.disjoint_left.2 fun x hx => hCs hx)
    obtain ⟨x, hx, hx'⟩ := (clusterPt_iff_nonempty.1 hq) hC
      (show ((fun z => (p z : M)) '' {z | (p z : M) ∉ C}) ∈ map (fun z => (p z : M)) l from
        image_mem_map h1)
    obtain ⟨z, hz, rfl⟩ := hx'
    exact hz hx
  refine ⟨⟨q, hqP⟩, tendsto_def.2 fun U hU => ?_⟩
  have hfin : ((P : Set M) \ {q})ᶜ ∈ 𝓝 q :=
    (P.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨C, hC, hCc, hCs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hU hfin)
  have hqC : q ∈ interior C := mem_interior_iff_mem_nhds.2 hC
  have hd : Disjoint (frontier C) (P : Set M) := Set.disjoint_left.2 fun x hx hxP => by
    rw [hCc.frontier_eq] at hx
    rcases eq_or_ne x q with rfl | hxq
    · exact hx.2 hqC
    · exact (hCs hx.1).2 ⟨hxP, hxq⟩
  obtain ⟨B, hB, hBA, hBc⟩ := hl.exists_isPreconnected _ (havoid _ isClosed_frontier hd)
  have hcover : (fun z => (p z : M)) '' B ⊆ interior C ∪ Cᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at h
    exact hBA hz ⟨subset_closure h.2, h.1⟩
  obtain ⟨x, hx, hx'⟩ := (clusterPt_iff_nonempty.1 hq) (interior_mem_nhds.2 hC)
    (image_mem_map (m := fun z => (p z : M)) hB)
  have hin := (hBc.image _
    (continuous_subtype_val.comp hp).continuousOn).subset_left_of_subset_union isOpen_interior
      hCc.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hcover
    ⟨x, hx', hx⟩
  exact mem_of_superset hB fun z hz => (hCs (interior_subset (hin ⟨z, hz, rfl⟩))).1

/-- Every end has a flag at every point: the framing is flat near the puncture. -/
theorem exists_isCuspFlag [LocallyPathConnectedSpace X] (L : FramedLocalSystem K m P)
    (hp : Continuous p) (hl : IsCuspEnd p l) (e : X) : ∃ G, IsCuspFlag L hp l e G := by
  have := hl.neBot
  obtain ⟨q, hq⟩ := hl.exists_tendsto hp
  obtain ⟨U, hU, hflat⟩ := L.flag_flat q
  have hA : IsOpen ((fun z => (p z : M)) ⁻¹' interior U) :=
    isOpen_interior.preimage (continuous_subtype_val.comp hp)
  obtain ⟨B, hB, hBA, hBc⟩ := hl.exists_isPreconnected _ (hq (interior_mem_nhds.2 hU))
  obtain ⟨z₀, hz₀⟩ := (hl.neBot).nonempty_of_mem hB
  refine ⟨liftTransport L hp z₀ e • L.flag q (p z₀), q, hq, mem_of_superset hB fun z hz => ?_⟩
  have hpc : IsPathConnected (connectedComponentIn ((fun z => (p z : M)) ⁻¹' interior U) z₀) :=
    (hA.connectedComponentIn).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 (hBA hz₀))
  have hsub := hBc.subset_connectedComponentIn hz₀ hBA
  obtain ⟨γ, hγ⟩ := hpc.joinedIn z₀ (hsub hz₀) z (hsub hz)
  have hγU : ∀ t, γ t ∈ (fun z => (p z : M)) ⁻¹' interior U := fun t =>
    connectedComponentIn_subset _ _ (hγ t)
  have h := hflat _ _ (γ.map hp) fun t => interior_subset (hγU t)
  rw [transport_map_eq γ] at h
  rw [Set.mem_ofPred_eq, h, smul_smul, ← liftTransport_trans]

variable {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

omit [CompactSpace M] [T2Space M] in
/-- Inside a lifted face the transport is that of the face. -/
theorem classTransport_faceClass_eq_liftTransport {f : F} {lift : idealTriangle → X}
    (hlift : Continuous lift) (hpl : ∀ z, p (lift z) = T.faceMap f z) (z y : idealTriangle) :
    classTransport L.localSystem (T.faceClass f z y) = liftTransport L hp (lift z) (lift y) := by
  rw [← transport_map_eq ((trianglePath z y).map hlift)]
  exact transport_eq_of_forall _ _ _ (hpl _).symm (hpl _).symm fun t => (hpl _).symm

/-- **The flag at a corner is the flag of the end** into which a lift of the face runs there. -/
theorem isCornerFlag_iff_isCuspFlag [LocallyPathConnectedSpace X] (hl : IsCuspEnd p l) {f : F}
    {i : Fin 3} {lift : idealTriangle → X} (hlift : Continuous lift)
    (hpl : ∀ z, p (lift z) = T.faceMap f z)
    (htend : Tendsto lift (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) i) (𝓝 1)) l)
    (y : idealTriangle) : IsCornerFlag T L f i y G ↔ IsCuspFlag L hp l (lift y) G := by
  have ht : Tendsto lift (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) l := by
    refine htend.mono_left (Tendsto.le_comap ?_)
    simpa [Function.comp_def] using
      ((continuous_apply i).tendsto (Pi.single i (1 : ℝ) : Fin 3 → ℝ)).comp tendsto_comap
  have key : ∀ {G : Flag K m}, IsCuspFlag L hp l (lift y) G → IsCornerFlag T L f i y G := by
    rintro G ⟨q, hq, hG⟩
    refine isCornerFlag_iff.2 ⟨q, (hq.comp ht).congr fun z => congrArg Subtype.val (hpl z),
      (ht.eventually hG).mono fun z hz => ?_⟩
    rw [hz, classTransport_faceClass_eq_liftTransport hlift hpl, hpl]
  refine ⟨fun h => ?_, key⟩
  obtain ⟨G', hG'⟩ := exists_isCuspFlag L hp hl (lift y)
  exact (key hG').unique h ▸ hG'

end GarsideBaxter.DonaldsonThomas
