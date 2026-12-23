/-
Exchanging a 1-handle of a relative 2-handlebody for another one.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.BallComplement
import Canon.Lemmas.FurtherNotions.KirbySteps.FrontIsotopy
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FaceTransport

/-!
# Exchanging a 1-handle

A 1-handle of a relative 2-handlebody is exchanged for another one by a 2-deformation: a cancelling
pair is added, the framed link is moved by isotopies and slides, and another cancelling pair is
deleted.

## Main definition

* `FurtherNotions.RelativeHandlebody.Handlebody.IsExchange`

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsExchange.exists_transport`: exchanges are carried
  along by diffeomorphisms of front boundaries.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsExchange.exists_isExchange`: if a 1-handle may be
  exchanged in one position, it may be exchanged for every other 1-handle in every position.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t : ℕ} {V V' V₁ V₂ : OneHandlebody s t}
  {g : V.region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ V'.region.Front}

namespace Handlebody

/-- A 1-handle of `W` is exchanged for another one: a cancelling pair is added, giving a
handlebody with the 1-handles of `V₁`, the link is moved by isotopies and slides, and another
cancelling pair is deleted. -/
def IsExchange (V₁ : OneHandlebody s t) (W W' : Handlebody s t) : Prop :=
  ∃ (L : FramedLink (𝓡 3) W.region.Front) (L₁ L₂ : FramedLink (𝓡 3) V₁.region.Front),
    IsLinkEquivalent W.link L ∧ (W.withLink L).IsCancellingPair ⟨V₁, L₁⟩ ∧
      IsLinkEquivalent L₁ L₂ ∧ W'.IsCancellingPair ⟨V₁, L₂⟩

/-- Exchanging a 1-handle is a 2-deformation. -/
theorem IsExchange.twoEquivalent {W W' : Handlebody s t} (h : IsExchange V₁ W W') :
    W.TwoEquivalent W' := by
  obtain ⟨L, L₁, L₂, h1, h2, h3, h4⟩ := h
  have h1 : W.TwoEquivalent (W.withLink L) := h1.twoEquivalent (W := W)
  have h2 : (W.withLink L).TwoEquivalent ⟨V₁, L₁⟩ := .rel _ _ (Or.inr (Or.inl h2))
  have h3 : Handlebody.TwoEquivalent ⟨V₁, L₁⟩ ⟨V₁, L₂⟩ := h3.twoEquivalent (W := ⟨V₁, L₁⟩)
  have h4 : W'.TwoEquivalent ⟨V₁, L₂⟩ := .rel _ _ (Or.inr (Or.inl h4))
  exact ((h1.trans _ _ _ h2).trans _ _ _ h3).trans _ _ _ h4.symm

/-- The framed link may be moved by an isotopy before. -/
theorem IsExchange.of_isotopicB {W W' : Handlebody s t} {L : FramedLink (𝓡 3) W.region.Front}
    (hL : W.link.IsotopicB L) (h : IsExchange V₁ (W.withLink L) W') : IsExchange V₁ W W' := by
  obtain ⟨L', L₁, L₂, h1, h2, h3, h4⟩ := h
  exact ⟨L', L₁, L₂, .trans _ _ _ (.rel _ _ (Or.inl hL)) h1, h2, h3, h4⟩

/-- An exchange of a 1-handle is carried along. -/
theorem IsExchange.exists_transport {W W₁ W' : Handlebody s t} (h : IsExchange V₁ W W₁)
    (hW : IsTransport g W W') (h₁ : OneHandlebody.IsTransport g V₁ V₂) {V₃ : OneHandlebody s t}
    (h' : OneHandlebody.IsTransport g W₁.toOneHandlebody V₃) (hs : W'.handles ⊆ V₂.handles)
    (hs' : V₃.handles ⊆ V₂.handles) :
    ∃ W₂ : Handlebody s t, W₂.toOneHandlebody = V₃ ∧ IsTransport g W₁ W₂ ∧ IsExchange V₂ W' W₂ := by
  obtain ⟨L, L₁, L₂, e1, e2, e3, e4⟩ := h
  have key : ∀ {V₄ V₅ : OneHandlebody s t} (h : OneHandlebody.IsTransport g V₄ V₅)
      (L : FramedLink (𝓡 3) V₄.region.Front), IsTransport g ⟨V₄, L⟩ ⟨V₅, h.isMatching.mapLink L⟩ :=
    fun h L => ⟨h, fun _ _ hpq => (h.isMatching.mem_trace_image_iff hpq).symm⟩
  refine ⟨⟨V₃, h'.isMatching.mapLink W₁.link⟩, rfl, key h' W₁.link, hW.isMatching.mapLink L,
    h₁.isMatching.mapLink L₁, h₁.isMatching.mapLink L₂, ?_, ?_, h₁.isMatching.isLinkEquivalent e3,
    ?_⟩
  · rw [hW.link_eq]
    exact hW.isMatching.isLinkEquivalent e1
  · exact e2.transport (hW.withLink L) (key h₁ L₁) hs
  · exact e4.transport (key h' W₁.link) (key h₁ L₂) hs'

end Handlebody

/-! ### Moving a 1-handle off the others -/

namespace OneHandlebody

/-- The feet of a 1-handle are disjoint balls off the feet of the others. -/
theorem isBallFamily_of_mem {χ : AttachingMap} (hχ : χ ∈ V.handles) {B : Set Space}
    (hB : B ⊆ balls (V.handles \ {χ})) : IsBallFamily 2 (freePart s t V.height \ B) χ where
  contDiff b := V.isBallFamily_handles.contDiff (⟨χ, hχ⟩, b)
  bijective_fderiv b := V.isBallFamily_handles.bijective_fderiv (⟨χ, hχ⟩, b)
  eq_of_eq {b c} x hx y hy e := by
    obtain ⟨h1, h2⟩ := V.isBallFamily_handles.eq_of_eq (i := (⟨χ, hχ⟩, b)) (j := (⟨χ, hχ⟩, c))
      x hx y hy e
    exact ⟨(Prod.mk.inj h1).2, h2⟩
  mem b x hx := by
    refine ⟨V.isBallFamily_handles.mem (⟨χ, hχ⟩, b) x hx, fun h => ?_⟩
    obtain ⟨ψ, hψ, c, y, hy, e⟩ := hB h
    obtain ⟨h1, -⟩ := V.isBallFamily_handles.eq_of_eq (i := (⟨ψ, hψ.1⟩, c)) (j := (⟨χ, hχ⟩, b))
      y hy x hx e
    exact hψ.2 (congrArg Subtype.val (Prod.mk.inj h1).1)

/-- The balls of the 1-handles do not separate the free part of the slab. -/
theorem isPreconnected_sdiff_balls (V : OneHandlebody s t) :
    IsOpen (freePart s t V.height \ balls V.handles) ∧
      IsPreconnected (freePart s t V.height \ balls V.handles) := by
  have hfin : Finite V.handles := (V.isFeet.finite.subset fun _ => V.mem_feet).to_subtype
  have e : balls V.handles = ⋃ i : V.handles × Bool, i.1.1 i.2 '' closedBall 0 2 := by
    ext p
    simp [balls]
  rw [e]
  refine ⟨(isOpen_freePart s t V.height).sdiff (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 2).image (V.isBallFamily_handles.contDiff i).continuous).isClosed),
    V.isBallFamily_handles.isPreconnected_sdiff two_pos ?_ (isOpen_freePart s t V.height)
      (isPreconnected_freePart s t V.one_le_height)⟩
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- A 1-handle may be moved to another place off the other 1-handles. -/
theorem exists_isSupportedFamily {χ χ' : AttachingMap} (hh₁ : V₁.height = V.height)
    (hh₂ : V₂.height = V.height) (hχ : χ ∈ V₁.handles) (hχ' : χ' ∈ V₂.handles)
    (h₁ : balls V.handles ⊆ balls (V₁.handles \ {χ}))
    (h₂ : balls V.handles ⊆ balls (V₂.handles \ {χ'})) :
    ∃ Θ, Manifold.IsSupportedFamily (freePart s t V.height \ balls V.handles) Θ ∧
      ∀ b, ∀ v ∈ closedBall (0 : Space) 2, Θ 1 (χ b v) = χ' b v := by
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  obtain ⟨ho, hc⟩ := V.isPreconnected_sdiff_balls
  refine IsBallFamily.exists_isSupportedFamily two_pos (by simp) ho hc
    (hh₁ ▸ isBallFamily_of_mem hχ h₁) (hh₂ ▸ isBallFamily_of_mem hχ' h₂) fun b => ?_
  cases b
  · exact mul_pos (V₁.isFeet.det_false_pos _ (V₁.mem_feet hχ) 0 h0)
      (V₂.isFeet.det_false_pos _ (V₂.mem_feet hχ') 0 h0)
  · exact mul_pos_of_neg_of_neg (V₁.isFeet.det_true_neg _ (V₁.mem_feet hχ) 0 h0)
      (V₂.isFeet.det_true_neg _ (V₂.mem_feet hχ') 0 h0)

/-- An isotopy off the feet of the 1-handles moves framed links by isotopies. -/
theorem exists_isotopicB_of_isSupportedFamily {Θ : ℝ → Space → Space}
    (hΘ : Manifold.IsSupportedFamily (freePart s t V.height \ balls V.handles) Θ)
    (L : FramedLink (𝓡 3) V.region.Front) :
    ∃ L' : FramedLink (𝓡 3) V.region.Front, L.IsotopicB L' ∧
      V.region.trace L' = Θ 1 '' V.region.trace L := by
  have h : ∀ u, V.region.IsEmbedding V.region (Θ u) := fun u => by
    have hu := hΘ.reparam (a := fun v => u * v) (contDiff_const.mul contDiff_id) (mul_zero u)
    have hc : V.IsCarriedTo V (Θ (u * 1)) :=
      ⟨fun φ hφ => ⟨φ, hφ, fun b v hv => (hΘ.eq_of_notMem _ fun h =>
          h.2 ⟨φ, hφ, b, v, hv, rfl⟩).symm⟩,
        fun φ hφ => ⟨φ, hφ, fun b v hv => (hΘ.eq_of_notMem _ fun h =>
          h.2 ⟨φ, hφ, b, v, hv, rfl⟩).symm⟩⟩
    have := OneHandlebody.IsCarriedTo.isEmbedding (F := fun v p => Θ (u * v) p) hc
      (isFaceIsotopy_of_isSupportedFamily (hu.mono sdiff_subset))
    simpa using this
  refine ⟨(h 1).mapLink L, ?_, (h 1).trace_mapLink L⟩
  have e : (h 0).mapLink L = L := by
    refine FramedLink.ext (V.region.trace_injective ?_)
    rw [(h 0).trace_mapLink, show Θ 0 = id from funext hΘ.2.1, image_id]
  have := (Region.IsEmbedding.bandIsotopic_mapLink hΘ.1 h L).isotopic
  rwa [e] at this

end OneHandlebody

/-- **Exchanging a 1-handle in any position.**  Let an isotopy of the front face carry `W` to `W₀`,
and let the image `φ₀` of the 1-handle `φ` be exchanged for some 1-handle.  Then `φ` may be
exchanged for any other 1-handle. -/
theorem Handlebody.IsExchange.exists_isExchange {W W₀ W₁ : Handlebody s t} {F : ℝ → Space → Space}
    (hF : IsFaceIsotopy s t W.height W₀.height F)
    (hc : W.toOneHandlebody.IsCarriedTo W₀.toOneHandlebody (F 1)) (hT : W₀.trace = F 1 '' W.trace)
    {φ φ₀ χ χ₀ : AttachingMap} (hφ : φ ∈ W.handles) (hφ₀ : φ₀ ∈ W₀.handles)
    (hφφ₀ : ∀ b, EqOn (φ₀ b) (F 1 ∘ φ b) (closedBall 0 2)) (hχ : χ ∉ W.handles)
    (hχ₀ : χ₀ ∉ W₀.handles) (h1 : V₁.height = W.height) (hV₁ : V₁.handles = insert χ W.handles)
    (h2 : V₂.height = W₀.height) (hV₂ : V₂.handles = insert χ₀ W₀.handles)
    (hW₁ : W₁.toOneHandlebody = V₂.erase {φ₀}) (h : IsExchange V₂ W₀ W₁) :
    ∃ W' : Handlebody s t, W'.toOneHandlebody = V₁.erase {φ} ∧ IsExchange V₁ W W' := by
  obtain ⟨H, hH, hl, hr⟩ := hF.exists_symm
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  -- the handle `χ₀` seen in `W`
  have hχ₀' : χ₀ ∈ V₂.handles := hV₂.ge (mem_insert _ _)
  let V₃ := V₂.carry (h2.symm ▸ hH) W.one_le_height
  let χ₁ : AttachingMap := fun b v => H 1 (χ₀ b v)
  have hχ₁ : χ₁ ∈ V₃.handles := mem_image_of_mem _ hχ₀'
  have hinj : ∀ {ψ ψ' : AttachingMap}, (fun b v => H 1 (ψ b v)) = (fun b v => H 1 (ψ' b v)) →
      ψ = ψ' := fun {ψ ψ'} e => by
    funext b v
    exact (hH.bijective 1).1 (congrFun₂ e b v)
  obtain ⟨Θ, hΘ, hΘχ⟩ := OneHandlebody.exists_isSupportedFamily (V := W.toOneHandlebody) (V₁ := V₃)
    (V₂ := V₁) rfl h1 hχ₁ (hV₁.ge (mem_insert _ _)) (by
      rintro _ ⟨ψ, hψ, b, v, hv, rfl⟩
      obtain ⟨ψ₀, hψ₀, e⟩ := hc.1 ψ hψ
      refine ⟨_, ⟨mem_image_of_mem _ (hV₂.ge (mem_insert_of_mem _ hψ₀)), fun e' => ?_⟩, b, v, hv,
        ?_⟩
      · exact hχ₀ (hinj e' ▸ hψ₀)
      · exact (congrArg (H 1) (e b hv)).trans (hl _)) (by
      rintro _ ⟨ψ, hψ, b, v, hv, rfl⟩
      refine ⟨ψ, ⟨hV₁.ge (mem_insert_of_mem _ hψ), ?_⟩, b, v, hv, rfl⟩
      rintro rfl
      exact hχ hψ)
  obtain ⟨G, hG, hG1⟩ := hH.exists_trans (isFaceIsotopy_of_isSupportedFamily
    (hΘ.mono sdiff_subset))
  -- the handles correspond
  have key : ∀ ψ ∈ W.handles, ∀ ψ₀ : AttachingMap, (∀ b, EqOn (ψ₀ b) (F 1 ∘ ψ b) (closedBall 0 2)) →
      ∀ b, EqOn (ψ b) (G 1 ∘ ψ₀ b) (closedBall 0 2) := fun ψ hψ ψ₀ e b v hv => by
    rw [comp_apply, e b hv, hG1, comp_apply, comp_apply, hl]
    exact (hΘ.eq_of_notMem 1 fun h => h.2 ⟨ψ, hψ, b, v, hv, rfl⟩).symm
  have keyχ : ∀ b, EqOn (χ b) (G 1 ∘ χ₀ b) (closedBall 0 2) := fun b v hv => by
    rw [comp_apply, hG1]
    exact (hΘχ b v hv).symm
  have hne : ∀ ψ ∈ W.handles, ∀ ψ₀ ∈ W₀.handles,
      (∀ b, EqOn (ψ₀ b) (F 1 ∘ ψ b) (closedBall 0 2)) → (ψ = φ ↔ ψ₀ = φ₀) :=
    fun ψ hψ ψ₀ hψ₀ e => by
      constructor
      · rintro rfl
        exact (W₀.isFeet.injective ψ₀ (Or.inl (Or.inr hψ₀)) φ₀ (Or.inl (Or.inr hφ₀)) false false 0
          h0 0 h0 ((e false h0).trans (hφφ₀ false h0).symm)).1
      · rintro rfl
        exact (W.isFeet.injective ψ (Or.inl (Or.inr hψ)) φ (Or.inl (Or.inr hφ)) false false 0 h0 0
          h0 ((hF.bijective 1).1 ((e false h0).symm.trans (hφφ₀ false h0)))).1
  have hc₀ : W₀.toOneHandlebody.IsCarriedTo W.toOneHandlebody (G 1) :=
    ⟨fun ψ₀ hψ₀ => (hc.2 ψ₀ hψ₀).imp fun ψ h => ⟨h.1, key ψ h.1 ψ₀ h.2⟩,
      fun ψ hψ => (hc.1 ψ hψ).imp fun ψ₀ h => ⟨h.1, key ψ hψ ψ₀ h.2⟩⟩
  have hc₁ : V₂.IsCarriedTo V₁ (G 1) := by
    constructor
    · intro ψ₀ hψ₀
      obtain rfl | hψ₀ := hV₂.le hψ₀
      · exact ⟨χ, hV₁.ge (mem_insert _ _), keyχ⟩
      · exact (hc₀.1 ψ₀ hψ₀).imp fun ψ h => ⟨hV₁.ge (mem_insert_of_mem _ h.1), h.2⟩
    · intro ψ hψ
      obtain rfl | hψ := hV₁.le hψ
      · exact ⟨χ₀, hχ₀', keyχ⟩
      · exact (hc₀.2 ψ hψ).imp fun ψ₀ h => ⟨hV₂.ge (mem_insert_of_mem _ h.1), h.2⟩
  have hc₂ : (V₂.erase {φ₀}).IsCarriedTo (V₁.erase {φ}) (G 1) := by
    constructor
    · rintro ψ₀ ⟨hψ₀, hn⟩
      obtain rfl | hψ₀ := hV₂.le hψ₀
      · exact ⟨χ, ⟨hV₁.ge (mem_insert _ _), fun e => hχ (e ▸ hφ)⟩, keyχ⟩
      · obtain ⟨ψ, hψ, e⟩ := hc.2 ψ₀ hψ₀
        exact ⟨ψ, ⟨hV₁.ge (mem_insert_of_mem _ hψ), fun e' => hn ((hne ψ hψ ψ₀ hψ₀ e).1 e')⟩,
          key ψ hψ ψ₀ e⟩
    · rintro ψ ⟨hψ, hn⟩
      obtain rfl | hψ := hV₁.le hψ
      · exact ⟨χ₀, ⟨hχ₀', fun e => hχ₀ (e ▸ hφ₀)⟩, keyχ⟩
      · obtain ⟨ψ₀, hψ₀, e⟩ := hc.1 ψ hψ
        exact ⟨ψ₀, ⟨hV₂.ge (mem_insert_of_mem _ hψ₀), fun e' => hn ((hne ψ hψ ψ₀ hψ₀ e).2 e')⟩,
          key ψ hψ ψ₀ e⟩
  -- the exchange is carried along
  obtain ⟨g, hg, hg'⟩ := hG.exists_isTransport (V := W₀.toOneHandlebody)
    (V' := W.toOneHandlebody)
  obtain ⟨L, hL, hLT⟩ := OneHandlebody.exists_isotopicB_of_isSupportedFamily
    (V := W.toOneHandlebody) hΘ W.link
  have hW : IsTransport g W₀ (W.withLink L) := hg' _ _ (hg _ _ rfl rfl hc₀) (by
    refine hLT.trans ?_
    rw [hT, ← image_comp, hG1, comp_assoc, hl.comp_eq_id, comp_id]
    rfl)
  obtain ⟨W₂, hW₂, -, hex⟩ := h.exists_transport hW (hg _ _ h2 h1 hc₁)
    (V₃ := V₁.erase {φ}) (hW₁ ▸ hg _ _ h2 h1 hc₂) (hV₁.ge.trans' (subset_insert _ _)) sdiff_subset
  exact ⟨W₂, hW₂, hex.of_isotopicB hL⟩

end FurtherNotions.RelativeHandlebody

end
