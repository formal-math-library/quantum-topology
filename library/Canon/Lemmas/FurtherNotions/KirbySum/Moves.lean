/-
Slides, isotopies of framed links and cancelling pairs in one of two handlebodies side by side.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Moves
import Canon.Lemmas.FurtherNotions.KirbySum.Sum

/-!
# Moves of boundary connected sums

When one of two relative 2-handlebodies undergoes a slide, an isotopy of the framed link or the
addition of a cancelling pair, so does their boundary connected sum.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsSlide.beside_right`,
  `FurtherNotions.RelativeHandlebody.Handlebody.IsSlide.beside_left`
* `FurtherNotions.RelativeHandlebody.Handlebody.isIsotopic_beside_right_of_isotopicB`,
  `FurtherNotions.RelativeHandlebody.Handlebody.isIsotopic_beside_left_of_isotopicB`
* `FurtherNotions.RelativeHandlebody.Handlebody.IsCancellingPair.beside_right`,
  `FurtherNotions.RelativeHandlebody.Handlebody.IsCancellingPair.beside_left`
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

open KirbySum

variable {s t s' t' : ℕ} {W W₁ : Handlebody s t} {W' W₁' : Handlebody s' t'}

/-- A slide of 2-handles of the left part is a slide of 2-handles of the boundary connected sum.
-/
theorem IsSlide.beside_right (h : W.IsSlide W₁) (W' : Handlebody s' t') :
    (W.beside W').IsSlide (W₁.beside W') := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨((W.withLink L).beside W').link, hL.image_union
    (W.isEmbedding_putLeft W'.toOneHandlebody).contMDiff_map
    (W.isEmbedding_putLeft W'.toOneHandlebody).injective_map
    (W.isEmbedding_putLeft W'.toOneHandlebody).injective_mfderiv_map
    (C := (W.isEmbedding_putRight W'.toOneHandlebody).mapLink W'.link)
    ((W.disjoint_range_map_beside W'.toOneHandlebody).mono_right (image_subset_range _ _)) rfl rfl,
    rfl⟩

/-- A slide of 2-handles of the right part is a slide of 2-handles of the boundary connected sum.
-/
theorem IsSlide.beside_left (W : Handlebody s t) (h : W'.IsSlide W₁') :
    (W.beside W').IsSlide (W.beside W₁') := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨(W.beside (W'.withLink L)).link, hL.image_union
    (W.isEmbedding_putRight W'.toOneHandlebody).contMDiff_map
    (W.isEmbedding_putRight W'.toOneHandlebody).injective_map
    (W.isEmbedding_putRight W'.toOneHandlebody).injective_mfderiv_map
    (C := (W.isEmbedding_putLeft W'.toOneHandlebody).mapLink W.link)
    ((W.disjoint_range_map_beside W'.toOneHandlebody).symm.mono_right (image_subset_range _ _))
    (union_comm _ _) (union_comm _ _), rfl⟩

/-- An isotopy of the framed link of the left part is an isotopy of the boundary connected sum. -/
theorem isIsotopic_beside_right_of_isotopicB (W : Handlebody s t)
    {L : FramedLink (𝓡 3) W.region.Front} (h : W.link.IsotopicB L) (W' : Handlebody s' t') :
    (W.beside W').IsIsotopic ((W.withLink L).beside W') :=
  Or.inr ⟨((W.withLink L).beside W').link, isotopicB_image_union
    (W.isEmbedding_putLeft W'.toOneHandlebody).contMDiff_map
    (W.isEmbedding_putLeft W'.toOneHandlebody).injective_map
    (W.isEmbedding_putLeft W'.toOneHandlebody).injective_mfderiv_map
    (C := (W.isEmbedding_putRight W'.toOneHandlebody).mapLink W'.link)
    ((W.disjoint_range_map_beside W'.toOneHandlebody).mono_right (image_subset_range _ _)) h rfl
    rfl, rfl⟩

/-- An isotopy of the framed link of the right part is an isotopy of the boundary connected sum.
-/
theorem isIsotopic_beside_left_of_isotopicB (W : Handlebody s t) (W' : Handlebody s' t')
    {L : FramedLink (𝓡 3) W'.region.Front} (h : W'.link.IsotopicB L) :
    (W.beside W').IsIsotopic (W.beside (W'.withLink L)) :=
  Or.inr ⟨(W.beside (W'.withLink L)).link, isotopicB_image_union
    (W.isEmbedding_putRight W'.toOneHandlebody).contMDiff_map
    (W.isEmbedding_putRight W'.toOneHandlebody).injective_map
    (W.isEmbedding_putRight W'.toOneHandlebody).injective_mfderiv_map
    (C := (W.isEmbedding_putLeft W'.toOneHandlebody).mapLink W.link)
    ((W.disjoint_range_map_beside W'.toOneHandlebody).symm.mono_right (image_subset_range _ _)) h
    (union_comm _ _) (union_comm _ _), rfl⟩

/-- An embedding of one handlebody in another one carries cancelling pairs to cancelling pairs, when
the rest of the other handlebody lies outside its range. -/
theorem IsCancellingPair.image_union {a b : ℕ} {V V₁ : Handlebody a b} {g : Space → Space}
    (h : W.IsCancellingPair W₁) (hg : Injective g) (he : W₁.region.IsEmbedding V₁.region g)
    (hh : V₁.height = V.height) {F : Set AttachingMap} (hF : ∀ φ ∈ F, φ false 0 ∉ range g)
    (hV : V.handles = mapFeet g W.handles ∪ F) (hV₁ : V₁.handles = mapFeet g W₁.handles ∪ F)
    {K : Set Space} (hK : Disjoint (range g) K) (ht : V.trace = g '' W.trace ∪ K)
    (ht₁ : V₁.trace = g '' W₁.trace ∪ K) : V.IsCancellingPair V₁ := by
  obtain ⟨φ, hφ, -, hW, hd, k, hk, hk1, hkd, hkt⟩ := h
  obtain ⟨k', hk', hk1', e⟩ := hk1.exists_image he hg hk
  refine ⟨fun b v => g (φ b v), ?_, hh, ?_, ?_, k', hk', hk1', ?_, ?_⟩
  · rw [hV]
    rintro (⟨ψ, hψ, e⟩ | h)
    · refine hφ ?_
      rwa [← show ψ = φ from funext fun b => funext fun v => hg (congrFun (congrFun e b) v)]
    · exact hF _ h ⟨_, rfl⟩
  · rw [hV₁, hV, hW, mapFeet, image_insert_eq, insert_union]
    rfl
  · rw [ht]
    refine Disjoint.union_left (disjoint_left.2 ?_) (disjoint_left.2 fun p hp hp' => ?_)
    · rintro _ ⟨p, hp, rfl⟩ ⟨ψ, rfl, b, v, hv, e⟩
      exact disjoint_left.1 hd hp ⟨φ, rfl, b, v, hv, hg e⟩
    · obtain ⟨ψ, rfl, b, v, hv, rfl⟩ := hp'
      exact disjoint_left.1 hK ⟨_, rfl⟩ hp
  · rw [e, ht]
    exact (disjoint_image_of_injective hg hkd).union_left
      (hK.symm.mono_right (image_subset_range _ _))
  · rw [e, ht, ht₁, hkt, Set.image_union, union_right_comm]

/-- A cancelling pair of the left part is a cancelling pair of the boundary connected sum. -/
theorem IsCancellingPair.beside_right (h : W.IsCancellingPair W₁) (W' : Handlebody s' t') :
    (W.beside W').IsCancellingPair (W₁.beside W') := by
  have hh : W₁.height = W.height := h.choose_spec.2.1
  refine h.image_union (isPositiveEmbedding_putLeft s t W.one_le_height).injective
    (hh ▸ W₁.isEmbedding_putLeft W'.toOneHandlebody) rfl
    (F := mapFeet (putRight s t W'.height) W'.handles) ?_ rfl (by rw [← hh]; rfl)
    (K := putRight s t W'.height '' W'.trace) ?_ (W.trace_beside W')
    (by rw [← hh]; exact W₁.trace_beside W')
  · rintro _ ⟨φ, -, rfl⟩ ⟨p, e⟩
    exact putLeft_ne_putRight _ _ e
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, -, e⟩
    exact putLeft_ne_putRight _ _ e.symm

/-- A cancelling pair of the right part is a cancelling pair of the boundary connected sum. -/
theorem IsCancellingPair.beside_left (W : Handlebody s t) (h : W'.IsCancellingPair W₁') :
    (W.beside W').IsCancellingPair (W.beside W₁') := by
  have hh : W₁'.height = W'.height := h.choose_spec.2.1
  refine h.image_union (isPositiveEmbedding_putRight s t W'.one_le_height).injective
    (hh ▸ W.isEmbedding_putRight W₁'.toOneHandlebody) rfl
    (F := mapFeet (putLeft s t W.height) W.handles) ?_ (union_comm _ _)
    (by rw [← hh]; exact union_comm _ _)
    (K := putLeft s t W.height '' W.trace) ?_ ((W.trace_beside W').trans (union_comm _ _))
    (by rw [← hh]; exact (W.trace_beside W₁').trans (union_comm _ _))
  · rintro _ ⟨φ, -, rfl⟩ ⟨p, e⟩
    exact putLeft_ne_putRight _ _ e.symm
  · rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, -, e⟩
    exact putLeft_ne_putRight _ _ e

end FurtherNotions.RelativeHandlebody.Handlebody

end
