import Canon.Bridge.Proofs.DouglasReutter.Pachner.Preserve
import Canon.Combinatorics.FiniteSimplicialComplex
import Canon.Topology.PiecewiseLinear.Triangulated.Proofs

/-!
# The complexes and moves of the proof of Pachner's theorem

The proof of Pachner's theorem works with sets of finite sets that contain the empty set. This file
says which of its notions are which official ones.

## Main results

* `Published2.Links.PiecewiseLinear.isFiniteComplex_iff`: finite complexes agree.
* `Published2.Links.PiecewiseLinear.isBistellarMoveOfDim_iff_exchange`: the admissible exchanges are
  the bistellar moves.
* `Published2.Links.PiecewiseLinear.isBistellarPair_iff_isExchange`,
  `Published2.Links.PiecewiseLinear.augment_bistellarFlip`: the pairs of simplices that give a move,
  and its result.
-/

open Geometry.SimplicialComplex PreAbstractSimplicialComplex

noncomputable section

namespace Published2.Links.PiecewiseLinear

/-- **The finite complexes agree.** A set `K` of finite sets is a finite complex in the sense of
`Pachner` exactly when it has finitely many vertices and consists of the simplices of a finite
simplicial complex on its vertices that has at least one simplex. -/
theorem isFiniteComplex_iff {V : Type*} (K : Set (Finset V)) :
    Pachner.IsFiniteComplex K ↔ ∃ (_ : Finite (Pachner.vertexSet K))
      (C : FiniteSimplicialComplex (Pachner.vertexSet K)), C.simplices.Nonempty ∧
        ∀ t : Finset V, t ∈ K ↔ ∃ σ ∈ C.simplices, Subtype.val '' σ = (t : Set V) := by
  classical
  constructor
  · intro hK
    have hfin := hK.finite_vertexSet.to_subtype
    have hsub : ∀ t ∈ K, Subtype.val '' (Subtype.val ⁻¹' (t : Set V) : Set (Pachner.vertexSet K)) =
        (t : Set V) := fun t ht => by
      rw [Subtype.image_preimage_coe, Set.inter_eq_right]
      exact hK.subset_vertexSet ht
    let C : FiniteSimplicialComplex (Pachner.vertexSet K) :=
      { simplices := {σ | ∃ t ∈ K, Subtype.val '' σ = (t : Set V)}
        subset_mem := by
          rintro σ τ ⟨t, ht, hσ⟩ hτ
          have hτt : Subtype.val '' τ ⊆ (t : Set V) := hσ ▸ Set.image_mono hτ
          exact ⟨(t.finite_toSet.subset hτt).toFinset, hK.mem_of_subset ht fun x hx =>
            hτt ((Set.Finite.mem_toFinset _).1 hx), by simp⟩
        singleton_mem := fun v => ⟨{v.1}, v.2, by simp⟩ }
    refine ⟨hfin, C, ⟨∅, ∅, hK.empty_mem, by simp⟩, fun t => ⟨fun ht =>
      ⟨_, ⟨t, ht, hsub t ht⟩, hsub t ht⟩, ?_⟩⟩
    rintro ⟨σ, ⟨s, hs, hσ⟩, ht⟩
    exact Finset.coe_injective (hσ.symm.trans ht) ▸ hs
  · rintro ⟨hfin, C, ⟨σ, hσ⟩, hC⟩
    refine ⟨(hC ∅).2 ⟨∅, C.subset_mem hσ (Set.empty_subset σ), by simp⟩, fun {s t} hs hts => ?_,
      (Set.toFinite (Pachner.vertexSet K)).toFinset, fun t ht x hx => ?_⟩
    · obtain ⟨σ, hσ, hσs⟩ := (hC s).1 hs
      have hts' : (t : Set V) ⊆ Subtype.val '' σ := hσs ▸ Finset.coe_subset.2 hts
      refine (hC t).2 ⟨Subtype.val ⁻¹' (t : Set V), C.subset_mem hσ fun x hx => ?_, ?_⟩
      · exact (Subtype.val_injective.mem_set_image).1 (hts' hx)
      · rw [Subtype.image_preimage_coe, Set.inter_eq_right]
        exact hts'.trans (Subtype.coe_image_subset _ _)
    · obtain ⟨σ, -, hσt⟩ := (hC t).1 ht
      rw [Set.Finite.mem_toFinset]
      exact Subtype.coe_image_subset _ _ (hσt.symm ▸ Finset.mem_coe.2 hx)

variable {V : Type*} [DecidableEq V]

/-- A pair supports a bistellar move with `n + 2` vertices in all exactly when the exchange along it
can be made and is admissible for bistellar moves on `n + 2` vertices. -/
theorem isBistellarPair_iff_isExchange {n : ℕ} {K : PreAbstractSimplicialComplex V}
    {A B : Finset V} :
    K.IsBistellarPair A B ∧ A.card + B.card = n + 2 ↔
      Pachner.IsExchange (Pachner.augment K) A B ∧
        Pachner.IsAdmissible (some (n + 1)) (Pachner.augment K) A B := by
  have haug : ∀ {t : Finset V}, t.Nonempty → (t ∈ Pachner.augment K ↔ t ∈ K.faces) :=
    Pachner.mem_augment_iff_of_nonempty
  have hdown : ∀ {s t : Finset V}, s ∈ K.faces → t ⊆ s → t ∈ Pachner.augment K := fun {s t} hs ht =>
    t.eq_empty_or_nonempty.imp id fun hne => (K.isRelLowerSet_faces hs).2 ht hne
  constructor
  · rintro ⟨⟨hA, hB, hd, hBK, hlk⟩, hcard⟩
    have hAne := (K.isRelLowerSet_faces hA).1
    have hempty : ∀ w, Disjoint A w → Disjoint B w → A ∪ w ∈ Pachner.augment K → w = ∅ := by
      intro w hAw hBw hm
      by_contra hne
      have hw := Finset.nonempty_iff_ne_empty.2 hne
      exact hne (Finset.disjoint_self_iff_empty w |>.1 (hBw.mono_left
        ((hlk w hw hAw).1 ((haug (hAne.mono Finset.subset_union_left)).1 hm)).subset))
    refine ⟨⟨hAne, hB, hd, Or.inr hA, fun h => hBK ((haug hB).1 h), fun t hdt hBt hm => ?_⟩,
      fun d hd => ?_⟩
    · have h0 := hempty (t \ B) (hdt.mono_right Finset.sdiff_subset) Finset.disjoint_sdiff hm
      have hs : t ⊂ B := ⟨Finset.sdiff_eq_empty_iff_subset.1 h0, hBt⟩
      obtain rfl | hne := t.eq_empty_or_nonempty
      · rw [Finset.union_empty]
        exact Or.inr hA
      · exact Or.inr ((hlk t hne hdt).2 hs)
    · obtain rfl : n + 1 = d := Option.mem_some.1 hd
      exact ⟨by omega, hempty⟩
  · rintro ⟨h, hadm⟩
    obtain ⟨hcard, hempty⟩ := hadm (n + 1) rfl
    have hA := (haug h.nonempty_left).1 h.mem
    refine ⟨⟨hA, h.nonempty_right, h.disjoint, fun hB => h.not_mem (Or.inr hB),
      fun t ht hdt => ⟨fun hm => ⟨?_, fun hB => ?_⟩, fun hs => ?_⟩⟩, by omega⟩
    · exact Finset.sdiff_eq_empty_iff_subset.1 (hempty (t \ B)
        (hdt.mono_right Finset.sdiff_subset) Finset.disjoint_sdiff
        (hdown hm (Finset.union_subset_union_right Finset.sdiff_subset)))
    · exact h.not_mem (hdown hm (hB.trans Finset.subset_union_right))
    · refine (haug (ht.mono Finset.subset_union_right)).1 (h.union_mem t hdt hs.2 ?_)
      rw [Finset.sdiff_eq_empty_iff_subset.2 hs.1, Finset.union_empty]
      exact h.mem

/-- **The exchange is the bistellar flip.** Along a pair that supports a bistellar move the faces of
the flipped complex, with the empty one, are the exchange of the faces of the complex. -/
theorem augment_bistellarFlip {K : PreAbstractSimplicialComplex V} {A B : Finset V}
    (h : K.IsBistellarPair A B) :
    Pachner.augment (K.bistellarFlip A B) = Pachner.exchange (Pachner.augment K) A B := by
  obtain ⟨hA, hB, hd, hBK, hlk⟩ := h
  have hAne := (K.isRelLowerSet_faces hA).1
  ext t
  rw [Pachner.mem_exchange, Pachner.mem_augment, Pachner.mem_augment]
  constructor
  · rintro (rfl | ⟨ht, hAt⟩ | ⟨-, hsub, hAt⟩)
    · exact ⟨fun hs => hAne.ne_empty (Finset.subset_empty.1 hs), Or.inl (Or.inl rfl)⟩
    · exact ⟨hAt, Or.inl (Or.inr ht)⟩
    · refine ⟨hAt, Or.inr (Or.inr ?_)⟩
      rwa [Finset.union_eq_left.2 fun x hx => (Finset.mem_union.1
        (hsub (Finset.mem_sdiff.1 hx).1)).resolve_right (Finset.mem_sdiff.1 hx).2]
  · rintro ⟨hAt, (rfl | ht) | ht⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨ht, hAt⟩)
    · obtain rfl | hne := t.eq_empty_or_nonempty
      · exact Or.inl rfl
      refine Or.inr (Or.inr ⟨hne, fun x hx => ?_, hAt⟩)
      by_contra hn
      rw [Finset.mem_union, not_or] at hn
      have hm := (K.isRelLowerSet_faces ((Pachner.mem_augment_iff_of_nonempty
        (hAne.mono Finset.subset_union_left)).1 ht)).2 (Finset.union_subset_union_right
          (Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨hx, hn.2⟩)))
        (hAne.mono Finset.subset_union_left)
      exact hn.2 (((hlk {x} (Finset.singleton_nonempty x)
        (Finset.disjoint_singleton_right.2 hn.1)).1 hm).subset (Finset.mem_singleton_self x))

/-- **The admissible exchanges are the bistellar moves.** A complex `L` arises from `K` by a
bistellar move of dimension `n` exactly when its faces, with the empty one, are an exchange of those
of `K` that can be made and is admissible for bistellar moves on `n + 2` vertices. -/
theorem isBistellarMoveOfDim_iff_exchange (n : ℕ) (K L : PreAbstractSimplicialComplex V) :
    IsBistellarMoveOfDim n K L ↔ ∃ A B, Pachner.IsExchange (Pachner.augment K) A B ∧
      Pachner.IsAdmissible (some (n + 1)) (Pachner.augment K) A B ∧
        Pachner.augment L = Pachner.exchange (Pachner.augment K) A B := by
  rw [isBistellarMoveOfDim_iff]
  refine exists₂_congr fun A B => ?_
  rw [← and_assoc, ← and_assoc, isBistellarPair_iff_isExchange]
  refine and_congr_right fun h => ?_
  rw [← augment_bistellarFlip (isBistellarPair_iff_isExchange.2 h).1]
  exact Pachner.augment_injective.eq_iff.symm

end Published2.Links.PiecewiseLinear
