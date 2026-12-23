import Canon.Lemmas.BranchedCover.BridgeLink.Proofs.VerticalBridge
import Canon.Lemmas.Links2.Proofs.BridgePresentation.Arcs

/-!
# The link of graphs over the arcs of a bridge presentation

The proofs about branched covers turn two families of plane arcs into the link
`BranchedCover.BridgeLink.verticalLink`, which consists of the graphs of one height function and its
negative over the arcs. It is presented by the official bridge presentation with these arcs.

## Main results

* `Published2.Links.BridgePresentation.presents_verticalLink`
-/

open BranchedCover unitInterval

namespace Published2.Links.BridgePresentation

/-- **The link of graphs over the arcs of an official bridge presentation `P` is presented by `P`.**
All data of the proofs are the arcs of some `P`, by `arcs_surjective`. -/
theorem presents_verticalLink {n : ℕ} (P : Published2.BridgePresentation n) :
    P.Presents (BridgeLink.verticalLink (arcs P)) := by
  have hzero (i : Fin n) (z : ℂ) :
      BridgeLink.verticalHeight (arcs P) z = 0 ↔ ∃ j, z = P.over j 0 ∨ z = P.over j 1 :=
    (BridgeLink.verticalHeight_eq_zero_iff (arcs P) i.pos z).trans
      (exists_congr fun j => by simp [arcs])
  have hzero' (i : Fin n) (z : ℂ) :
      BridgeLink.verticalHeight (arcs P) z = 0 ↔ ∃ j, z = P.under j 0 ∨ z = P.under j 1 :=
    (hzero i z).trans (Set.ext_iff.1 P.ends_eq z)
  have hpos {f : Fin n → I → ℂ} (hf : Function.Injective fun p : Fin n × I => f p.1 p.2)
      (i : Fin n) {t : I} (ht : t ∈ Set.Ioo 0 1) : ¬ ∃ j, f i t = f j 0 ∨ f i t = f j 1 := by
    rintro ⟨j, h | h⟩
    · exact ht.1.ne' (congrArg Prod.snd (@hf (i, t) (j, 0) h))
    · exact ht.2.ne (congrArg Prod.snd (@hf (i, t) (j, 1) h))
  have hcont := BridgeLink.continuous_verticalHeight (arcs P)
  have hnonneg := BridgeLink.verticalHeight_nonneg (arcs P)
  refine ⟨fun i t => BridgeLink.verticalHeight (arcs P) (P.over i t),
    fun i t => -BridgeLink.verticalHeight (arcs P) (P.under i t),
    fun i => ⟨hcont.comp (P.continuous_over i), (hcont.comp (P.continuous_under i)).neg⟩,
    fun i => ⟨(hzero i _).2 ⟨i, .inl rfl⟩, (hzero i _).2 ⟨i, .inr rfl⟩,
      neg_eq_zero.2 ((hzero' i _).2 ⟨i, .inl rfl⟩), neg_eq_zero.2 ((hzero' i _).2 ⟨i, .inr rfl⟩)⟩,
    fun i t ht => ⟨(hnonneg _).lt_of_ne' fun h => hpos P.injective_over i ht ((hzero i _).1 h),
      neg_neg_of_pos <| (hnonneg _).lt_of_ne' fun h =>
        hpos P.injective_under i ht ((hzero' i _).1 h)⟩, ?_⟩
  ext p
  simp only [BridgeLink.verticalLink, BridgeLink.atHeight, BridgeLink.toPlane, arcs, Set.mem_union,
    Set.mem_image, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨_, ⟨i, t, rfl⟩, rfl⟩ | ⟨_, ⟨i, t, rfl⟩, rfl⟩)
    · exact ⟨i, t, .inl rfl⟩
    · exact ⟨i, t, .inr rfl⟩
  · rintro ⟨i, t, rfl | rfl⟩
    · exact .inl ⟨_, ⟨i, t, rfl⟩, rfl⟩
    · exact .inr ⟨_, ⟨i, t, rfl⟩, rfl⟩

end Published2.Links.BridgePresentation
