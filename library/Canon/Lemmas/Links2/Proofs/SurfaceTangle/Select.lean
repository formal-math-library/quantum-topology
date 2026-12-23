/-
Some strands of a tangle give a subtangle.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Components
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Select
import Canon.Published2.SurfaceTangle.Subtangle

/-!
# Some strands of a tangle

In the proofs some loops and arcs of a tangle, given by framed curves, form a tangle
(`Canon.Skein.Tangle.select`).  The bands along the selected strands are the official subtangle
(`Published2.SurfaceTangle.subtangle`) of the bands along the tangle: its components are the
components on which the selected strands lie.

## Main statements

* `Published2.Links.StatedTangle.IsBandsOf.select`: the bands along the selected strands.
-/

open Set Function Canon Canon.Skein Skein
open scoped Manifold

namespace Published2.Links.StatedTangle

variable {S : MarkedSurface} {α : Tangle S.punctured} {σ : α.End → ℤˣ}
  {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}

/-- **The bands along some strands of a tangle** are the subtangle of the components on which these
strands lie. -/
theorem IsBandsOf.select (h : IsBandsOf ⟨α, σ⟩ T) {n m : ℕ} {f : Fin n → Fin α.numLoops}
    {g : Fin m → Fin α.numArcs} (hf : Injective f) (hg : Injective g) :
    IsBandsOf ⟨α.select f g hf hg, fun p => σ (g p.1, p.2)⟩
      (SurfaceTangle.subtangle T
        (ConnectedComponents.mk '' (Subtype.val ⁻¹' (α.select f g hf hg).image))) := by
  obtain ⟨c, a, hp, hT, hl, ha⟩ := h
  have hB : T.1.1 = bandSystemSet c a := congrArg Prod.fst hT
  obtain ⟨e, he⟩ := exists_bandEquiv hp hB
  refine ⟨fun i => c (f i), fun j => a (g j), hp.reindex hf hg, ?_, fun i => hl (f i),
    fun j => ha (g j)⟩
  set K := ConnectedComponents.mk '' (Subtype.val ⁻¹' (α.select f g hf hg).image : Set T.1.1)
  let C : Fin α.numLoops ⊕ Fin α.numArcs → Set (S.punctured × ℝ) :=
    Sum.elim (band c) fun j => a j '' bandRect
  have hC : bandSystemSet c a = ⋃ k, C k := by
    rw [iUnion_sum, bandSystemSet, bandSet_eq_iUnion]
    rfl
  have hC' : bandSystemSet (fun i => c (f i)) (fun j => a (g j)) = ⋃ k, C (Sum.map f g k) := by
    rw [iUnion_sum, bandSystemSet, bandSet_eq_iUnion]
    rfl
  have hL : ∀ i t, (α.loop i t).proj ∈ C (.inl i) := fun i t => (hl i t).1 ▸ ⟨(t, 0), by simp, rfl⟩
  have hA : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj ∈ C (.inr j) := fun j t ht =>
    (ha j t ht).1 ▸ ⟨(t, 0), ⟨ht, by simp⟩, rfl⟩
  have key : ∀ k, ∀ x ∈ C k, x ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' K) ↔
      k ∈ range (Sum.map f g) := fun k x hx => by
    have hx' : x ∈ T.1.1 := hB ▸ hC ▸ mem_iUnion_of_mem k hx
    constructor
    · rintro ⟨x, ⟨y, ⟨q, hq, hqy⟩, hyx⟩, rfl⟩
      obtain ⟨k', hk'⟩ : ∃ k', y.1 ∈ C (Sum.map f g k') := by
        rw [← hqy]
        rcases hq with hq | hq
        · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
          exact ⟨.inl i, hL _ t⟩
        · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hq
          exact ⟨.inr j, hA _ t ht⟩
      exact ⟨k', e.injective ((he _ y hk').trans (hyx.trans (he k x hx).symm))⟩
    · rintro ⟨k', rfl⟩
      obtain ⟨y, hy, hyC⟩ : ∃ y ∈ (α.select f g hf hg).image, y ∈ C (Sum.map f g k') := by
        rcases k' with i | j
        · exact ⟨_, ⟨_, .inl (mem_iUnion_of_mem i ⟨0, rfl⟩), rfl⟩, hL _ 0⟩
        · exact ⟨_, ⟨_, .inr (mem_iUnion_of_mem j ⟨0, by simp, rfl⟩), rfl⟩, hA _ 0 (by simp)⟩
      have hy' : y ∈ T.1.1 := hB ▸ hC ▸ mem_iUnion_of_mem _ hyC
      exact ⟨⟨x, hx'⟩, ⟨⟨y, hy'⟩, hy, (he _ ⟨y, hy'⟩ hyC).symm.trans (he _ ⟨x, hx'⟩ hx)⟩, rfl⟩
  have hE : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ {p q : Prop} {x}, p ∧ a j (0, s) = x ∨ q ∧ a j (1, s) = x →
      x ∈ C (.inr j) := by
    rintro j s hs p q _ (⟨-, rfl⟩ | ⟨-, rfl⟩)
    exacts [⟨(0, s), ⟨by simp, hs⟩, rfl⟩, ⟨(1, s), ⟨by simp, hs⟩, rfl⟩]
  refine Prod.ext (Subset.antisymm (fun x hx => ?_) fun x hx => ?_)
    (funext fun l => Subset.antisymm (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hC ▸ hB ▸ Subtype.coe_image_subset _ _ hx)
    obtain ⟨k', rfl⟩ := (key k x hk).1 hx
    exact hC'.superset (mem_iUnion_of_mem k' hk)
  · obtain ⟨k', hk⟩ := mem_iUnion.1 (hC'.subset hx)
    exact (key _ x hk).2 ⟨k', rfl⟩
  · obtain ⟨j, s, hs, h⟩ := (congrFun (congrArg Prod.snd hT) l).subset hx.1
    obtain ⟨i | j, hj⟩ := (key _ x (hE j s hs h)).1 hx.2
    · cases hj
    · obtain rfl := Sum.inr_injective hj
      exact ⟨j, s, hs, h⟩
  · obtain ⟨j, s, hs, h⟩ := hx
    exact ⟨(congrFun (congrArg Prod.snd hT) l).superset ⟨g j, s, hs, h⟩,
      (key _ x (hE _ s hs h)).2 ⟨.inr j, rfl⟩⟩

end Published2.Links.StatedTangle
