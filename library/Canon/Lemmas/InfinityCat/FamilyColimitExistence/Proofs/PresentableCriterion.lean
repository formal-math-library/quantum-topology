import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.Presentable.Reflective
import Canon.Lemmas.InfinityCat.Proofs.DetectionTransfer
import Canon.Lemmas.InfinityCat.PrLLimits.InitialFamilies

/-!
# Presentability from jointly conservative cocontinuous right adjoints

A cocomplete quasicategory with small fillers is presentable as soon as it has a small family
of jointly conservative maps to presentable quasicategories which preserve small colimits and
have left adjoints: the values of the left adjoints at generators are compact and detect
invertible edges (compare Lurie, *Higher topos theory*, Proposition 5.5.7.2).

## Main results

* `InfinityCat.isPresentable_of_adjunctions`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

attribute [local instance] Adjunction.quasicategory_obj

/-- **Jointly conservative cocontinuous right adjoints to presentable quasicategories give
presentability.** -/
theorem isPresentable_of_adjunctions {P : SSet.QCat.{u}} {ι : Type*} [Small.{w} ι]
    {X : ι → SSet.QCat.{u}} (hP : SSet.IsCocomplete.{w} P.obj)
    (hfill : HasSmallFillers.{w} P.obj) (hX : ∀ i, IsPresentable.{w} (X i).obj)
    {F : ∀ i, X i ⟶ P} {G : ∀ i, P ⟶ X i}
    (adj : ∀ i, InfinityCat.Adjunction (F i) (G i))
    (hG : ∀ i, SSet.PreservesSmallColimits.{w} (G i).hom)
    (hcons : ∀ ⦃x y : P.obj _⦋0⦌⦄ (e : Edge x y),
      (∀ i, IsInvertibleEdge (e.map (G i).hom)) → IsInvertibleEdge e) :
    IsPresentable.{w} P.obj := by
  choose κ S hκ hS hSc hdet using fun i => IsPresentable.exists_detecting (hX i).sset
  let b := max Cardinal.aleph0 (⨆ i, κ i)
  have hb : ∀ i, κ i ≤ Order.succ b := fun i =>
    (le_ciSup Cardinal.bddAbove_of_small i).trans ((le_max_right _ _).trans (Order.le_succ b))
  have := fun i => small_range.{w} fun g : S i => (F i).hom.app _ g.1
  refine isPresentable_of_generators hP hfill.locallySmall
    (Cardinal.isRegular_succ (le_max_left _ _ : Cardinal.aleph0 ≤ b))
    (⋃ i, Set.range fun g : S i => (F i).hom.app _ g.1) ?_ fun x y e he => hcons e fun i => ?_
  · intro v hv
    obtain ⟨i, ⟨g, hg⟩, rfl⟩ := Set.mem_iUnion.1 hv
    exact (adj i).isCardinalCompact_app (fun K hK p c _ hc => hG i K hK p c hc)
      (isCardinalCompact_of_le (hb i) (hSc i g hg))
  · refine hdet i (e.map (G i).hom) fun g hg => ?_
    have h := (adj i).solvesBoxes_map g
      (he _ (Set.mem_iUnion.2 ⟨i, ⟨g, hg⟩, rfl⟩))
    rwa [SSet.yonedaEquiv_symm_comp] at h

end InfinityCat
