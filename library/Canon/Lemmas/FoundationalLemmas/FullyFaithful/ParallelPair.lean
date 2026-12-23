import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Two functors on a parallel pair that are not fully faithful

The functor from the walking parallel pair to `[1]` identifies two morphisms: it is full and not
faithful. The functor from `[1]` that picks one of the two morphisms is faithful and not full.
Neither nerve is fully faithful, so full faithfulness asks for both composites with the map back
to be homotopic to identities.
-/

open CategoryTheory Limits Simplicial SSet

namespace FoundationalLemmas.FullyFaithful

/-- Edges with one class in the homotopy category of the nerve of a category name one morphism. -/
theorem homEquiv_eq_of_homMk_eq {C : Type} [SmallCategory C] {x y : (nerve C) _⦋0⦌}
    {e e' : Edge x y} (h : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) :
    nerve.homEquiv e = nerve.homEquiv e' := by
  have := congrArg (Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((truncation 2).obj (nerve C)))).map h
  exact (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).symm.trans
    (this.trans (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _))

/-- The functor from the walking parallel pair to `[1]` is bijective on objects and surjective on
morphisms; its nerve is not fully faithful. -/
theorem not_isFullyFaithful_collapseParallelPair :
    ¬ SSet.Quasicategory.IsFullyFaithful
      (nerveMap (parallelPair (homOfLE (by decide : (0 : Fin 2) ≤ 1))
        (homOfLE (by decide : (0 : Fin 2) ≤ 1)))) := by
  intro h
  let f := nerveMap (parallelPair (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  let l : WalkingParallelPair.zero ⟶ WalkingParallelPair.one := WalkingParallelPairHom.left
  let r : WalkingParallelPair.zero ⟶ WalkingParallelPair.one := WalkingParallelPairHom.right
  have hd : (nerve.edgeMk l).map f = (nerve.edgeMk r).map f :=
    Edge.ext (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  have := InfinityCat.faithful_mapHomotopyCategory_of_isFullyFaithful h
  have e := (Truncated.mapHomotopyCategory ((truncation 2).map f)).map_injective
    (a₁ := Truncated.HomotopyCategory.homMk (nerve.edgeMk l).toTruncated)
    (a₂ := Truncated.HomotopyCategory.homMk (nerve.edgeMk r).toTruncated)
    (congrArg (fun d : Edge _ _ => Truncated.HomotopyCategory.homMk d.toTruncated) hd)
  have := homEquiv_eq_of_homMk_eq e
  simp [l, r] at this

/-- The functor from `[1]` to the walking parallel pair at the left morphism is bijective on
objects and injective on morphisms; its nerve is not fully faithful. -/
theorem not_isFullyFaithful_leftOfParallelPair :
    ¬ SSet.Quasicategory.IsFullyFaithful
      (nerveMap (ComposableArrows.mk₁ (C := WalkingParallelPair)
        (X₀ := .zero) (X₁ := .one) .left)) := by
  intro h
  let r : WalkingParallelPair.zero ⟶ WalkingParallelPair.one := WalkingParallelPairHom.right
  obtain ⟨e, he⟩ := InfinityCat.exists_homMk_map_eq_of_isFullyFaithful h
    (x := nerveEquiv.symm (0 : Fin 2)) (y := nerveEquiv.symm (1 : Fin 2)) (nerve.edgeMk r)
  obtain rfl : e = nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1)) :=
    nerve.homEquiv.injective (Subsingleton.elim _ _)
  have h' := homEquiv_eq_of_homMk_eq he
  have hl : nerve.homEquiv ((nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))).map
      (nerveMap (ComposableArrows.mk₁ (C := WalkingParallelPair) (X₀ := .zero) (X₁ := .one)
        .left))) = WalkingParallelPairHom.left :=
    nerve.homEquiv_edgeMk_map_nerveMap _ _
  have hr : WalkingParallelPairHom.left = WalkingParallelPairHom.right :=
    hl.symm.trans (h'.trans (nerve.homEquiv_edgeMk r))
  cases hr

end FoundationalLemmas.FullyFaithful
