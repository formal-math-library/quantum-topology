import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Natural transformations that become invertible over a base

## Main results

* `InfinityCat.areNaturallyEquivalentOver_of_natTrans`: if a transformation of functors lies over
  the identity and a map inverts its components, the restrictions of the map along the two functors
  are naturally equivalent over the base.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {A B D : Type u} [Category.{0} A] [Category.{0} B] [Category.{0} D]

/-- A transformation over the base gives a natural equivalence after a map that inverts its
components. -/
theorem areNaturallyEquivalentOver_of_natTrans {P : B ⥤ D} {F G : A ⥤ B} (α : F ⟶ G)
    (h : F ⋙ P = G ⋙ P) (hα : Functor.whiskerRight α P = eqToHom h) {V : SSet.{u}}
    {q : V ⟶ nerve D} [InnerFibration q] {N : nerve B ⟶ V} (hN : N ≫ q = nerveMap P)
    (hNα : ∀ a, IsInvertibleEdge ((nerve.edgeMk (α.app a)).map N)) :
    AreNaturallyEquivalentOver q (nerveMap F ≫ N) (nerveMap G ≫ N) := by
  refine areNaturallyEquivalentOver_of_transformation (nerveHomotopy α ≫ N) ?_ ?_ ?_ fun a => ?_
  · rw [← Category.assoc, ι₀_nerveHomotopy]
  · rw [← Category.assoc, ι₁_nerveHomotopy]
  · rw [Category.assoc, hN, nerveHomotopy_comp_nerveMap_eq_whiskerRight, hα, nerveHomotopy_eqToHom,
      Category.assoc, hN]
    rfl
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    refine isInvertibleEdge_of_edge_eq (f := (nerve.edgeMk (α.app a)).map N) ?_ (hNα a)
    exact ((component_comp _ _ _).trans (congrArg (N.app _) (component_nerveHomotopy α a))).symm

end InfinityCat
