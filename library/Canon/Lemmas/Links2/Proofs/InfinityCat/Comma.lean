/-
The comma simplicial set of a map over a vertex, as a pullback of the official slice.
-/
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnitPrism
import Canon.Lemmas.Links2.Proofs.Quasicategory.OverVertex

/-!
# The comma simplicial set of a map over a vertex

For a map `f : C ⟶ D` of simplicial sets and a vertex `d` of `D` the proofs take the pairs of a
simplex of `C` and a simplex over `d` with the same image in `D`.  They are the pullback along `f`
of the official slice `SSet.sliceOverVertex d`.

## Main statements

* `Published2.Links.InfinityCat.isPullback_comma`
-/

universe u

open CategoryTheory Simplicial
open CartesianMonoidalCategory (fst)

namespace Published2.Links.InfinityCat

/-- **The comma simplicial set of a map over a vertex**: `InfinityCat.KanExtensions.comma f d` is
the pullback `C ×_D D/d` of the official slice over `d`, for every map `f : C ⟶ D` of simplicial
sets and every vertex `d` of `D`. -/
theorem isPullback_comma {C D : SSet.{u}} (f : C ⟶ D) (d : D _⦋0⦌) :
    IsPullback (InfinityCat.KanExtensions.commaProj f d)
      ((SSet.baseChange.complex f (SSet.overVertex.forget d)).ι ≫ fst _ _ ≫
        (Quasicategory.overVertexIso d).hom) f (Export.sliceOverVertexForget d) :=
  (SSet.baseChange.isPullback f (SSet.overVertex.forget d)).of_iso (Iso.refl _) (Iso.refl _)
    (Quasicategory.overVertexIso d) (Iso.refl _) (by simp) (by simp) (by simp)
    (by simp [Quasicategory.overVertexIso_hom_forget])

end Published2.Links.InfinityCat
