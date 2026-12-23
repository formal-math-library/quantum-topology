import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# A map is equivalent to itself over an inner fibration

## Main results

* `DerivedGeometry.PointDModules.areNaturallyEquivalentOver_self`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry.PointDModules

/-- A map is equivalent to itself over an inner fibration. -/
theorem areNaturallyEquivalentOver_self {C D S : SSet.{u + 1}} (q : D ⟶ S) [InnerFibration q]
    (F : C ⟶ D) : AreNaturallyEquivalentOver q F F :=
  areNaturallyEquivalentOver_of_transformation (fst C Δ[1] ≫ F) (by rw [ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc]) (Category.assoc _ _ _) fun k =>
      isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ k))
        (component_fst_comp F k).symm (InfinityCat.isInvertibleEdge_id _)

end DerivedGeometry.PointDModules
