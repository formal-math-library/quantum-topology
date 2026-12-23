/-
Classes of rectangles of a multi-diagram are official classes of Whitney polygons on its tori.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedAssociativity
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.Rectangle
import Canon.Lemmas.Links2.WhitneyPolygon.MoveVertices

/-!
# Rectangles of a multi-diagram

For four families of curves of a multi-diagram the proofs use classes of rectangles in the symmetric
product whose sides lie on the tori of these families.  They are the official homotopy classes of
Whitney polygons with four sides for the four tori.

## Main results

* `Published2.Links.WhitneyPolygon.rectClass_eq`: the two sets of classes are equal, for the
  standard positions of the vertices.
* `Published2.Links.WhitneyPolygon.nonempty_rectClass_equiv`: they correspond to one another for all
  other positions.
-/

open FloerAnalysis HeegaardFloer Set

namespace Published2.Links.WhitneyPolygon

/-- The classes of rectangles of the proofs for four subsets of a space are the official homotopy
classes of Whitney polygons with four sides, the vertices having their standard positions. -/
theorem rectangleClass_eq {X : Type*} [TopologicalSpace X] (Ta Tb Tc Td : Set X) (x y z v : X) :
    RectangleClass Ta Tb Tc Td x y z v =
      PolygonClass (rectanglePolygon (l := -1 / 2) (m := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num)) ![Ta, Tb, Tc, Td] ![x, y, z] v := by
  have h : BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v) =
      IsWhitneyPolygon (rectanglePolygon (l := -1 / 2) (m := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num)) ![Ta, Tb, Tc, Td] ![x, y, z] v :=
    funext fun u => propext (boundaryIn_rectangleBoundary_iff _ _ _ u)
  unfold RectangleClass PolygonClass
  rw [h]

variable {n : ℕ} (D : MultiDiagram n) {i j l o : Fin n} (x : D.Generator i j) (y : D.Generator j l)
  (z : D.Generator l o) (v : D.Generator i o)

/-- The classes of rectangles with the vertices `x`, `y`, `z` and `v` that the proofs use for four
families of curves of a multi-diagram are the official homotopy classes of Whitney polygons with
four sides that connect these points, for the tori of the four families.  The vertices of the
polygon have their standard positions on the circle. -/
theorem rectClass_eq :
    D.RectClass x y z v =
      PolygonClass (rectanglePolygon (l := -1 / 2) (m := 1 / 2) (by norm_num) (by norm_num)
        (by norm_num))
        ![torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l),
          torus (range ∘ D.curve o)] ![x.1, y.1, z.1] v.1 :=
  rectangleClass_eq _ _ _ _ _ _ _ _

/-- For any other positions of the four vertices on the circle the official classes of Whitney
polygons correspond to the classes of rectangles of the proofs. -/
theorem nonempty_rectClass_equiv (P : PolygonVertices 3) :
    Nonempty (D.RectClass x y z v ≃ PolygonClass P
      ![torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l),
        torus (range ∘ D.curve o)] ![x.1, y.1, z.1] v.1) := by
  rw [rectClass_eq]
  exact Published2.WhitneyPolygon.nonempty_equiv _ P _ _ _

end Published2.Links.WhitneyPolygon
