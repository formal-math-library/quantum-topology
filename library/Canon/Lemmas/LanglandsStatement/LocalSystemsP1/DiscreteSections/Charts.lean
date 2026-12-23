/-
The two charts of the projective line and their overlap as classes of points of the line.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Overlap
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.ChartValues
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.DeRhamPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.PointsFunctor

/-!
# The points of the charts

The coordinate of the affine line and that of the overlap of the two charts identify their points
over reduced algebras with all elements and with the units, and on the overlap the second
coordinate is the inverse of the first.

## Main results

* `LanglandsStatement.ProjectiveLine.isReducedCoordinate_chartLine`
* `LanglandsStatement.ProjectiveLine.isReducedCoordinate_overlap`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable (k : Type u) [Field k]

/-- The coordinate of a point of the overlap in the first chart. -/
def overlapCoordinateAt (R : CommAlgCat.{u} k)
    (p : (pointsFunctorOf k (pullback (chartIncl k 0) (chartIncl k 1))).obj R) : R :=
  chartCoordinateAt ((show (algSpec (CommRingCat.of k)).obj (op R) ⟶
    pullback (chartIncl k 0) (chartIncl k 1) from p) ≫ pullback.fst _ _)

/-- **The affine line.** -/
theorem isReducedCoordinate_chartLine :
    IsReducedCoordinate (finitePoints k) (pointsFunctorOf k (chartLine k))
      (fun _ ↦ chartCoordinateAt) where
  map f p := chartCoordinateAt_map f p
  injective R := (chartCoordinateEquiv R).injective
  finiteType h := h
  mem_iff _ hz := iff_of_true hz ⟨chartPointOf _, chartCoordinateAt_chartPointOf _⟩

/-- **The overlap.** -/
theorem isReducedCoordinate_overlap :
    IsReducedCoordinate (puncturedFinitePoints (k := k))
      (pointsFunctorOf k (pullback (chartIncl k 0) (chartIncl k 1)))
      (overlapCoordinateAt k) where
  map f p := (congrArg chartCoordinateAt (Category.assoc _ _ _)).trans
    (chartCoordinateAt_map f _)
  injective R p p' h := by
    refine (existsUnique_overlapPoint (x := overlapCoordinateAt k R p) ?_).unique rfl h.symm
    exact isUnit_chartCoordinateAt _ _
      (by rw [Category.assoc, Category.assoc, pullback.condition])
  finiteType h := h.1
  mem_iff z hz := by
    refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ ⟨hz, ?_⟩⟩
    · obtain ⟨p, hp, -⟩ := existsUnique_overlapPoint (k := k)
        (R := (CommAlgCat.nilradicalReduction k).obj z.alg) (x := reducedPt z)
        (h.2.map (Ideal.Quotient.mk (nilradical z.alg)))
      exact ⟨p, hp⟩
    · have hu : IsUnit (reducedPt z) := hp ▸ isUnit_chartCoordinateAt _ _
        (by rw [Category.assoc, Category.assoc, pullback.condition])
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
      have hn : IsNilpotent (z.pt * b - 1) := by
        rw [← mem_nilradical, ← Ideal.Quotient.eq]
        exact hv
      have hu' : IsUnit (z.pt * b) := by
        have := hn.isUnit_add_one
        rwa [sub_add_cancel] at this
      exact isUnit_of_mul_isUnit_left hu'

end LanglandsStatement.ProjectiveLine

end
