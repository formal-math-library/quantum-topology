import Canon.LanglandsStatement.Hecke.Local
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve

/-!
# A rational point of the projective line

## Main results

* `LanglandsStatement.GrassmannianPoint.nonempty_hom_projectiveLine`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement.GrassmannianPoint

/-- The projective line over an algebraically closed field has a rational point. -/
theorem nonempty_hom_projectiveLine (k : Type u) [Field k] [IsAlgClosed k] :
    Nonempty (testScheme (CommAlgCat.of k k) ⟶ projectiveLine k) := by
  obtain ⟨y, hy⟩ := projectiveLine.nonempty_closedPoints k
  exact ⟨Over.homMk (pointOfClosedPoint (projectiveLine k).hom y hy)
    ((pointOfClosedPoint_comp _ _ _).trans (Spec.map_id _).symm)⟩

end LanglandsStatement.GrassmannianPoint
