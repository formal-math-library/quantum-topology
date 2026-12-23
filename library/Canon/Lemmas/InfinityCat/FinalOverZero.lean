import Canon.Lemmas.InfinityCat.SectionKan.LowStart
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples

/-!
# Objects over the pointed set without other points

In a symmetric monoidal infinity-category the objects over the pointed set without other points
are final over the pointed sets, and so all edges into them are coCartesian.

## Main results

* `InfinityCat.IsSymmetricMonoidal.isFinalOver_of_app_eq_zero`
* `InfinityCat.IsSymmetricMonoidal.isCoCartesianEdge_of_target_zero`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat.IsSymmetricMonoidal

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q)
include hq

/-- The objects over the pointed set without other points are final over the pointed sets. -/
theorem isFinalOver_of_app_eq_zero {x : V _⦋0⦌} (hx : q.app _ x = NFin.pt 0) : IsFinalOver q x :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  hq.isCoCartesianFibration.isFinalOver_of_extensions
    (Operators.exists_extension_fibre_zero ⟨V, q, hq⟩) x hx

/-- The edges into objects over the pointed set without other points are coCartesian. -/
theorem isCoCartesianEdge_of_target_zero {e : V _⦋1⦌} (he : q.app _ (V.δ 0 e) = NFin.pt 0) :
    IsCoCartesianEdge q e :=
  hq.isCoCartesianFibration.isCoCartesianEdge_of_isFinalOver fun _ hx =>
    hq.isFinalOver_of_app_eq_zero (hx.trans he)

end InfinityCat.IsSymmetricMonoidal
