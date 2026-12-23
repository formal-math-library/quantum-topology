import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# CoCartesian sections and locally coCartesian edges

For a coCartesian fibration an edge is coCartesian exactly when it is coCartesian in the base
change of the fibration along its own image, that is, locally coCartesian.  So the coCartesian
sections of a coCartesian fibration are also the sections that send every edge to a locally
coCartesian edge.

## Main results

* `InfinityCat.isCoCartesianEdge_iff_isLocallyCoCartesianEdge`.
* `InfinityCat.isCoCartesianSection_iff_locally`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace InfinityCat

variable {X B K : SSet.{u}} {q : X ⟶ B}

/-- For a coCartesian fibration the coCartesian edges are the locally coCartesian ones. -/
theorem isCoCartesianEdge_iff_isLocallyCoCartesianEdge (hq : IsCoCartesianFibration q)
    (e : X _⦋1⦌) : IsCoCartesianEdge q e ↔ IsLocallyCoCartesianEdge q e := by
  have h := Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
    (IsPullback.of_hasPullback q (SSet.yonedaEquiv.symm (q.app _ e))) (edgeOverImage q e)
  rwa [show (pullback.fst q (SSet.yonedaEquiv.symm (q.app _ e))).app _ (edgeOverImage q e) = e
    from by rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_fst,
      Equiv.apply_symm_apply]] at h

/-- A map is a coCartesian section of a coCartesian fibration exactly when it lies over the given
map and sends every edge to an edge that is coCartesian in the base change along its image. -/
theorem isCoCartesianSection_iff_locally (hq : IsCoCartesianFibration q) (f : K ⟶ B)
    (s : K ⟶ X) : IsCoCartesianSection q f s ↔
      s ≫ q = f ∧ ∀ e : K _⦋1⦌, IsLocallyCoCartesianEdge q (s.app _ e) :=
  and_congr_right' (forall_congr' fun _ =>
    isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _)

end InfinityCat
