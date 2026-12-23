/-
The symmetrization to the circle of a knot of the proofs, and the official symmetrization.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.PairedValue

/-!
# The symmetrization to the circle of a knot

`SkeinStructure.LoopExpansion.knotSymmetrization k` places the legs of an open diagram on the circle
with the number `0`. The official `Jacobi.symmetrizationAt`, at the only site of an open diagram,
places them on a circle without a number. They agree up to the name of the circle.

## Main statements

* `Published2.Links.Jacobi.circleEquiv k`: diagrams on the circle with the number `0` are the
  closed diagrams.
* `Published2.Links.Jacobi.knotSymmetrization_eq_symmetrizationAt`: the symmetrizations agree.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram SkeinStructure.LoopExpansion

namespace Published2.Links.Jacobi

/-- The only circle as the numbered circle. -/
private theorem isColouredJoining_numbered :
    IsColouredJoining (fun _ : Unit => SiteKind.circle) (allCircles (Fin 1)) fun _ => [()] :=
  ⟨⟨fun _ => List.nodup_singleton _, fun s s' h => absurd (Subsingleton.elim s s') h,
    fun _ => ⟨0, List.mem_singleton.mpr rfl⟩⟩,
    fun _ => Or.inl ⟨(), rfl, rfl, fun e => by cases e⟩⟩

/-- Diagrams on the circle with the number `0` are closed diagrams: the number of the circle is
forgotten, and the legs keep their places on it. -/
def circleEquiv (k : Type*) [CommRing k] : TangleSpace k (allCircles (Fin 1)) ≃ₗ[k] ClosedSpace k :=
  .ofLinearMap (knotCircle k) (joinColours k isColouredJoining_numbered)
    (TangleSpace.hom_ext fun D => by
      rw [LinearMap.comp_apply, joinColours_of, knotCircle, joinColours_of]
      refine congrArg (of k _) (mk_legs_congr _ (funext fun t => ?_) ..)
      exact (List.flatMap_singleton ..).trans (List.flatMap_singleton ..))
    (TangleSpace.hom_ext fun D => by
      rw [LinearMap.comp_apply, knotCircle, joinColours_of, joinColours_of]
      refine congrArg (of k _) (mk_legs_congr _ (funext fun t => ?_) ..)
      rw [Subsingleton.elim t 0]
      exact (List.flatMap_singleton ..).trans (List.flatMap_singleton ..))

/-- The class of a diagram goes to the class of the same diagram, with its legs at the only site. -/
theorem circleEquiv_of (k : Type*) [CommRing k] (D : TangleDiagram (Fin 1)) :
    circleEquiv k (of k _ D) =
      of k _ (D.join (fun _ => [0]) isColouredJoining_knotCircle.toIsCutting) :=
  joinColours_of k isColouredJoining_knotCircle D

/-- **The symmetrizations agree.** The symmetrization to the circle of a knot is the official
symmetrization at the only site of an open diagram, to a circle. -/
theorem knotSymmetrization_eq_symmetrizationAt {k : Type*} [Field k] [CharZero k]
    (f : OpenSpace k) :
    circleEquiv k (knotSymmetrization k f) =
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun _ h => absurd rfl h) f :=
  knotCircle_knotSymmetrization f

end Published2.Links.Jacobi
