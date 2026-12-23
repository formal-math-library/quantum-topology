import Canon.Lemmas.Jacobi.MercedesInjective
import Canon.Published3.Jacobi.ClosedToOpen

/-!
# From closed to open Jacobi diagrams

The map `Jacobi.closedToOpen` cuts the Wilson loop into a line and sets the legs on the line free
by a left inverse of the symmetrization map.  It is the inverse `Published3.Jacobi.closedToOpen` of
the symmetrization map onto the loop.

## Main results

* `lineCut_symmetrizationAt`: the average over the loop, cut open, is the average over the line.
* `closedToOpen_eq`: the two maps from closed to open diagrams are equal.
-/

open Jacobi Jacobi.TangleSpace

namespace Published3.Links

variable (k : Type*) [Field k] [CharZero k]

/-- The symmetrization of an open diagram onto the Wilson loop becomes, when the loop is cut, its
symmetrization onto the line. -/
theorem lineCut_symmetrizationAt [Invertible (2 : k)] (D : TangleDiagram Unit) :
    lineCut k (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun _ ht => absurd rfl ht) (of k _ D)) =
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
        (Or.inl ⟨rfl, rfl⟩) (fun _ ht => absurd rfl ht) (of k _ D) := by
  refine (congrArg (lineCut k) (lift_of _ _ _ _ _ _ D)).trans ?_
  refine Eq.trans ?_ (lift_of _ _ _ _ _ _ D).symm
  rw [map_smul, map_list_sum, List.map_map]
  simp only [Function.comp_def, lineCut_of]

/-- The two maps from closed to open diagrams are equal. -/
theorem closedToOpen_eq :
    _root_.Jacobi.closedToOpen k = (Published3.Jacobi.closedToOpen k).toLinearMap := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (Published3.Jacobi.closedToOpen k).symm.surjective y
  refine Eq.trans ?_ (LinearEquiv.apply_symm_apply _ x).symm
  induction x using induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]
  | hof D =>
    exact (congrArg (pbwLift k () _ _ rfl rfl _ _) (lineCut_symmetrizationAt k D)).trans
      (pbwLift_symmetrizationAt_of rfl rfl _ (fun _ => by simp) D)

end Published3.Links
