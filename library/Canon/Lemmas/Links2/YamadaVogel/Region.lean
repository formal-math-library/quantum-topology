/-
Incoherent Seifert circles at the boundary of one region.
-/
import Canon.Lemmas.Links2.SeifertCircle.Sides

/-!
# Incoherent Seifert circles at the boundary of one region

Two Seifert circles with edges on the boundary of one region of a link diagram are incoherent
exactly if these edges run the same way around the region.

## Main results

* `Published2.YamadaVogel.isIncoherent_iff_of_sameCycle`
-/

open Diagram

namespace Published2.YamadaVogel

/-- Let `a` and `b` be darts with one region on the right, on different Seifert circles.  The
circles are incoherent exactly if both strands leave their crossings at `a` and `b` or both arrive
there. -/
theorem isIncoherent_iff_of_sameCycle {D : PD} {o : D.Orientation} {a b : D.Dart}
    (h : SeifertCircle.through D o a ≠ SeifertCircle.through D o b)
    (hab : D.nextCorner.SameCycle a b) :
    SeifertCircle.IsIncoherent D o (SeifertCircle.through D o a) (SeifertCircle.through D o b) ↔
      o.out a = o.out b :=
  SeifertCircle.isIncoherent_iff_of_walk h rfl rfl (Equiv.Perm.SameCycle.rel_of_forall_rel_apply
    ⟨.refl, .symm _ _, .trans _ _ _⟩ (fun _ => .rel _ _ (Or.inl rfl)) hab)

end Published2.YamadaVogel
