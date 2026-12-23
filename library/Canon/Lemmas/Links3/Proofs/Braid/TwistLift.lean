import Canon.Lemmas.Braid.Homological.Conf.RayExchange
import Canon.Published3.Braid.LawrenceCover

/-!
# Lifts of half twists to Lawrence's covering space

The computation of the homological representations of the braid groups uses self-maps of the
covering space of configurations that lift a half twist and fix some point above boundary points.
They are the official lifts of the half twist, for all choices of the fixed point.

## Main results

* `Published3.Links.TwistLift.isTwistLift_iff`
-/

namespace Published3.Links.TwistLift

open Braid Braid.Config

/-- **The lifts of a half twist** are the official lifts, one for each fixed point. -/
theorem isTwistLift_iff {n m : ℕ} (i : Fin (n - 1))
    (F : C(LawrenceCover (standardPunctures n) m, LawrenceCover (standardPunctures n) m)) :
    IsTwistLift i F ↔ ∃ c : LawrenceCover.BasePoint (standardPunctures n) m,
      ⇑F = LawrenceCover.lift c (halfTwist n i) := by
  constructor
  · rintro ⟨hp, hd, x, w, hw, hx, hF⟩
    exact ⟨⟨x, w, hw, hx⟩, LawrenceCover.IsLift.eq ⟨F.continuous, hp, hd, hF⟩⟩
  · rintro ⟨c, hc⟩
    have h := LawrenceCover.isLift_liftFun c (halfTwist n i)
    rw [show LawrenceCover.liftFun c (halfTwist n i) = F from hc.symm] at h
    obtain ⟨w, hw, hx⟩ := c.2
    exact ⟨h.2.1, h.2.2.1, c.1, w, hw, hx, h.2.2.2⟩

end Published3.Links.TwistLift
