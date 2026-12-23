/-
The open hollow ball by the functions that cut it out.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowModel
import Canon.Published2.DottedLink.HollowBall

/-!
# The open hollow ball

`Published2.DottedLink.openHollowBall` is the interior of the 4-ball without neighbourhoods of flat
discs.  `HandleCalculus.HollowModel.openHollow` is given by strict inequalities, one for the sphere
and one for each disc.  The two agree for every radius that is not zero; for the radius zero the
inequalities take away the discs, and the interior does not.

## Main results

* `Published2.Links.DottedLink.openHollow_eq`: the two agree.
* `Published2.Links.DottedLink.openHollow_zero`: the radius zero.
-/

open Metric Set

namespace Published2.Links.DottedLink

open HandleCalculus.HollowModel
open Kirby (secondCoord)

/-- **The open hollow ball** of finitely many discs is where the functions of the sphere and of the
discs are negative.  These functions see only the square of the radius. -/
theorem openHollow_eq {k : ℕ} (c : Fin k → ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    openHollow c ε = DottedLink.openHollowBall (range c) |ε| := by
  have hε' := abs_pos.2 hε
  have hs : openHollow c ε = openHollow c |ε| := by
    simp only [openHollow, Option.forall, hollowFun, sq_abs]
  rw [hs]
  have hw : IsOpenMap secondCoord := by
    rw [← show ⇑wMap = secondCoord from funext wMap_apply]
    exact wMap.isOpenMap fun w => ⟨!₂[0, 0, w.re, w.im], by rw [wMap_apply]; rfl⟩
  refine (interior_maximal (fun p hp => (mem_hollowBall_iff hε').2 fun a => (hp a).le)
    isOpen_openHollow).antisymm fun p hp => Option.forall.2 ⟨?_, fun i => ?_⟩
  · have h := Kirby.interior_hollowBall_subset_ball _ _ hp
    rw [mem_ball_zero_iff] at h
    exact sub_neg.2 ((sq_lt_one_iff₀ (norm_nonneg p)).2 h)
  · have h : p ∈ interior (secondCoord ⁻¹' (ball (c i) |ε|)ᶜ) :=
      interior_mono (fun q hq => by simpa [dist_eq_norm] using hq.2 _ ⟨i, rfl⟩) hp
    rw [← hw.preimage_interior_eq_interior_preimage Kirby.continuous_secondCoord, interior_compl,
      closure_ball _ hε'.ne'] at h
    have h' : |ε| < ‖secondCoord p - c i‖ := by simpa [dist_eq_norm] using h
    exact sub_neg.2 (pow_lt_pow_left₀ h' hε'.le two_ne_zero)

/-- **The radius zero.** There the inequalities give the open hollow ball without the discs
themselves. -/
theorem openHollow_zero {k : ℕ} (c : Fin k → ℂ) :
    openHollow c 0 = DottedLink.openHollowBall (range c) 0 \ secondCoord ⁻¹' range c := by
  have h : Kirby.hollowBall (range c) 0 = closedBall 0 1 := by
    ext p
    simp [Kirby.hollowBall]
  ext p
  rw [DottedLink.openHollowBall, h, interior_closedBall _ one_ne_zero]
  simp [openHollow, Option.forall, hollowFun, sq_pos_iff, sub_eq_zero, eq_comm]

end Published2.Links.DottedLink
