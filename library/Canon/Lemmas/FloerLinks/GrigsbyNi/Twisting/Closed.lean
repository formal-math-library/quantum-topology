/-
The closed strands of a strand family as one lifted link.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.ClosedStrands
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.TwistMap

/-!
# The link of the closed strands

The closed strands through the least slots of the cycles form a link of the thickened annulus with
the points of the family, lifted by the strands run with period `2π`.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.exists_closedLift`: the link.
-/

open Knot Set Braid.ClosedBraid
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {n : ℕ}

/-- **The closed strands form a lifted link with the points of the family.** -/
theorem exists_closedLift (E : StrandFamily n) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (numCycles E.next),
      Seam.IsTubeLift L (fun j t => E.curve 0 (cycleMin E.next j)
        ((Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) / (2 * Real.pi) * t)) ∧
      L.carrier = closureMap '' E.carrier 0 := by
  have hf := existsUnique_sameCycle_cycleMin E.next
  set L := Link.ofContDiff (fun a => closedStrand E (cycleMin E.next a))
    (fun a => contDiff_closedStrand E (cycleMin E.next a))
    (fun a => periodic_closedStrand E (cycleMin E.next a))
    (fun a t => deriv_closedStrand_ne_zero E (cycleMin E.next a) t)
    (fun a b s t h => closedStrand_eq_imp E hf h) with hL
  refine ⟨L, ⟨fun j => (E.contDiff_curve 0 _).comp (contDiff_const.mul contDiff_id),
    fun j t => E.mem_disc _ _ _, fun j t => rfl⟩,
    Subset.antisymm (iUnion_subset fun a => ?_) fun q hq => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact E.mem_image_carrier_iff.2 ⟨_, _, rfl⟩
  · obtain ⟨i, s, rfl⟩ := E.mem_image_carrier_iff.1 hq
    obtain ⟨a, ⟨k, hk⟩, -⟩ := hf i
    refine mem_iUnion.2 ⟨a, ((Function.minimalPeriod E.next (cycleMin E.next a) : ℝ) /
      (2 * Real.pi))⁻¹ * (s + k), ?_⟩
    show E.point 0 (cycleMin E.next a) (_ * (_ * (s + k))) = _
    rw [mul_inv_cancel_left₀ (div_ne_zero
      (Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne') Real.two_pi_pos.ne'),
      E.point_add_int, hk]

end FloerLinks.GrigsbyNi.Twisting
