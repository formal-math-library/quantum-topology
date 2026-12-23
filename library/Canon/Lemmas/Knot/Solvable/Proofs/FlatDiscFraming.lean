/-
The tube at the boundary of a thickened disc in the 4-ball is zero-framed.
-/
import Canon.Lemmas.Knot.DiscTubeFraming

/-!
# The framing of a tube that bounds a thickened disc

A tube of a knot in the 3-sphere that extends over a thickened disc in the 4-ball is zero-framed: it
is a twist of a zero-framed tube, and the disc makes the number of turns zero.

## Main results

* `Knot.Tube.isZeroFramed_of_discTube`
-/

open Set Metric
open scoped Manifold

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A tube that extends over a thickened disc in the 4-ball is zero-framed.** -/
theorem isZeroFramed_of_discTube (T : Tube K) (D : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) {ε : ℝ}
    (hε : 0 < ε) (hc : ContinuousOn D (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε))
    (hinj : InjOn D (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε))
    (hin : ∀ z w, ‖z‖ < 1 → ‖w‖ ≤ ε → ‖D (z, w)‖ < 1)
    (hT : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ε → D ((Circle.exp t : ℂ), w) =
      (T 0 (t, w) : EuclideanSpace ℝ (Fin 4))) : T.IsZeroFramed := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨k, hk⟩ := T.exists_twist_abelianization_parallel_eq_one
  have hk0 := (T.twist k).eq_zero_of_twisted_discTube
    (((T.twist k).abelianization_parallel_eq_one_iff 0 _ fun _ => rfl).1
      (hk 0 _ ((T.twist k).parallelLoop 0) fun _ => rfl)) (-k 0) D hε hc hinj hin fun t w hw => by
        rw [hT t w hw, twist_apply, ← mul_assoc, Circle.coe_exp, ← Complex.exp_add]
        push_cast
        ring_nf
        simp
  refine Fin.forall_fin_one.2 (hk 0 _ (T.parallelLoop 0) fun s => ?_)
  rw [twist_apply, neg_eq_zero.1 hk0]
  simp [parallelLoop]

end Knot.Tube
