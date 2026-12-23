/-
The thin ring of a cable of a framed knot.
-/
import Canon.Lemmas.Links3.Knot.ThinRing
import Canon.Lemmas.Links3.Knot.TurnedFraming

/-!
# The thin ring of a cable

The `(p, q)`-cable of a framed knot runs `|p|` times along the knot, in the direction given by the
sign of `p`, and is displaced by the vector of the framing, which turns `q` times about the knot
meanwhile.  This displacement keeps the laps apart, so it makes a thin ring.

## Main definition

* `Published3.Links.CableRing.cableRing`: the thin ring of a framed knot and two coprime integers.
-/

noncomputable section

open Jacobi.ThinRing Real Set
open scoped Manifold ContDiff

namespace Published3.Links.CableRing

open TurnedFraming

/-- The sign of an integer times its absolute value. -/
theorem sign_mul_natAbs (p : ℤ) (x : ℝ) : p.sign * (p.natAbs * x) = p * x := by
  have h := congrArg (Int.cast (R := ℝ)) (Int.sign_mul_natAbs p)
  rw [Int.cast_mul, Int.cast_natCast] at h
  rw [← mul_assoc, h]

/-- The square of the sign of an integer. -/
theorem sign_mul_sign {p : ℤ} (hp : p ≠ 0) : (p.sign : ℝ) * p.sign = 1 := by
  rcases Int.lt_or_gt_of_ne hp with h | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · simp [Int.sign_eq_one_of_pos h]

variable (K : Knot.FramedLink Space 1) {p q : ℤ} (hp : p ≠ 0) (hpq : IsCoprime p q)

/-- The thin ring of the `(p, q)`-cables of a framed knot: `|p|` laps of the knot, in the direction
given by the sign of `p`, displaced by the framing, which is turned `q` times about the knot. -/
def cableRing : RingData where
  base t := K.toFun 0 (p.sign * t)
  laps := p.natAbs
  shift θ := turnedFraming K (q * θ) (p * θ)
  laps_pos := Int.natAbs_pos.2 hp
  base_smooth := (K.toLink.contDiff 0).comp (contDiff_const.mul contDiff_id)
  base_periodic t := by
    simp only [mul_add]
    exact (K.toLink.periodic 0).int_mul _ _
  base_immersed t := by
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (left_ne_zero_of_mul_eq_one (sign_mul_sign hp)) (K.toLink.deriv_ne_zero 0 _)
  base_injective s t h := by
    obtain ⟨-, k, hk⟩ := K.toLink.injective h
    refine ⟨p.sign * k, ?_⟩
    push_cast
    linear_combination (-(s - t)) * sign_mul_sign hp + p.sign * hk
  shift_smooth := contDiff_turnedFraming K
  shift_periodic := periodic_turnedFraming K
  shift_apart θ j hj c := by
    have hn : (p.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hp)
    rw [deriv_comp_mul_left, sign_mul_natAbs, smul_smul]
    refine turnedFraming_sub_ne K hpq ?_ (fun ⟨k, hk⟩ => hj ⟨k, Int.cast_injective (α := ℝ) ?_⟩) _
    · rw [mul_add, ← sign_mul_natAbs p (j * _),
        show (p.sign : ℝ) * (p.natAbs * (j * (2 * π / p.natAbs))) = (p.sign * j : ℤ) * (2 * π) by
          push_cast
          field_simp]
      exact (K.toLink.periodic 0).int_mul _ _
    · rw [add_sub_cancel_left, ← mul_div_assoc, div_eq_iff hn] at hk
      rw [Int.cast_mul, Int.cast_natCast]
      exact mul_right_cancel₀ two_pi_pos.ne' (by linear_combination hk)

/-- The curves of the thin ring. -/
theorem ringCurve_cableRing (ε θ : ℝ) : ringCurve (cableRing K hp hpq) ε θ =
    K.toFun 0 (p * θ) + ε • turnedFraming K (q * θ) (p * θ) :=
  congrArg (K.toFun 0 · + _) (sign_mul_natAbs p θ)

end Published3.Links.CableRing
