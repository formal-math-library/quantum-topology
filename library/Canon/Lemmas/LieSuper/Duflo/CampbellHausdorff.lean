import Canon.Lemmas.LieSuper.Duflo.Kirillov

/-!
# The Campbell–Hausdorff formula in the convolution algebra

The product of the convolution exponentials of the two degree-one maps `X`, `Y : S(g × g) → U(g)`
is the convolution exponential of the Campbell–Hausdorff series evaluated at them.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The Campbell–Hausdorff formula for the two degree-one maps `X`, `Y : S(g × g) → U(g)`: the
product of their convolution exponentials is the exponential of the Campbell–Hausdorff series
at `X`, `Y`. -/
theorem cexp_genU_mul_cexp_genU :
    cexp (ab (double g)) (ab_bracket (double g))
        (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0) *
      cexp (ab (double g)) (ab_bracket (double g))
        (evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1) =
      cexp (ab (double g)) (ab_bracket (double g))
        (ev (ab (double g)) (ab_bracket (double g)) (genU g)
          (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))) := by
  rw [← cexp_ev_mul_cexp_ev, ev_gen, ev_gen]

omit [CharZero k] in
/-- The value of the series `x + y` at `X`, `Y`. -/
theorem ev_genU_gen_add_gen :
    ev (ab (double g)) (ab_bracket (double g)) (genU g) (KV.Ass.gen 0 + KV.Ass.gen 1) =
      evGen (ab (double g)) (ab_bracket (double g)) (genU g) 0 +
        evGen (ab (double g)) (ab_bracket (double g)) (genU g) 1 := by
  rw [map_add, ev_gen, ev_gen]

end Duflo

end LieSuper
