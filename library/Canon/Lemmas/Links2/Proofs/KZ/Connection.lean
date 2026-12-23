/-
The connection of the Knizhnik–Zamolodchikov equations in the two parts of the library.
-/
import Canon.Bridge.Proofs.KZ.Operator
import Canon.Published2.KZ.Connection

/-!
# The connection form along a path

The proofs on the monodromy use the operator by which the connection of the
Knizhnik–Zamolodchikov equations acts at a time of a path of `n` distinct points.  It is the value
of the official connection form, without the factor `ħ / 2πi`, at the velocity of the path, and
straight paths give all values of the form.

## Main results

* `Published2.Links.KZConnection.connection_eq_connectionForm`: the operator of the proofs at a time
  at which the path is differentiable.
* `Published2.Links.KZConnection.connectionForm_eq_connection`: the form as such an operator.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
open Set

noncomputable section

namespace Published2.Links.KZConnection

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

/-- **The connection along a path is the connection form at its velocity.**  For a path `z` in the
space of `n` distinct complex numbers that is differentiable at the time `s` in `[0, 1]`, the
operator of the proofs at `s` is the official connection form for `ħ = 2πi` at the point `z s` and
the derivative of `z` at `s`. -/
theorem connection_eq_connectionForm (t : g ⊗[ℂ] g) {z : ℝ → Fin n → ℂ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hz : DifferentiableWithinAt ℝ z (Icc 0 1) s)
    (h : z s ∈ KnizhnikZamolodchikov.configurationSpace n) :
    Canon.FiniteType.KZ.connection V t z s =
      Published2.KZ.connectionForm V (2 * Real.pi * Complex.I) t ⟨z s, h⟩
        (derivWithin z (Icc 0 1) s) := by
  have hd := hasDerivWithinAt_pi.1 hz.hasDerivWithinAt
  rw [Published2.KZ.connectionForm, div_self (by simp [Real.pi_ne_zero]), one_smul,
    Canon.FiniteType.KZ.connection, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.smulRight_apply, Published2.KZ.pairOperator, Bridge.KZ.leg_eq_pairMap t p.2.ne,
    ((hd p.1.1).fun_sub (hd p.1.2)).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  simp [KnizhnikZamolodchikov.oneForm, div_eq_inv_mul]

/-- The value of the official connection form for `ħ = 2πi` at a point `z` and a vector `v` is the
operator of the proofs at the time `0` of the straight path that leaves `z` with velocity `v`. -/
theorem connectionForm_eq_connection (t : g ⊗[ℂ] g)
    (z : KnizhnikZamolodchikov.configurationSpace n) (v : Fin n → ℂ) :
    Published2.KZ.connectionForm V (2 * Real.pi * Complex.I) t z v =
      Canon.FiniteType.KZ.connection V t (fun s : ℝ => z.1 + s • v) 0 := by
  have hs : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd : HasDerivWithinAt (fun s : ℝ => z.1 + s • v) v (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z.1).hasDerivWithinAt
  have hz : z.1 + (0 : ℝ) • v = z.1 := by rw [zero_smul, add_zero]
  rw [connection_eq_connectionForm t hs hd.differentiableWithinAt (hz.symm ▸ z.2),
    hd.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 hs)]
  exact congrArg (fun y => Published2.KZ.connectionForm V _ t y v) (Subtype.ext hz.symm)

end Published2.Links.KZConnection

end
