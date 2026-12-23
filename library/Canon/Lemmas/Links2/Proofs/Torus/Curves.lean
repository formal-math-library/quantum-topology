import Canon.Models.FirstHomology
import Canon.Published2.TorusTwist
import Canon.Skein.Torus

/-!
# Curves and twists of the torus

`FirstHomology.pqCurve p q` runs `p` times along the first factor of the torus and `q` times along
the second, as a path from `(1, 1)` to itself. `Skein.torusSlopeCurve p q h` is the same curve, for
coprime `p` and `q`, as an embedding of the circle. `FirstHomology.dehnT` is the official Dehn twist
`Published2.TorusTwist.twist n` for `n = 1`.

## Main results

* `Published2.Links.TorusCurves.pqCurve_eq_torusSlopeCurve`: the two curves agree, for all coprime
  `p` and `q`.
* `Published2.Links.TorusCurves.range_pqCurve`: the points of the path, for all `p` and `q`.
* `Published2.Links.TorusCurves.dehnT_eq_twist`: the two twists agree.
-/

namespace Published2.Links.TorusCurves

/-- The path at the time `t` is at the point `(z ^ p, z ^ q)`, where `z` has run through the part
`t` of the circle. -/
theorem pqCurve_apply (p q : ℤ) (t : unitInterval) :
    FirstHomology.pqCurve p q t =
      (Circle.exp (2 * Real.pi * t) ^ p, Circle.exp (2 * Real.pi * t) ^ q) := by
  have h (n : ℤ) : FirstHomology.powPath n t = Circle.exp (2 * Real.pi * t) ^ n := by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    exact congrArg Circle.exp (by ring)
  exact Prod.ext (h p) (h q)

/-- For coprime `p` and `q` the path runs once through the official curve of slope `(p, q)`, in its
direction. -/
theorem pqCurve_eq_torusSlopeCurve {p q : ℤ} (h : IsCoprime p q) (t : unitInterval) :
    FirstHomology.pqCurve p q t = Skein.torusSlopeCurve p q h (Circle.exp (2 * Real.pi * t)) :=
  pqCurve_apply p q t

/-- The points of the path are the official points `(z ^ p, z ^ q)`, for all `p` and `q`. -/
theorem range_pqCurve (p q : ℤ) :
    Set.range (FirstHomology.pqCurve p q) = Skein.torusCurve p q := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ⟨_, (pqCurve_apply p q t).symm⟩) ?_
  rintro _ ⟨z, rfl⟩
  have hz : Circle.exp (2 * Real.pi * Int.fract ((z : ℂ).arg / (2 * Real.pi))) = z := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_comm (2 * Real.pi),
      Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_arg]
  exact ⟨⟨_, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by rw [pqCurve_apply, hz]⟩

/-- The Dehn twist is the official one-fold twist of the torus. -/
theorem dehnT_eq_twist : FirstHomology.dehnT = (Published2.TorusTwist.twist 1 : C(_, _)) := by
  ext x : 1
  simp [FirstHomology.dehnT, Torus.monomialMap_apply, Published2.TorusTwist.twist, mul_comm]

end Published2.Links.TorusCurves
