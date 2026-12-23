import Canon.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.TetrahedronVolume

/-!
# The volume of the regular ideal tetrahedron

* `Hyperbolic.one_lt_v3`: the volume `v₃` is larger than `1`.
-/

open scoped Real

/-- The volume `v₃ = 3 Λ(π/3)` of the regular ideal tetrahedron is larger than `1`. -/
theorem Hyperbolic.one_lt_v3 : 1 < Hyperbolic.v3 := by
  have h : UpperHalfSpace.hyperbolicVolume v3.regularIdealTetrahedron =
      ENNReal.ofReal (3 * lobachevsky (π / 3)) := TetrahedronAux.volume_tetrahedron
  have hb := three_mul_lobachevsky_pi_div_three_bounds.1
  rw [v3, h, ENNReal.toReal_ofReal (by linarith)]
  linarith
