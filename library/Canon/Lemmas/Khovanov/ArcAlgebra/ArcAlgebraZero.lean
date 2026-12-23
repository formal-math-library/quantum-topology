/-
The arc algebra on no points.
-/
import Canon.Khovanov.ArcAlgebra.Algebra
import Canon.Lemmas.Khovanov.ArcAlgebra.LinkTangleStates

/-!
# The arc algebra on no points

`H⁰` has a single basis vector, the unit, so it is the ring of integers, all in degree zero.

## Main results

* `KhovanovArc.arcAlgebraZeroEquiv`: `H⁰` is the ring of integers.
* `KhovanovArc.mem_grading_zero_zero`: all of it has degree zero.
-/

open TangleB

namespace KhovanovArc

/-- The unit of `H⁰` is one at the single generator. -/
theorem unitVector_zero_generator : unitVector 0 generatorVerticalZero = 1 :=
  if_pos ⟨rfl, fun _ => rfl⟩

/-- An element of `H⁰` is its value at the generator times the unit. -/
theorem eq_zsmul_one (x : ArcAlgebra 0) : x = x generatorVerticalZero • (1 : ArcAlgebra 0) := by
  funext v
  obtain rfl := eq_generatorVerticalZero v
  exact ((congrArg (x generatorVerticalZero * ·) unitVector_zero_generator).trans (mul_one _)).symm

/-- The arc algebra on no points is the ring of integers. -/
noncomputable def arcAlgebraZeroEquiv : ArcAlgebra 0 ≃+* ℤ :=
  RingEquiv.symm <| RingEquiv.ofBijective (Int.castRingHom (ArcAlgebra 0))
    ⟨fun a b h => by
      have h' : (a • (1 : ArcAlgebra 0)) generatorVerticalZero =
          (b • (1 : ArcAlgebra 0)) generatorVerticalZero := by
        rw [zsmul_one, zsmul_one]
        exact congrFun h _
      exact (mul_one a).symm.trans
        (((congrArg (a * ·) unitVector_zero_generator).symm.trans h').trans
        ((congrArg (b * ·) unitVector_zero_generator).trans (mul_one b))),
      fun x => ⟨x generatorVerticalZero,
        ((zsmul_one (x generatorVerticalZero)).symm.trans (eq_zsmul_one x).symm)⟩⟩

/-- All of `H⁰` has degree zero. -/
theorem mem_grading_zero_zero (x : ArcAlgebra 0) : x ∈ ArcAlgebra.grading 0 0 := fun v _ => by
  rw [eq_generatorVerticalZero v]
  exact degree_generatorVerticalZero

end KhovanovArc
