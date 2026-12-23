/-
The contraction of a third exterior power by an alternating form is the only linear map with its
values on products of vectors.
-/
import Canon.LinearAlgebra.TripleContraction
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The contraction of a third exterior power by an alternating form

* `exteriorPower.eq_tripleContraction_iff`: the contraction is the only linear map that sends
  `a ∧ b ∧ c` to `2((a·b) c + (b·c) a + (c·a) b)`.
-/

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The contraction by an alternating form** is the only linear map from the third exterior power
that sends `a ∧ b ∧ c` to `2((a·b) c + (b·c) a + (c·a) b)`. -/
theorem eq_tripleContraction_iff {Q : LinearMap.BilinForm R M} (hQ : Q.IsAlt)
    (f : ⋀[R]^3 M →ₗ[R] M) :
    f = tripleContraction Q ↔ ∀ a b c : M, f (ιMulti R 3 ![a, b, c]) =
      (2 : R) • (Q a b • c + Q b c • a + Q c a • b) := by
  have hswap (x y : M) : Q x y - Q y x = 2 * Q x y := by
    rw [← hQ.neg_eq x y]
    ring
  have hval (v : Fin 3 → M) : tripleContraction Q (ιMulti R 3 v) =
      (2 : R) • (Q (v 0) (v 1) • v 2 + Q (v 1) (v 2) • v 0 + Q (v 2) (v 0) • v 1) := by
    rw [tripleContraction, alternatingMapLinearEquiv_apply_ιMulti]
    simp only [tripleContractionMap, AlternatingMap.coe_mk, MultilinearMap.coe_mk, hswap, mul_smul,
      smul_add]
  refine ⟨?_, fun h => linearMap_ext (AlternatingMap.ext fun v => ?_)⟩
  · rintro rfl a b c
    exact hval _
  · have hv : v = ![v 0, v 1, v 2] := by
      ext i
      fin_cases i <;> rfl
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hval, ← h, ← hv]

end exteriorPower
