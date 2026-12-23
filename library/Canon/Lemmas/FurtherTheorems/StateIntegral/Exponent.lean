/-
The exponents in the q-difference equations of a state integral.
-/
import Canon.FurtherTheorems.StateIntegral

/-!
# The exponents in the q-difference equations of a state integral

## Main result

* `FurtherTheorems.StateIntegral.mem_solutions`: the equations with the exponents as quotients.
-/

open scoped Matrix

namespace FurtherTheorems.StateIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {K : Type*} [Field K]
  {q : K}

/-- The q-difference equations, with the exponents as quotients. -/
theorem mem_solutions {y : (ι → ℤ) → K} :
    y ∈ solutions D q ↔ ∀ u l : ι → ℤ, shiftOperator (shiftFactors q (u ᵥ* D.B)) y l =
      (-1) ^ (u ⬝ᵥ D.ν) *
        q ^ ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B)) / 2 + l ⬝ᵥ (u ᵥ* D.B)) *
          shiftOperator (shiftFactors q (-(u ᵥ* D.B))) y (l + u ᵥ* D.A) := by
  refine forall_congr' fun u => ⟨?_, fun h => ?_⟩
  · rintro ⟨e, he, h⟩
    rwa [← he, Int.mul_ediv_cancel_left _ two_ne_zero]
  · obtain ⟨e, he⟩ := D.two_dvd_exponent u
    rw [he, Int.mul_ediv_cancel_left _ two_ne_zero] at h
    exact ⟨e, he.symm, h⟩

end FurtherTheorems.StateIntegral
