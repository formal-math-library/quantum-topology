/-
Holomorphic multiples of a vector on the closed half plane.
-/
import Canon.KnotContact.CauchyRiemann
import Canon.Lemmas.KnotContact.StripMap

/-!
# Holomorphic sections

A holomorphic multiple of a constant vector solves the equation without a term of order zero.

## Main results

* `KnotContact.dbarOperator_indicator`
-/

open Complex

noncomputable section

namespace KnotContact

/-- A holomorphic multiple of a vector solves the Cauchy–Riemann equation on the half plane. -/
theorem dbarOperator_indicator {h : ℂ → ℂ} (hh : ∀ z ∈ upperHalf, DifferentiableAt ℂ h z) (v : Vec)
    {B : ℂ → Vec →L[ℝ] Vec} (hB : ∀ z, B z = 0) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (upperHalf.indicator fun z => h z • v) = 0 := by
  funext z
  rw [dbarOperator]
  split_ifs with hz
  · have hz' : z ∈ upperHalf := hz.1
    have h1 := ((((hh z hz').hasDerivAt.smul_const v).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt (s := upperHalf)).congr (fun w hw => Set.indicator_of_mem hw _)
        (Set.indicator_of_mem hz' fun z => h z • v)
    rw [h1.fderivWithin (uniqueDiffWithinAt_upper hz'), hB]
    simp [smul_smul, ← mul_assoc]
  · rfl

end KnotContact

end
