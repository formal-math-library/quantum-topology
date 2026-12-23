import Canon.Lemmas.Links3.Proofs.Complex.PotentialForm
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Basic
import Canon.Published3.Complex.FubiniStudyForm

/-!
# The Fubini–Study form on `ℂ^d`

The proof of the Hodge-Riemann relations has its own version of the Fubini–Study form of a function
on `ℂ^d` with values in `ℂ^m`.  It is the two-form `dd^c log ‖v‖²`, without the official factor
`1 / 4 π`.

## Main result

* `Published3.Links.FubiniStudyForm.alternating_fsForm`
-/

open HodgeRiemann

namespace Published3.Links.FubiniStudyForm

open CoordinateForms

/-- **The Fubini–Study form.**  The alternating form with the coefficients of that of the proof is
`4 π` times the official one, for every function. -/
theorem alternating_fsForm {d : ℕ} {m : Type*} [Fintype m] (v : (Fin d → ℂ) → m → ℂ)
    (z : Fin d → ℂ) : alternating 2 (fsForm v z) =
      (4 * Real.pi) • fubiniStudyForm (Fin d → ℂ) (fun y => WithLp.toLp 2 (v y)) z := by
  have h : (fun y => Real.log (sumNormSq (v y))) =
      fun y => Real.log (‖WithLp.toLp 2 (v y)‖ ^ 2) := funext fun y => by
    simp_rw [EuclideanSpace.norm_sq_eq, sumNormSq, Complex.normSq_eq_norm_sq]
  rw [fubiniStudyForm, smul_inv_smul₀ (by positivity), ← h]
  exact PotentialForm.alternating_ddForm _ z

end Published3.Links.FubiniStudyForm
