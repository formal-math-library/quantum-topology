/-
A series that is not rational.
-/
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.NormNum

/-!
# The exponential series is not a rational ℓ-weight

* `GarsideBaxter.SlTwoModels.exp_not_isRationalLWeight`
-/

namespace GarsideBaxter

namespace SlTwoModels

open QuantumGroup QuantumGroup.QuantumAffine

/-- `exp z` is not rational. -/
theorem exp_not_isRationalLWeight :
    ¬ QuantumAffine.Borel.IsRationalLWeight (fun _ : Fin 1 => PowerSeries.exp ℂ) := by
  intro h
  obtain ⟨P, Q, hQ, hPQ⟩ := (h 0).2
  have hd := congrArg (PowerSeries.derivative ℂ) hPQ
  rw [Derivation.leibniz, PowerSeries.derivative_exp, PowerSeries.derivative_coe,
    PowerSeries.derivative_coe, smul_eq_mul, smul_eq_mul] at hd
  have key : ((P * (Polynomial.derivative Q + Q) : Polynomial ℂ) : PowerSeries ℂ) =
      ((Polynomial.derivative P * Q : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_add, ← hPQ, ← hd]
    ring
  have key' := Polynomial.coe_inj.1 key
  have hQ0 : Q ≠ 0 := fun e => hQ (by simp [e])
  have hP0 : P ≠ 0 := by
    rintro rfl
    have := congrArg PowerSeries.constantCoeff hPQ
    simp at this
    exact hQ this
  have hdeg : (Polynomial.derivative Q + Q).degree = Q.degree :=
    Polynomial.degree_add_eq_right_of_degree_lt (Polynomial.degree_derivative_lt hQ0)
  have h2 := congrArg Polynomial.degree key'
  rw [Polynomial.degree_mul, Polynomial.degree_mul, hdeg] at h2
  have hlt := Polynomial.degree_derivative_lt hP0
  rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_eq_natDegree hQ0] at h2
  rw [Polynomial.degree_eq_natDegree hP0] at hlt
  rcases eq_or_ne (Polynomial.derivative P) 0 with hz | hz
  · simp [hz] at h2
  · rw [Polynomial.degree_eq_natDegree hz] at h2 hlt
    norm_cast at h2 hlt
    omega

end SlTwoModels

end GarsideBaxter
