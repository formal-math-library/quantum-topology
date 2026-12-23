/-
The formal Gaussian integral over the components of a framed Hopf chain in closed form.
-/
import Canon.Lemmas.Aarhus.ThetaExp
import Canon.Lemmas.Jacobi.GaussianParts.Perturbation
import Canon.Lemmas.Jacobi.WheelsPairing.Lens
import Canon.Lemmas.Jacobi.WheelsPairing.Product
import Canon.Published2.HopfChain

/-!
# The integral of surgery on a Hopf chain in closed form

The integrand of surgery on a framed Hopf chain has wheels at the two ends of the chain only. So its
formal Gaussian integral depends on the four corners of the inverse of the linking matrix alone.

## Main result

* `Published2.HopfChain.gaussianIntegral_integrand`: the integral in closed form.
* `Published2.HopfChain.gaussianIntegral_unknot`, `Published2.HopfChain.gaussianIntegral_hopfLink`:
  the integral for one and for two components.
-/

namespace Published2.HopfChain

open Jacobi Jacobi.GaussianParts Aarhus

/-- The linking matrix is symmetric. -/
theorem isSymm_linkingMatrix {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R) :
    (linkingMatrix a).IsSymm := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [linkingMatrix]
  · simp [linkingMatrix, h, h.symm, or_comm]

/-- **The integral over a Hopf chain.**  With `l` the inverse of the linking matrix it is
`exp (-(l 0 0 + l m m) θ / 48) ⟨Ω_x, Ω_(l 0 m x)⟩`. -/
theorem gaussianIntegral_integrand {m : ℕ} (a : Fin (m + 1) → ℂ) :
    gaussianIntegral (linkingMatrix a) (integrand a) =
      thetaExp (-((linkingMatrix a)⁻¹ 0 0 + (linkingMatrix a)⁻¹ (Fin.last m) (Fin.last m)) / 48) *
        wheelsPairing ℂ ((linkingMatrix a)⁻¹ 0 (Fin.last m)) := by
  have hA : ((linkingMatrix a)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_linkingMatrix a).eq]
  have h := pairingSeries_prod_wheelsColour (linkingMatrix a)⁻¹ hA ![0, Fin.last m]
    fun u v w hv hw _ _ => by omega
  rw [gaussianIntegral_eq_pairingSeries, integrand, mul_assoc,
    gaussianPerturbation_quadraticExp_mul]
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons, List.prod_cons,
    List.prod_nil, mul_one, Fin.prod_univ_two, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, h1, Finset.prod_empty] at h
  rw [h, neg_add, add_div, thetaExp_add]
  congr 1
  simp [show Finset.Ioi (0 : Fin 2) = {1} by decide]

/-- The integral for one component with the framing `p`. -/
theorem gaussianIntegral_unknot (p : ℤ) :
    gaussianIntegral (linkingMatrix fun i => ((![p] i : ℤ) : ℂ))
        (integrand fun i => ((![p] i : ℤ) : ℂ)) =
      thetaExp (-(2 / p) / 48) * wheelsPairing ℂ (p : ℂ)⁻¹ := by
  have hl : (linkingMatrix fun i => ((![p] i : ℤ) : ℂ))⁻¹ = !![(p : ℂ)⁻¹] := by
    rw [Matrix.inv_def, Matrix.adjugate_subsingleton]
    ext i j
    fin_cases i; fin_cases j
    simp [linkingMatrix]
  refine (gaussianIntegral_integrand _).trans ?_
  rw [hl, show !![(p : ℂ)⁻¹] 0 0 + !![(p : ℂ)⁻¹] (Fin.last 0) (Fin.last 0) = 2 / p by simp; ring]
  rfl

/-- The integral for two components with the framings `a` and `b`. -/
theorem gaussianIntegral_hopfLink (a b : ℤ) :
    gaussianIntegral (linkingMatrix fun i => ((![a, b] i : ℤ) : ℂ))
        (integrand fun i => ((![a, b] i : ℤ) : ℂ)) =
      thetaExp (-((a + b) / (a * b - 1)) / 48) * wheelsPairing ℂ ((a * b - 1 : ℤ) : ℂ)⁻¹ := by
  have hl : (linkingMatrix fun i => ((![a, b] i : ℤ) : ℂ))⁻¹ =
      ((a * b - 1 : ℤ) : ℂ)⁻¹ • !![(b : ℂ), -1; -1, a] := by
    rw [show linkingMatrix (fun i => ((![a, b] i : ℤ) : ℂ)) = !![(a : ℂ), 1; 1, b] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [linkingMatrix], Matrix.inv_def,
      Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of, Ring.inverse_eq_inv']
    push_cast
    rw [mul_one]
  refine (gaussianIntegral_integrand _).trans ?_
  rw [hl, show (((a * b - 1 : ℤ) : ℂ)⁻¹ • !![(b : ℂ), -1; -1, a]) 0 0 +
      (((a * b - 1 : ℤ) : ℂ)⁻¹ • !![(b : ℂ), -1; -1, a]) (Fin.last 1) (Fin.last 1) =
        (a + b) / (a * b - 1) by simp [Fin.last]; ring,
    show (((a * b - 1 : ℤ) : ℂ)⁻¹ • !![(b : ℂ), -1; -1, a]) 0 (Fin.last 1) =
        -((a * b - 1 : ℤ) : ℂ)⁻¹ by
      simp [Fin.last], wheelsPairing_neg]

/-- The pairing of two wheels elements for the inverse of an integer. -/
theorem wheelsPairing_inv (p : ℤ) :
    wheelsPairing ℂ (p : ℂ)⁻¹ = wheelsPairing ℂ 1 * lensPairing p.natAbs := by
  rw [mul_comm, lensPairing_mul_wheelsPairing_one]
  rcases Int.natAbs_eq p with h | h
  · conv_lhs => rw [h, Int.cast_natCast]
  · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, inv_neg, wheelsPairing_neg]

end Published2.HopfChain
