import Canon.Lemmas.KhovanovRozansky.Moves.BigonPoly
import Canon.Lemmas.MatrixFactorization.LinearCoprime

/-!
# Coprime entries of the Koszul rows of the second Reidemeister move

The rows of the complex of two strands of opposite directions that cross twice are compared
through their second entries, which have to be coprime.  A polynomial in the five variables is
coprime to the linear form `e = x₃ - x₀ + x₂ - x₁` as soon as it does not vanish after the
substitution `x₂ ↦ x₀ + x₁ - x₃` that solves `e = 0`
(`KhovanovRozansky.Bigon.isRelPrime_e_of_solveE_ne_zero`).
-/

open MatrixFactorization

namespace KhovanovRozansky

namespace Bigon

open MvPolynomial

/-- The substitution `x₂ ↦ x₀ + x₁ - x₃`, which solves `e = 0` for `x₂`. -/
noncomputable def solveE : MvPolynomial (Fin 5) ℚ →ₐ[ℚ] MvPolynomial (Fin 5) ℚ :=
  aeval fun j : Fin 5 => if j = 2 then X 0 + X 1 - X 3 else X j

@[simp]
theorem solveE_X_two : solveE (X 2) = X 0 + X 1 - X 3 := by
  simp [solveE]

theorem solveE_X_of_ne {j : Fin 5} (h : j ≠ 2) : solveE (X j) = X j := by
  simp [solveE, h]

@[simp]
theorem solveE_X_zero : solveE (X 0) = X 0 := solveE_X_of_ne (by decide)

@[simp]
theorem solveE_X_one : solveE (X 1) = X 1 := solveE_X_of_ne (by decide)

@[simp]
theorem solveE_X_three : solveE (X 3) = X 3 := solveE_X_of_ne (by decide)

@[simp]
theorem solveE_X_four : solveE (X 4) = X 4 := solveE_X_of_ne (by decide)

/-- The substitution kills `e`. -/
@[simp]
theorem solveE_e : solveE e = 0 := by
  simp only [e, A, map_add, map_sub, solveE_X_two, solveE_X_zero, solveE_X_one, solveE_X_three]
  ring

/-- The substitution fixes `A = x₃ - x₀`. -/
@[simp]
theorem solveE_A : solveE A = A := by
  simp only [A, map_sub, solveE_X_zero, solveE_X_three]

/-- Two different variables have a nonzero difference. -/
theorem X_sub_X_ne_zero {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    (X i - X j : MvPolynomial (Fin m) ℚ) ≠ 0 :=
  sub_ne_zero.mpr fun hX => h (X_injective hX)

theorem A_ne_zero : A ≠ 0 :=
  X_sub_X_ne_zero (by decide)

theorem e_ne_zero : e ≠ 0 := by
  intro h
  have h1 := congrArg (eval fun j : Fin 5 => if j = 2 then (1 : ℚ) else 0) h
  simp [e, A] at h1

/-- A polynomial that does not vanish after the substitution `x₂ ↦ x₀ + x₁ - x₃` is coprime to
`e`. -/
theorem isRelPrime_e_of_solveE_ne_zero {q : MvPolynomial (Fin 5) ℚ} (hq : solveE q ≠ 0) :
    IsRelPrime q e :=
  isRelPrime_of_map_eq_zero hasDegree_e e_ne_zero solveE.toRingHom solveE_e hq

end Bigon

end KhovanovRozansky
