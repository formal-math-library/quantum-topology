/-
The supertrace of the powers of the adjoint representation of `gl(1|1)`.
-/
import Canon.Lemmas.LieSuper.Duflo
import Canon.Lemmas.LieSuper.Duflo.ConvMulLeft
import Canon.Lemmas.LieSuper.Duflo.Gl11

/-!
# The power series `str ((ad x)ⁿ)` on `gl(1|1)`

For `x = ε E + ν N + θ⁺ ψ⁺ + θ⁻ ψ⁻` in `gl(1|1)` the operator `ad x` is triangular with diagonal
`(0, 0, ν, -ν)` in the basis `E`, `N`, `ψ⁺`, `ψ⁻`, so that `str ((ad x)ⁿ) = -(νⁿ + (-ν)ⁿ)` for
`n ≥ 1`.  As functionals on the symmetric algebra: the supertrace of `adPow (gl11 k) (l + 1)` is
minus the sum of the `(l + 1)`-st convolution powers of the coordinate `ν` and of `-ν`.

* `gl11Xi k`: the coordinate `ν` as a functional on the symmetric algebra.
* `gl11_supertrace_adPow_succ`: the formula for the supertrace.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping SuperSymmetricAlgebra

variable (k : Type*) [Field k] [CharZero k]

/-- The coordinate of `N`, a linear form on `gl(1|1)`, read as a functional on the symmetric
algebra that vanishes off degree one. -/
noncomputable def gl11Xi : SuperSymmetricAlgebra (gl11 k) →ₗ[k] k :=
  (LinearMap.proj 1 : (Fin 4 → k) →ₗ[k] k) ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k)

variable {k}

/-- The functional `gl11Xi k` at an element of the symmetric algebra. -/
theorem gl11Xi_apply (u : SuperSymmetricAlgebra (gl11 k)) :
    gl11Xi k u = SuperSymmetricAlgebra.linearPart (gl11 k) u 1 :=
  rfl

omit [CharZero k] in
/-- The linear form on the endomorphisms of `gl(1|1)` that reads the coordinate `i` of the image
of the vector `v`. -/
def gl11Entry (v : Fin 4 → k) (i : Fin 4) : Module.End k (Fin 4 → k) →ₗ[k] k :=
  (LinearMap.proj i : (Fin 4 → k) →ₗ[k] k) ∘ₗ LinearMap.applyₗ v

omit [CharZero k] in
/-- The value of `gl11Entry v i`. -/
theorem gl11Entry_apply (v : Fin 4 → k) (i : Fin 4) (X : Module.End k (Fin 4 → k)) :
    gl11Entry v i X = X v i :=
  rfl

/-- The image of every vector under a positive power of the adjoint representation of `gl(1|1)`
has no `N` component. -/
theorem gl11_adPow_succ_apply_one (n : ℕ) (u : SuperSymmetricAlgebra (gl11 k))
    (v : Fin 4 → k) : adPow (gl11 k) (n + 1) u v 1 = 0 := by
  have h := map_convolve_of_forall (gl11Entry v 1)
    ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k))
    (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
      ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k)) n) 0 0
    (fun a c => by
      rw [gl11Entry_apply, Module.End.mul_apply, LinearMap.comp_apply, gl11_bracket_apply,
        LinearMap.zero_apply, zero_mul]
      rfl) u
  rw [convolve_zero_left, LinearMap.zero_apply, gl11Entry_apply, ← convPow_succ] at h
  exact h

/-- The image of `ψ⁺` and of `ψ⁻` under a power of the adjoint representation of `gl(1|1)` has
no `N` component. -/
theorem gl11_adPow_apply_one (n : ℕ) (u : SuperSymmetricAlgebra (gl11 k)) :
    adPow (gl11 k) n u (gl11P k) 1 = 0 ∧ adPow (gl11 k) n u (gl11Q k) 1 = 0 := by
  rcases n with _ | n
  · rw [adPow, convPow_zero_apply]
    simp [gl11P, gl11Q, Algebra.algebraMap_eq_smul_one]
  · exact ⟨gl11_adPow_succ_apply_one n u _, gl11_adPow_succ_apply_one n u _⟩

/-- The diagonal entry at `ψ⁺` of the `n`-th power of the adjoint representation of `gl(1|1)` is
the `n`-th power of the coordinate `ν`. -/
theorem gl11_adPow_apply_P (n : ℕ) (u : SuperSymmetricAlgebra (gl11 k)) :
    adPow (gl11 k) n u (gl11P k) 2 =
      convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (gl11Xi k) n u := by
  induction n generalizing u with
  | zero =>
    rw [adPow, convPow_zero_apply, convPow_zero_apply]
    simp [gl11P, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    have h := map_convolve_of_forall (gl11Entry (gl11P k) 2)
      ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k))
      (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
        ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k)) n) (gl11Xi k)
      (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (gl11Xi k) n)
      (fun a c => by
        have h1 := (gl11_adPow_apply_one n c).1
        have h2 := ih c
        rw [adPow] at h1 h2
        rw [gl11Entry_apply, Module.End.mul_apply, LinearMap.comp_apply, gl11_bracket_apply,
          ← h2, gl11Xi_apply]
        simp [h1]) u
    rw [gl11Entry_apply, ← convPow_succ, ← convPow_succ] at h
    exact h

/-- The diagonal entry at `ψ⁻` of the `n`-th power of the adjoint representation of `gl(1|1)` is
the `n`-th power of the coordinate `-ν`. -/
theorem gl11_adPow_apply_Q (n : ℕ) (u : SuperSymmetricAlgebra (gl11 k)) :
    adPow (gl11 k) n u (gl11Q k) 3 =
      convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (-gl11Xi k) n u := by
  induction n generalizing u with
  | zero =>
    rw [adPow, convPow_zero_apply, convPow_zero_apply]
    simp [gl11Q, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    have h := map_convolve_of_forall (gl11Entry (gl11Q k) 3)
      ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k))
      (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
        ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k)) n) (-gl11Xi k)
      (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (-gl11Xi k) n)
      (fun a c => by
        have h1 := (gl11_adPow_apply_one n c).2
        have h2 := ih c
        rw [adPow] at h1 h2
        rw [gl11Entry_apply, Module.End.mul_apply, LinearMap.comp_apply, gl11_bracket_apply,
          ← h2, LinearMap.neg_apply, gl11Xi_apply]
        simp [h1]) u
    rw [gl11Entry_apply, ← convPow_succ, ← convPow_succ] at h
    exact h

/-- The powers of the adjoint representation of `gl(1|1)` send `E` to a multiple of `E`. -/
theorem gl11_adPow_apply_E (n : ℕ) (u : SuperSymmetricAlgebra (gl11 k)) :
    adPow (gl11 k) n u (gl11E k) 1 = 0 ∧ adPow (gl11 k) n u (gl11E k) 2 = 0 ∧
      adPow (gl11 k) n u (gl11E k) 3 = 0 := by
  induction n generalizing u with
  | zero =>
    rw [adPow, convPow_zero_apply]
    simp [gl11E, Algebra.algebraMap_eq_smul_one]
  | succ n ih =>
    refine ⟨gl11_adPow_succ_apply_one n u _, ?_, ?_⟩
    · have h := map_convolve_of_forall (gl11Entry (gl11E k) 2)
        ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k))
        (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
          ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k)) n) 0 0
        (fun a c => by
          obtain ⟨h1, h2, -⟩ := ih c
          rw [adPow] at h1 h2
          rw [gl11Entry_apply, Module.End.mul_apply, LinearMap.comp_apply, gl11_bracket_apply]
          simp [h1, h2]) u
      rw [convolve_zero_left, LinearMap.zero_apply, gl11Entry_apply, ← convPow_succ] at h
      exact h
    · have h := map_convolve_of_forall (gl11Entry (gl11E k) 3)
        ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k))
        (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
          ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k)) n) 0 0
        (fun a c => by
          obtain ⟨h1, -, h3⟩ := ih c
          rw [adPow] at h1 h3
          rw [gl11Entry_apply, Module.End.mul_apply, LinearMap.comp_apply, gl11_bracket_apply]
          simp [h1, h3]) u
      rw [convolve_zero_left, LinearMap.zero_apply, gl11Entry_apply, ← convPow_succ] at h
      exact h

/-- The diagonal entry at `E` of a positive power of the adjoint representation of `gl(1|1)`
vanishes. -/
theorem gl11_adPow_succ_apply_E (n : ℕ) (u : SuperSymmetricAlgebra (gl11 k)) :
    adPow (gl11 k) (n + 1) u (gl11E k) 0 = 0 := by
  have h := map_convolve_of_forall (gl11Entry (gl11E k) 0)
    ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k))
    (convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
      ((gl11 k).bracket ∘ₗ SuperSymmetricAlgebra.linearPart (gl11 k)) n) 0 0
    (fun a c => by
      obtain ⟨-, h2, h3⟩ := gl11_adPow_apply_E n c
      rw [adPow] at h2 h3
      rw [gl11Entry_apply, Module.End.mul_apply, LinearMap.comp_apply, gl11_bracket_apply]
      simp [h2, h3]) u
  rw [convolve_zero_left, LinearMap.zero_apply, gl11Entry_apply, ← convPow_succ] at h
  exact h

/-- On `gl(1|1)` the power series `x ↦ str ((ad x)ⁿ)` is `-(νⁿ + (-ν)ⁿ)` for `n ≥ 1`, where `ν`
is the coordinate of `N`: the supertrace of `adPow (gl11 k) (l + 1)` is minus the sum of the
`(l + 1)`-st convolution powers of `ν` and of `-ν`. -/
theorem gl11_supertrace_adPow_succ (l : ℕ) :
    (gl11 k).supertrace ∘ₗ adPow (gl11 k) (l + 1) =
      -(convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (gl11Xi k) (l + 1) +
        convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl) (-gl11Xi k) (l + 1)) := by
  ext u
  rw [LinearMap.comp_apply, gl11_supertrace, gl11_adPow_succ_apply_E, gl11_adPow_succ_apply_one,
    gl11_adPow_apply_P, gl11_adPow_apply_Q, LinearMap.neg_apply, LinearMap.add_apply]
  ring

end Duflo

end LieSuper
