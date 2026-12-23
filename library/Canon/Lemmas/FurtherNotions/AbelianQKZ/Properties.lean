/-
Properties of the abelian qKZ equations and of their canonical solutions.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Canonical

/-!
# Properties of the abelian qKZ equations

The abelian qKZ equations of the Yangian are integrable.  On two modules they are the equation
`f (s + 1) = R s * f s` for `s = s₀ - s₁`.  Their canonical solutions are invertible almost
everywhere.

## Main results

* `AbelianQKZ.ae_qkzCoeff_mul_comm`
* `AbelianQKZ.qkzCoeff_zero_two`, `AbelianQKZ.qkzCoeff_one_two`
* `AbelianQKZ.ae_isUnit_of_isCanonicalQKZSolution`
-/

noncomputable section

open Filter Function MeasureTheory Module PiTensorProduct TensorProduct
open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

namespace FurtherNotions.AbelianQKZ

section Two

variable {V : Fin 2 → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  (R : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)) (s : Fin 2 → ℂ)

/-- The first of the two equations on two modules. -/
theorem qkzCoeff_zero_two :
    qkzCoeff R 0 s = onFactors (zero_ne_one' (Fin 2)) (R 0 1 (s 0 - s 1)) := by
  simp [qkzCoeff, List.finRange_succ]

/-- The second of the two equations on two modules: it is the first one read backwards. -/
theorem qkzCoeff_one_two :
    qkzCoeff R 1 s = Ring.inverse (onFactors (zero_ne_one' (Fin 2)) (R 0 1 (s 0 - s 1 - 1))) := by
  simp [qkzCoeff, List.finRange_succ]

end Two

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {n : ℕ}
  {V : Fin n → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)] {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {ε : Bool} {σ : Equiv.Perm (Fin n)}
  {F : (Fin n → ℂ) → End ℂ (⨂[ℂ] k, V k)}

/-- **The equations are integrable**: a step in the variable `j` and one in the variable `i` may be
made in either order. -/
theorem ae_qkzCoeff_mul_comm [∀ k, FiniteDimensional ℂ (V k)] (hc : C.IsTCartanInverse l c)
    (hħ : ħ.im ≠ 0) {R : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)}
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l c ε (R i j)) (i j : Fin n) :
    ∀ᵐ s, qkzCoeff R i (s + Pi.single j 1) * qkzCoeff R j s =
      qkzCoeff R j (s + Pi.single i 1) * qkzCoeff R i s := by
  have hω := stepShift_im_ne_zero hc.1 hħ ε
  have h := ae_permSolution_eq_qkzCoeff_mul hc hω hR 1
  have h' := fun i j => (measurePreserving_add_right volume
    (Pi.single j 1 : Fin n → ℂ)).quasiMeasurePreserving.ae (h i)
  filter_upwards [ae_isUnit_permSolution (C := C) (V := V) (c := c) (σ := 1) hω, h i, h j, h' i j,
    h' j i] with s hs hi hj hij hji
  refine hs.mul_right_cancel ?_
  rw [mul_assoc, ← hj, ← hij, mul_assoc, ← hi, ← hji, add_right_comm]

/-- **The canonical solutions are invertible almost everywhere.** -/
theorem ae_isUnit_of_isCanonicalQKZSolution (hF : IsCanonicalQKZSolution C ħ l c ε σ F) :
    ∀ᵐ s, IsUnit (F s) := by
  have := hF.finiteDimensional
  obtain ⟨R, -, hR⟩ := hF.equation
  filter_upwards [ae_exists_mul hR hR] with s hs
  obtain ⟨N, hN, -⟩ := ((tendsto_qkzZone hF.im_ne_zero ε σ s).eventually
    hF.eventually_analyticAt_isUnit).exists
  obtain ⟨B, hB, -⟩ := hs fun i => N * (n - σ.symm i)
  exact isUnit_of_mul_isUnit_right (hB ▸ hN)

end FurtherNotions.AbelianQKZ

end
