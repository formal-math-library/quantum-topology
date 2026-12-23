/-
The explicit formula for the non-perturbative kernels.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.PowerSeries.LogOf

/-!
# The explicit formula for the non-perturbative kernels

The kernels are quotients of partition functions, whose free energies cancel.

## Main results

* `FurtherTheory.normalisedForm_eq`: the holomorphic forms in the kernels are dual to the cycles.
* `FurtherTheory.nonperturbativeKernel_eq_partitionFunction`: the free energies do not matter.
* `FurtherTheory.nonperturbativeKernel_eq`: the formula with theta functions and prime forms.
-/

noncomputable section

open TopologicalRecursion

namespace FurtherTheory

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B)

/-- The order of the paths does not matter for the series of a chain. -/
theorem chainSeries_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℂ) (γ : ι → ℝ → X)
    (e : κ ≃ ι) : chainSeries S (w ∘ e) (γ ∘ e) = chainSeries S w γ := by
  have h : ∀ (n : ℕ) (F : (Fin n → ι) → ℂ), ∑ k : Fin n → κ, F (e ∘ k) = ∑ k, F k := fun n F =>
    Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun _ => rfl
  simp only [chainSeries]
  congr! 6
  exact h _ fun k => (∏ i, w (k i)) * iteratedIntegral _ (γ ∘ k) (S.form _ _)

/-- The exponential of the series of the free energies `F h` with `h ≥ 2`. -/
theorem constantCoeff_freeEnergySeries (F : ℕ → ℂ) :
    PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst
      (PowerSeries.mk fun χ => if χ = 0 ∨ Odd χ then 0 else F (χ / 2 + 1))) = 1 :=
  PowerSeries.constantCoeff_exp_subst (by simp)

variable {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- The forms `da_j` are the ones dual to the cycles `A`. -/
theorem normalisedForm_eq (hη : IsPeriodData A B η τ) : normalisedForm S = η :=
  (Marking.eq_of_isPeriodData hη
    (Marking.exists_isPeriodData S.isMarking).choose_spec.choose_spec).1

variable {vA vB : Fin g → ℝ → ℂ} (μ ν : Fin g → ℂ) (F : ℕ → ℂ) (ħ : ℂ) {N : ℕ}
  {γ : Fin N → ℝ → X} {v : Fin N → ℝ → ℂ}

/-- The free energies contribute one factor for all paths. -/
theorem partitionFunction_eq_mul :
    partitionFunction S vA vB μ ν F ħ γ v = (Complex.exp (F 0 / ħ ^ 2 + F 1),
      (PowerSeries.exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 ∨ Odd χ then 0
        else F (χ / 2 + 1))) * partitionFunction S vA vB μ ν 0 ħ γ v := by
  have h : (PowerSeries.mk fun χ : ℕ =>
      if χ = 0 ∨ Odd χ then 0 else (0 : ℕ → ℂ) (χ / 2 + 1)) = 0 := by
    ext χ
    simp
  simp only [partitionFunction, h]
  rw [PowerSeries.subst_zero_eq_C_constantCoeff]
  simp [Complex.exp_add, mul_assoc]

variable (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
  (hv : ∀ k, IsLogBranch ℓ (γ k) (v k))

/-- The kernel is the quotient of the partition functions with any free energies. -/
theorem nonperturbativeKernel_eq_partitionFunction :
    nonperturbativeKernel S h hv μ ν ħ = partitionFunction S vA vB μ ν F ħ γ v *
      (partitionFunction S vA vB μ ν F ħ ![] ![])⁻¹ := by
  rw [partitionFunction_eq_mul S μ ν F, partitionFunction_eq_mul S μ ν F ħ (γ := ![])]
  have h0 := PowerSeries.mul_inv_cancel _
    ((constantCoeff_freeEnergySeries F).trans_ne one_ne_zero)
  refine Prod.ext ?_ ?_
  · simp only [nonperturbativeKernel, Prod.fst_mul, Prod.fst_inv, mul_inv_rev]
    rw [mul_comm (_)⁻¹, mul_mul_mul_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
  · simp only [nonperturbativeKernel, Prod.snd_mul, Prod.snd_inv, PowerSeries.mul_inv_rev]
    rw [mul_comm (_)⁻¹, mul_mul_mul_comm, h0, one_mul]

/-- The kernel through theta functions, prime forms and integrals of the forms of the curve. -/
theorem nonperturbativeKernel_eq (hη : IsPeriodData A B η τ) :
    nonperturbativeKernel S h hv μ ν ħ =
      let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
      let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
      let a : Fin g → ℂ := fun i => ∑ k, integralAlong (η i) (γ k)
      (Complex.exp ((∑ k, action (γ k) (v k)) / ħ) * primeFactor S γ *
          (RiemannSurface.thetaWithCharacteristic τ μ ν (ζ + a) /
            RiemannSurface.thetaWithCharacteristic τ μ ν ζ),
        thetaMean τ μ ν (ζ + a) (fun p => chainSeries S (Sum.elim (fun _ => 1) p) (Sum.elim γ B)) *
          (thetaMean τ μ ν ζ fun p => chainSeries S p B)⁻¹) := by
  have h0 : ∀ p : Fin g → ℂ, chainSeries S (Sum.elim (fun _ : Fin 0 => 1) p) (Sum.elim ![] B) =
      chainSeries S p B := fun p => by
    rw [← chainSeries_comp_equiv S p B (Equiv.emptySum (Fin 0) (Fin g))]
    congr 1 <;> ext (i | i) <;> first | exact i.elim0 | rfl
  have h1 : (PowerSeries.mk fun χ : ℕ =>
      if χ = 0 ∨ Odd χ then 0 else (0 : ℕ → ℂ) (χ / 2 + 1)) = 0 := by
    ext χ
    simp
  have h2 : ∀ z : Fin g → ℂ, (z + fun _ => (0 : ℂ)) = z := add_zero
  simp only [nonperturbativeKernel, partitionFunction, normalisedForm_eq S hη,
    Marking.periodMatrix_eq hη, h0, h1, Finset.univ_eq_empty, Finset.sum_empty, h2]
  rw [PowerSeries.subst_zero_eq_C_constantCoeff]
  simp [primeFactor, div_eq_mul_inv, mul_assoc]

end FurtherTheory

end
