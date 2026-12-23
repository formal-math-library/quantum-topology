/-
The non-perturbative root on a curve of genus zero.
-/
import Canon.FurtherTheory.FinitePart
import Canon.Lemmas.FurtherTheory.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.ThetaLowGenus

/-!
# The non-perturbative root in genus zero

Without cycles there are no theta functions, and the series of the kernel is an exponential.

## Main results

* `FurtherTheory.nonperturbativeKernel_fst_of_genus_zero`: the number of the kernel.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology

namespace FurtherTheory

/-- The mean over the trivial lattice is the value at `-ħ`. -/
theorem thetaMean_of_genus_zero (τ : Matrix (Fin 0) (Fin 0) ℂ) (μ ν w : Fin 0 → ℂ)
    (F : (Fin 0 → ℂ) → PowerSeries ℂ) :
    thetaMean τ μ ν w F = PowerSeries.evalNegHom (F 0) := by
  refine congrArg _ (PowerSeries.ext fun χ => ?_)
  have h : ∀ p : Fin 0 → ℤ, F (fun i => p i + μ i) = F 0 := fun p =>
    congrArg F (Subsingleton.elim _ _)
  simp only [PowerSeries.coeff_mk, thetaWithCharacteristic_of_genus_zero, h]
  rw [tsum_fintype, Fintype.sum_unique, div_one]
  simp [RiemannSurface.thetaTerm]

/-- A sum over the paths of a chain has no terms from an empty family of further paths. -/
theorem sum_sumElim {X ι κ : Type*} [Fintype ι] [Fintype κ] [IsEmpty κ] {n : ℕ}
    (I : (Fin n → ℝ → X) → ℂ) (w : ι → ℂ) (w' : κ → ℂ) (γ : ι → ℝ → X) (γ' : κ → ℝ → X) :
    ∑ e : Fin n → ι ⊕ κ, (∏ i, Sum.elim w w' (e i)) * I (Sum.elim γ γ' ∘ e) =
      ∑ e : Fin n → ι, (∏ i, w (e i)) * I (γ ∘ e) :=
  (Fintype.sum_equiv ((Equiv.refl _).arrowCongr (Equiv.sumEmpty ι κ).symm) _ _ fun _ => rfl).symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}

/-- The series of the empty chain is `1`. -/
theorem chainSeries_of_isEmpty (S : EynardOrantin.SpectralCurve x ℓ A B) {ι : Type*} [Fintype ι]
    [IsEmpty ι] (w : ι → ℂ) (γ : ι → ℝ → X) : chainSeries S w γ = 1 := by
  have h : (PowerSeries.mk fun χ => if χ = 0 then 0 else
      ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
        ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
          iteratedIntegral (χ + 2 - 2 * h) (γ ∘ e) (S.form h (χ + 2 - 2 * h))) = 0 := by
    ext χ
    rw [PowerSeries.coeff_mk]
    split_ifs
    · simp
    · refine (Finset.sum_eq_zero fun h _ => ?_).trans (map_zero _).symm
      have h0 : ∀ n, ∑ e : Fin n → ι,
          (∏ i, w (e i)) * iteratedIntegral n (γ ∘ e) (S.form h n) = 0 := by
        intro n
        cases n with
        | zero => simp [iteratedIntegral, EynardOrantin.SpectralCurve.form]
        | succ n => simp
      rw [h0, mul_zero]
  rw [chainSeries, h, PowerSeries.subst_zero_eq_C_constantCoeff]
  simp

/-- Without further paths the series is that of the first ones. -/
theorem finitePartSeries_sumElim (S : EynardOrantin.SpectralCurve x ℓ A B) (z : ℝ → ℂ) {ι κ : Type*}
    [Fintype ι] [Fintype κ] [IsEmpty κ] (w : ι → ℂ) (w' : κ → ℂ) (γ : ι → ℝ → X) (γ' : κ → ℝ → X) :
    finitePartSeries S z (Sum.elim w w') (Sum.elim γ γ') = finitePartSeries S z w γ := by
  rw [finitePartSeries, finitePartSeries]
  congr 3
  exact funext fun χ => if_congr Iff.rfl rfl (Finset.sum_congr rfl fun h _ => congrArg _
    (sum_sumElim (fun γ => iteratedFinitePart z _ γ (S.form h _)) w w' γ γ'))

/-- The same for the integrals themselves. -/
theorem chainSeries_sumElim (S : EynardOrantin.SpectralCurve x ℓ A B) {ι κ : Type*} [Fintype ι]
    [Fintype κ] [IsEmpty κ] (w : ι → ℂ) (w' : κ → ℂ) (γ : ι → ℝ → X) (γ' : κ → ℝ → X) :
    chainSeries S (Sum.elim w w') (Sum.elim γ γ') = chainSeries S w γ := by
  rw [chainSeries, chainSeries]
  congr 3
  exact funext fun χ => if_congr Iff.rfl rfl (Finset.sum_congr rfl fun h _ => congrArg _
    (sum_sumElim (fun γ => iteratedIntegral _ γ (S.form h _)) w w' γ γ'))

/-- In genus zero there are no periods. -/
theorem isPeriodData_of_genus_zero {A B : Fin 0 → ℝ → X} (h : IsMarking A B) (η : Fin 0 → X → ℂ)
    (τ : Matrix (Fin 0) (Fin 0) ℂ) : IsPeriodData A B η τ :=
  ⟨h, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The number of the kernel in genus zero. -/
theorem nonperturbativeKernel_fst_of_genus_zero {A B : Fin 0 → ℝ → X}
    (S : EynardOrantin.SpectralCurve x ℓ A B) {vA vB : Fin 0 → ℝ → ℂ} {N : ℕ}
    {γ : Fin N → ℝ → X} {v : Fin N → ℝ → ℂ}
    (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
    (hv : ∀ k, IsLogBranch ℓ (γ k) (v k)) (μ ν : Fin 0 → ℂ) (ħ : ℂ) :
    (nonperturbativeKernel S h hv μ ν ħ).1 =
      Complex.exp ((∑ k, ∫ t in (0 : ℝ)..1, v k t * formAlong S.du (γ k) t) / ħ) *
        primeFactor S γ := by
  simp only [nonperturbativeKernel_eq S μ ν ħ h hv (isPeriodData_of_genus_zero S.isMarking ![] 0),
    thetaWithCharacteristic_of_genus_zero, div_one, mul_one]

end FurtherTheory

end
