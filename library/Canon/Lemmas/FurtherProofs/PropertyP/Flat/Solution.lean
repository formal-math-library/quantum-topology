/-
Solutions of the equation of anti-self-duality near a flat connection are flat.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class

/-!
# Solutions near flat connections

The charge of a flat connection is zero, and so is the charge of every connection of finite energy
near it.  Without a perturbation the energy of a solution is a multiple of its charge.

## Main result

* `FurtherProofs.PropertyP.IsSolution.curvature_eq_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The zero form is a connection. -/
theorem isConnection_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
    {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} : IsConnection I q (0 : ι → M → ℍ[ℝ]) :=
  fun _ => ⟨contMDiff_const, fun _ => rfl, fun _ _ => by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}

/-- **Solutions near a flat connection are flat.** -/
theorem IsSolution.curvature_eq_zero (hτ : IsExhaustion e τ)
    (hA : IsSolution he (0 : Perturbation e q) A) (hB : IsConnection I q B)
    (hF : ∀ i j x, curvature he B i j x = 0) (h : IsNear e A B) (i j : Fin 4) (x : M) :
    curvature he A i j x = 0 := by
  have hB0 : energyDensity he B = 0 := funext fun x => by simp [energyDensity, hF]
  have hc : charge he A = charge he B := charge_eq_of_memLp he hτ (fun i => (hA.isConnection i).1)
    (fun i => (hA.isConnection i).2.1) (fun i => (hB i).1) (fun i => (hB i).2.1) hA.integrable
    (hB0 ▸ integrable_zero _ _ _) (fun i => memLp_piLp_iff.1 h.symm.memLp_two i)
    fun i => memLp_piLp_iff.1 h.symm.memLp_four i
  have h1 : ∫ x, energyDensity he A x ∂frameVolume e = 0 := by
    have h2 : charge he B = 0 := by simp [charge, chargeDensity, hF]
    have h3 : ∀ i x, (0 : Perturbation (I := I) e q).toFun A i x = 0 := fun _ _ => rfl
    simp [hA.integral_energyDensity, hc, h2, h3]
  have := isOpenPosMeasure_frameVolume he
  have h2 : energyDensity he A = 0 :=
    (hA.isConnection.continuous_energyDensity.ae_eq_iff_eq _ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (energyDensity_nonneg he A) hA.integrable).1 h1)
  have h3 := sq_norm_curvature_le he A i j x
  rw [h2, Pi.zero_apply] at h3
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

end FurtherProofs.PropertyP
