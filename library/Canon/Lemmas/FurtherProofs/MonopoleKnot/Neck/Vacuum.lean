/-
The vacuum of a three-manifold with a parallel unit field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.SpinCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.TopDegree

/-!
# The vacuum

For the spin-c structure of a parallel unit field `N` the constant spinors are parallel for one
connection.  Its curvature is `-(s / 2) N`, so it solves the equations with the constant spinor
`√c` and the perturbation `(c + s / 2) N`.

## Main definitions and results

* `FurtherProofs.MonopoleKnot.vacuumForm`: the connection.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.nabla_vacuumForm`: constant spinors are parallel.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.starCurvature_vacuumForm`: its curvature.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The one-form of the connection for which constant spinors are parallel, for the spin-c
structure of the parallel field `N`. -/
def vacuumForm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (N : Y → ℍ[ℝ])
    (x : Y) (i : Fin 3) : ℝ :=
  ⟪N x, spinCoeff he i x⟫

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {N : Y → ℍ[ℝ]}

/-- The part of the connection on spinors that comes from a parallel field. -/
theorem IsParallelUnit.baseConnection_eq (hN : IsParallelUnit he N)
    (hu : ∀ x, imQ (direction he u x) = N x) (i : Fin 3) (x : Y) :
    baseConnection he u i x =
      (-1 / 2 : ℝ) • spinCoeff he i x + (1 / 2 : ℝ) • (vacuumForm he N x i • N x) := by
  have h2 : N x * spinCoeff he i x * N x =
      spinCoeff he i x - (2 * vacuumForm he N x i) • N x := mul_mul_eq_sub (hN.mul_self x) rfl
  rw [baseConnection, funext hu, hN.frameDeriv_eq, hu]
  simp only [smul_mul_assoc, sub_mul, h2, mul_assoc (spinCoeff he i x), hN.mul_self, mul_neg,
    mul_one]
  module

/-- The connection of the vacuum is smooth. -/
theorem IsParallelUnit.contMDiff_vacuumForm (hN : IsParallelUnit he N) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (vacuumForm he N) :=
  contMDiff_pi_space.2 fun i => contMDiff_bilin (innerSL ℝ) hN.contMDiff (contMDiff_spinCoeff i)

/-- **Constant spinors are parallel** for the connection of the vacuum. -/
theorem IsParallelUnit.nabla_vacuumForm (hN : IsParallelUnit he N)
    (hu : ∀ x, imQ (direction he u x) = N x) (r : ℝ) (i : Fin 3) (x : Y) :
    nabla he u (vacuumForm he N) (fun _ => (r : ℍ[ℝ])) i x = 0 := by
  rw [nabla, spinorDeriv_eq_covariantJet, covariantJet, hN.baseConnection_eq hu, hu,
    frameDeriv_fun_const, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul]
  module

/-- **The curvature of the vacuum.** -/
theorem IsParallelUnit.starCurvature_vacuumForm (hN : IsParallelUnit he N)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu : ∀ x, imQ (direction he u x) = N x) (x : Y) (k : Fin 3) :
    starCurvature he u (vacuumForm he N) x k = -2 * quarterScalar he x * imCoord k (N x) := by
  have ha := hN.contMDiff_vacuumForm
  have hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 :=
    fun x => by
      have h := sum_imCoord_sq (hN.mul_self x)
      rw [← hu] at h
      simpa [Fin.sum_univ_three, imCoord_apply, imQ_imI, imQ_imJ, imQ_imK] using h
  have h := rightCurvature_eq hdir hn x (vacuumForm he N x)
    (fun i => frameDeriv e i (vacuumForm he N) x) k
  rw [baseRemainder_eq_zero hdir hn, ← starCurvature_eq ha] at h
  have hP : ∀ i, baseConnection he u i x - (vacuumForm he N x i / 2) • imQ (direction he u x) =
      (-1 / 2 : ℝ) • spinCoeff he i x := fun i => by
    rw [hN.baseConnection_eq hu, hu]
    module
  have hdP : ∀ i j, frameDeriv e i (baseConnection he u j) x -
      ((vacuumForm he N x j / 2) • frameDeriv e i (fun y => imQ (direction he u y)) x
        + (frameDeriv e i (vacuumForm he N) x j / 2) • imQ (direction he u x)) =
      (-1 / 2 : ℝ) • frameDeriv e i (spinCoeff he j) x := fun i j => by
    have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => vacuumForm he N y j) x :=
      (contMDiff_pi_space.1 ha j).mdifferentiableAt h0
    have hN' := hN.contMDiff.mdifferentiableAt (x := x) h0
    have hvN : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => vacuumForm he N y j • N y) x :=
      hv.smul hN'
    rw [funext (hN.baseConnection_eq hu j), frameDeriv_comb
      ((contMDiff_spinCoeff j).mdifferentiableAt h0) hvN,
      frameDeriv_fun_smul e i hv hN', funext hu, hu, ← show frameDeriv e i
        (fun y => vacuumForm he N y j) x = frameDeriv e i (vacuumForm he N) x j from
        frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j)
          (ha.mdifferentiableAt h0)]
    module
  simp only [hP, hdP] at h
  have h1 : (starCurvature he u (vacuumForm he N) x k) • N x =
      (2 : ℝ) • spinCurvature he k x := by
    simp only [rightCurvature, hu, smul_mul_assoc, mul_smul_comm, Fin.sum_univ_three] at h
    simp only [spinCurvature, leftCurvature, Fin.sum_univ_three]
    linear_combination (norm := module) (2 : ℝ) • h
  rw [hN.spinCurvature_eq] at h1
  have h2 := congrArg (inner ℝ (N x)) h1
  simp only [inner_smul_right, real_inner_self_eq_norm_sq,
    (re_eq_zero_and_norm_eq_one (hN.mul_self x)).2] at h2
  linarith

end FurtherProofs.MonopoleKnot

end
