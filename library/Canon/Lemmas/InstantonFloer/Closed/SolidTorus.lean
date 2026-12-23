/-
Holonomy perturbations given by one solid torus.
-/
import Canon.Lemmas.GaugeAnalysis.PerturbationSpaceValues
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The holonomy perturbations of one solid torus

Kronheimer and Mrowka perturb the Chern-Simons functional by the functions
`Φ(A) = ∫ φ (Hol A) μ` of a solid torus `S¹ × D² → M`, a class function `φ` on `SU(2)` and a
density `μ` on the disc.  These are the cylinder functions with one solid torus: a class function on
the unit quaternions extends to a smooth function of all quaternions that is invariant under
conjugation.

## Main results

* `InstantonFloer.Closed.CylinderData.exists_eval_eq_integral`: such a function is a cylinder
  function.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

/-- A class function on the unit quaternions, smooth near them, extends to a smooth function of all
quaternions that is invariant under conjugation by unit quaternions. -/
theorem exists_contDiff_classFunction {φ : ℍ[ℝ] → ℝ} (hφ : ∀ w, ‖w‖ = 1 → ContDiffAt ℝ ∞ φ w)
    (hc : ∀ g w, ‖g‖ = 1 → ‖w‖ = 1 → φ (g * w * star g) = φ w) :
    ∃ h : ℍ[ℝ] → ℝ, ContDiff ℝ ∞ h ∧ (∀ g w, ‖g‖ = 1 → h (g * w * star g) = h w) ∧
      ∀ w, ‖w‖ = 1 → h w = φ w := by
  have hu : ∀ w : ℍ[ℝ], w ≠ 0 → ‖‖w‖⁻¹ • w‖ = 1 := fun w hw => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  refine ⟨fun w => Real.smoothTransition (2 * ‖w‖ ^ 2 - 1) * φ (‖w‖⁻¹ • w),
    contDiff_iff_contDiffAt.2 fun w => ?_, fun g w hg => ?_, fun w hw => ?_⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have h : ∀ᶠ w : ℍ[ℝ] in 𝓝 0, 2 * ‖w‖ ^ 2 - 1 < 0 :=
        (by fun_prop : Continuous fun w : ℍ[ℝ] => 2 * ‖w‖ ^ 2 - 1).continuousAt.eventually_lt
          continuousAt_const (by simp)
      filter_upwards [h] with w hw
      rw [Real.smoothTransition.zero_of_nonpos hw.le, zero_mul]
    · have h1 : ContDiffAt ℝ ∞ (fun w : ℍ[ℝ] => ‖w‖⁻¹ • w) w :=
        ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id
      exact (Real.smoothTransition.contDiffAt.comp w
        ((contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ)).sub contDiffAt_const)).mul
          (ContDiffAt.comp (g := φ) (f := fun w : ℍ[ℝ] => ‖w‖⁻¹ • w) w (hφ _ (hu w hw)) h1)
  · have hn : ‖g * w * star g‖ = ‖w‖ := by simp [hg]
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp only [hn]
      rw [← hc g _ hg (hu w hw), mul_smul_comm, smul_mul_assoc]
  · simp only [hw, inv_one, one_smul]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **The perturbation of one solid torus.**  For an immersed solid torus `q : S¹ × D² → M`, a class
function `φ` on `SU(2)`, the unit quaternions, and a density `μ` on the disc, the function
`Φ(A) = ∫ φ (Hol A) μ` of the connections `A` is a cylinder function. -/
theorem CylinderData.exists_eval_eq_integral {q : ℝ → EuclideanSpace ℝ (Fin 2) → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2)
    (hper : ∀ y, Function.Periodic (fun τ => q τ y) (2 * Real.pi))
    (himm : ∀ τ y, ‖y‖ ≤ 1 → Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q p.1 p.2) (τ, y)))
    {φ : ℍ[ℝ] → ℝ} (hφ : ∀ w, ‖w‖ = 1 → ContDiffAt ℝ ∞ φ w)
    (hc : ∀ g w, ‖g‖ = 1 → ‖w‖ = 1 → φ (g * w * star g) = φ w)
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ y, 0 ≤ μ y)
    (hμr : ∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0) (hμ1 : ∫ y, μ y = 1) :
    ∃ D : CylinderData M, ∀ A, IsConnection A →
      D.eval e A = ∫ y, φ (holonomy e A fun τ => q τ y) * μ y := by
  obtain ⟨h, hh, hinv, hh1⟩ := exists_contDiff_classFunction hφ hc
  let D : CylinderData M :=
    { l := 1
      q := fun _ => q
      h := fun w => h (w 0)
      μ := μ
      contMDiff_q := fun _ => hq
      periodic_q := fun _ => hper
      immersion_q := fun _ => himm
      base_q := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
      contDiff_h := hh.comp (contDiff_apply ℝ ℍ[ℝ] 0)
      invariant_h := fun g w hg => hinv g (w 0) hg
      contDiff_μ := hμ
      nonneg_μ := hμ0
      support_μ := hμr
      integral_μ := hμ1 }
  exact ⟨D, fun A hA => integral_congr_ae (ae_of_all _ fun y =>
    congrArg (· * μ y) (hh1 _ (D.norm_holonomy e hA 0 y)))⟩

end InstantonFloer.Closed
