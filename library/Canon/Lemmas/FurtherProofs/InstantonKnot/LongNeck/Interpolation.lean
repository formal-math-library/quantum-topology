/-
The curvature between two connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Connections between two connections

Let `φ` be a function with values in `[0, 1]`.  The curvature of the connection `A + φ (B - A)` is
close to the curvature between those of `A` and `B`, up to an error which is bounded by the
difference of `A` and `B`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_lineMap`: the curvature between two
  connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_curvature_lineMap_sub_le`: a bound.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold AffineMap

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {φ : M → ℝ} {x : M}

namespace QuaternionBundle

variable [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **The curvature between two connections.** -/
theorem curvature_lineMap (hA : F.forms.IsDiffAt A x) (hB : F.forms.IsDiffAt B x)
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (i j : Fin n) :
    F.curvature (fun y => lineMap (A y) (B y) (φ y)) i j x =
      lineMap (F.curvature A i j x) (F.curvature B i j x) (φ x) +
        (frameDeriv T.frame i φ x • (B x j - A x j) - frameDeriv T.frame j φ x • (B x i - A x i) -
          (φ x * (1 - φ x)) • ⁅B x i - A x i, B x j - A x j⁆) := by
  have h1 : (fun y => lineMap (A y) (B y) (φ y)) = fun y => A y + φ y • (B y - A y) :=
    funext fun y => by rw [lineMap_apply_module', add_comm]
  have h2 := hB.sub hA
  rw [h1, lineMap_apply_module', curvature_eq (hA.add (h2.smul hφ)), curvature_eq hA,
    curvature_eq hB]
  simp only [MetricBundle.extDeriv, MetricBundle.deriv_add hA (h2.smul hφ),
    MetricBundle.deriv_smul hφ h2, MetricBundle.deriv_sub hB hA, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, Ring.lie_def]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

/-- **The curvature between two connections** is close to the curvature between the curvatures. -/
theorem norm_curvature_lineMap_sub_le (hA : F.forms.IsDiffAt A x) (hB : F.forms.IsDiffAt B x)
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (hφ01 : φ x ∈ Icc 0 1) {D m : ℝ}
    (hD : ∀ i, |frameDeriv T.frame i φ x| ≤ D) (hm : ‖B x - A x‖ ≤ m) (i j : Fin n) :
    ‖F.curvature (fun y => lineMap (A y) (B y) (φ y)) i j x -
      lineMap (F.curvature A i j x) (F.curvature B i j x) (φ x)‖ ≤
        2 * (D + m) * ‖B x - A x‖ := by
  have h1 (i : Fin n) : ‖B x i - A x i‖ ≤ ‖B x - A x‖ := PiLp.norm_apply_le (B x - A x) i
  have h2 (i j : Fin n) : ‖frameDeriv T.frame i φ x • (B x j - A x j)‖ ≤ D * ‖B x - A x‖ := by
    rw [norm_smul]
    exact mul_le_mul (hD i) (h1 j) (norm_nonneg _) ((abs_nonneg _).trans (hD i))
  have h3 : ‖(φ x * (1 - φ x)) • ⁅B x i - A x i, B x j - A x j⁆‖ ≤ 2 * m * ‖B x - A x‖ := by
    obtain ⟨h4, h5⟩ := hφ01
    have h6 := mul_le_mul ((h1 i).trans hm) (h1 j) (norm_nonneg _) ((norm_nonneg _).trans hm)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h4 (sub_nonneg.2 h5)), Ring.lie_def]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ h5 (sub_nonneg.2 h5) (by linarith))).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_mul, norm_mul, mul_comm ‖B x j - A x j‖]
    linarith
  rw [curvature_lineMap hA hB hφ, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (h2 i j) (h2 j i))) h3).trans_eq ?_)
  ring

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The self-dual curvature between two connections. -/
theorem norm_selfDualCurvature_lineMap_sub_le (hA : F.forms.IsDiffAt A x)
    (hB : F.forms.IsDiffAt B x) (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (hφ01 : φ x ∈ Icc 0 1)
    {D m : ℝ} (hD : ∀ i, |frameDeriv T.frame i φ x| ≤ D) (hm : ‖B x - A x‖ ≤ m) (i : Fin 3) :
    ‖F.selfDualCurvature (fun y => lineMap (A y) (B y) (φ y)) i x -
      lineMap (F.selfDualCurvature A i x) (F.selfDualCurvature B i x) (φ x)‖ ≤
        4 * (D + m) * ‖B x - A x‖ := by
  have h1 := norm_curvature_lineMap_sub_le hA hB hφ hφ01 hD hm
  have h2 (a b a' b' a'' b'' : ℍ[ℝ]) : a + b - lineMap (a' + b') (a'' + b'') (φ x) =
      (a - lineMap a' a'' (φ x)) + (b - lineMap b' b'' (φ x)) := by
    simp only [lineMap_apply_module']
    module
  simp only [selfDualCurvature, PropertyP.selfDual]
  rw [h2]
  refine (norm_add_le _ _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans_eq ?_)
  ring

end QuaternionBundle

end FurtherProofs.InstantonKnot
