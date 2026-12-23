/-
The curvature of connections of a bundle of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform

/-!
# The curvature

The curvature of a connection is computed in a gauge, where the connection is a one-form on a framed
manifold, and turned back to the frame of the manifold and the identification of the fibre.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature`: the curvature on two vectors of the
  frame.
* `FurtherProofs.InstantonKnot.QuaternionBundle.selfDualCurvature`: its self-dual part.
* `FurtherProofs.InstantonKnot.QuaternionBundle.energyDensity`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.chargeDensity`: the densities of the energy and of
  the second Chern number.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.energyDensity_eq`: the energy is the norm of the
  self-dual part plus twice the charge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

section Curvature

variable {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T)
  (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])

/-- The curvature on the vectors `i` and `j` of the frame. -/
def curvature (i j : Fin n) (x : M) : ℍ[ℝ] :=
  (F.turn (T.index x) x).symm (∑ a, ∑ b, (T.turn (T.index x) x a i * T.turn (T.index x) x b j) •
    PropertyP.curvature (T.isLocalFrameOn_gaugeFrame (T.index x)) (F.localForm (T.index x) A) a b
      ⟨x, T.mem_source_index x⟩)

omit [FiniteDimensional ℝ E] in
private theorem propertyP_curvature_swap {ι N : Type*} [Fintype ι] [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {e : ι → (x : N) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (B : ι → N → ℍ[ℝ]) (i j : ι) (x : N) :
    PropertyP.curvature he B i j x = -PropertyP.curvature he B j i x := by
  have h (k : ι) : structureFunction he i j k x = -structureFunction he j i k x := by
    rw [structureFunction, structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
  simp only [PropertyP.curvature, PropertyP.extDeriv, h, neg_smul, Finset.sum_neg_distrib,
    Ring.lie_def]
  abel

/-- The curvature is antisymmetric. -/
theorem curvature_swap (i j : Fin n) (x : M) : F.curvature A i j x = -F.curvature A j i x := by
  rw [curvature, curvature, ← map_neg, Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [propertyP_curvature_swap, smul_neg, mul_comm]

end Curvature

variable {T : MetricFrame I M 4} (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])

/-- The self-dual part of the curvature. -/
def selfDualCurvature (i : Fin 3) (x : M) : ℍ[ℝ] :=
  PropertyP.selfDual (fun j k => F.curvature A j k x) i

/-- The density of the energy, the square of the curvature. -/
def energyDensity (x : M) : ℝ :=
  ∑ i : Fin 3, (‖F.curvature A 0 i.succ x‖ ^ 2 +
    ‖F.curvature A (i + 1).succ (i + 2).succ x‖ ^ 2)

/-- The density of the second Chern number, up to a factor: minus the pairing of the components of
the curvature on complementary planes. -/
def chargeDensity (x : M) : ℝ :=
  -∑ i : Fin 3, ⟪F.curvature A 0 i.succ x, F.curvature A (i + 1).succ (i + 2).succ x⟫

theorem energyDensity_nonneg (x : M) : 0 ≤ F.energyDensity A x :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- **The energy is the norm of the self-dual part plus twice the charge.** -/
theorem energyDensity_eq (x : M) : F.energyDensity A x =
    ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 + 2 * F.chargeDensity A x := by
  simp only [energyDensity, chargeDensity, selfDualCurvature, PropertyP.selfDual, norm_add_sq_real,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem abs_chargeDensity_le (x : M) : |F.chargeDensity A x| ≤ F.energyDensity A x := by
  rw [chargeDensity, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * b ≤ a ^ 2 + b ^ 2 := fun a b ha hb => by
    nlinarith [sq_nonneg (a - b), mul_nonneg ha hb]
  exact (abs_real_inner_le_norm _ _).trans (h _ _ (norm_nonneg _) (norm_nonneg _))

end FurtherProofs.InstantonKnot.QuaternionBundle
