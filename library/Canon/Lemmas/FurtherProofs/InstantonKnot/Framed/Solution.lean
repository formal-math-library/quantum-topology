/-
Solutions of the equation of anti-self-duality, their energy and their charge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy

/-!
# Solutions, energy and charge

The energy of a connection is the integral of the square of its curvature, and its charge is the
second Chern number of the bundle relative to the ends.  The energy is the norm of the self-dual
part plus a multiple of the charge.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.charge`: the charge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSolution`: the connections with `F⁺ + P A = 0`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSolution.integral_energyDensity`: the energy of
  a solution.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSolution.gaugeTransform`: gauge invariance.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace} {u : M → ℍ[ℝ]} {k : T.Index} {P : (M → FormSpace) → M → FormSpace}

variable (F) in
/-- The connection `A` solves the equation `F⁺ + P A = 0`. -/
structure IsSolution (P : (M → FormSpace) → M → FormSpace) (A : M → FormSpace) : Prop where
  isConnection : F.IsConnection A
  selfDualCurvature_add (i : Fin 3) (x : M) : F.selfDualCurvature A i x + P A x i.succ = 0

/-- The density of the energy of a solution. -/
theorem IsSolution.energyDensity_eq (hA : F.IsSolution P A) (x : M) :
    F.energyDensity A x = ∑ i : Fin 3, ‖P A x i.succ‖ ^ 2 + 2 * F.chargeDensity A x := by
  rw [F.energyDensity_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), norm_neg]

section Boundaryless

variable [BoundarylessManifold I M] [T2Space M]

/-- **Transforms of solutions are solutions**, if the term is equivariant. -/
theorem IsSolution.gaugeTransform (hA : F.IsSolution P A) (hu : u ∈ F.gaugeGroup)
    (hP : ∀ x i, P (F.gaugeTransform u A) x i = (u x)⁻¹ * P A x i * u x) :
    F.IsSolution P (F.gaugeTransform u A) where
  isConnection := hA.isConnection.gaugeTransform hu
  selfDualCurvature_add i x := by
    rw [selfDualCurvature_gaugeTransform (hA.isConnection.1.isDiffAt x) (hu.1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup hu x), hP, ← add_mul, ← mul_add, hA.selfDualCurvature_add,
      mul_zero, zero_mul]

end Boundaryless

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (F) in
/-- The charge of a connection: the second Chern number of the bundle, relative to the ends.  It is
positive for anti-self-dual connections. -/
def charge (A : M → FormSpace) : ℝ := (2 * Real.pi ^ 2)⁻¹ * ∫ x, F.chargeDensity A x ∂T.volume

/-- The charge of a connection of finite energy is the integral of an integrable function. -/
theorem integrable_chargeDensity [BoundarylessManifold I M] (hA : F.IsConnection A)
    (hi : Integrable (F.energyDensity A) T.volume) : Integrable (F.chargeDensity A) T.volume :=
  hi.mono' (continuous_chargeDensity hA).aestronglyMeasurable
    (ae_of_all _ fun x => F.abs_chargeDensity_le A x)

/-- **The energy of a solution**: its charge and the norm of the perturbation. -/
theorem IsSolution.integral_energyDensity [BoundarylessManifold I M] (hA : F.IsSolution P A)
    (hi : Integrable (F.energyDensity A) T.volume) : ∫ x, F.energyDensity A x ∂T.volume =
      4 * Real.pi ^ 2 * F.charge A + ∫ x, ∑ i : Fin 3, ‖P A x i.succ‖ ^ 2 ∂T.volume := by
  have hc := (integrable_chargeDensity hA.isConnection hi).const_mul 2
  have hp : Integrable (fun x => ∑ i : Fin 3, ‖P A x i.succ‖ ^ 2) T.volume := by
    refine (hi.sub hc).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, hA.energyDensity_eq x, add_sub_cancel_right]
  rw [integral_congr_ae (ae_of_all _ hA.energyDensity_eq), integral_add hp hc, integral_const_mul,
    charge]
  field_simp
  ring

/-- The charge does not change under gauge transformations. -/
theorem charge_gaugeTransform [BoundarylessManifold I M] (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) : F.charge (F.gaugeTransform u A) = F.charge A := by
  simp only [charge, fun x => chargeDensity_gaugeTransform (hA.1.isDiffAt x) (hu.1.isSmoothAt x)
    (ne_zero_of_mem_gaugeGroup hu x)]

end FurtherProofs.InstantonKnot.QuaternionBundle
