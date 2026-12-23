/-
Gauge transformations act on the solutions of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SolutionSpace
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The action of gauge transformations

The gauge transformations with bounded derivatives carry bounded connections to bounded connections.
They act on the space of solutions by isometries, and the orbits are the classes of gauge
equivalence.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.boundedGaugeGroup F`: the group.

## Main results

* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.exists_smul_eq_iff`: the orbits are the
  classes of gauge equivalence.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.edist_eq`: the distance of two solutions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace QuaternionBundle

section Group

variable {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T)

instance : Group F.gaugeGroup where
  __ := (inferInstance : Monoid F.gaugeGroup)
  inv u := ⟨fun x => (u.1 x)⁻¹, inv_mem_gaugeGroup u.2⟩
  inv_mul_cancel u := Subtype.ext (funext fun x =>
    inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup u.2 x))

theorem coe_inv_gaugeGroup (u : F.gaugeGroup) (x : M) : (u⁻¹ : F.gaugeGroup).1 x = (u.1 x)⁻¹ := rfl

/-- The gauge transformations with bounded derivatives. -/
def boundedGaugeGroup : Subgroup F.gaugeGroup where
  carrier := {u | ∃ C : ℝ≥0, ∀ x i, ‖F.deriv i u.1 x‖ ≤ C}
  one_mem' := ⟨0, fun x i => by
    have h : F.deriv i (1 : F.gaugeGroup).1 x = 0 := deriv_one
    rw [h, norm_zero, NNReal.coe_zero]⟩
  mul_mem' {u v} hu hv := by
    obtain ⟨C, hC⟩ := hu
    obtain ⟨C', hC'⟩ := hv
    refine ⟨C + C', fun x i => ?_⟩
    have h : F.deriv i (u * v).1 x = F.deriv i u.1 x * v.1 x + u.1 x * F.deriv i v.1 x :=
      deriv_mul (u.2.1.isDiffAt x) (v.2.1.isDiffAt x)
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, u.2.2, v.2.2, mul_one, one_mul]
    exact add_le_add (hC x i) (hC' x i)
  inv_mem' {u} hu := by
    obtain ⟨C, hC⟩ := hu
    refine ⟨C, fun x i => ?_⟩
    have h : (u⁻¹ : F.gaugeGroup).1 = fun x => star (u.1 x) := funext fun x => by
      rw [coe_inv_gaugeGroup, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, u.2.2]
      simp
    rw [h, deriv_star (u.2.1.isDiffAt x), norm_star]
    exact hC x i

end Group

variable [FiniteDimensional ℝ E] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B : M → FormSpace}

/-- Transforms of bounded connections. -/
theorem isField_gaugeTransform [BoundarylessManifold I M] [T2Space M] (g : F.boundedGaugeGroup)
    (hA : F.theory.IsField A) : F.theory.IsField (F.gaugeTransform g.1.1 A) := by
  obtain ⟨hA, K, hK⟩ := hA
  obtain ⟨C, hC⟩ := g.2
  refine ⟨hA.gaugeTransform g.1.2, ∑ _ : Fin 4, (K + C), fun x =>
    (PropertyP.norm_le_sum_norm _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  rw [gaugeTransform_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_inv, g.1.2.2, inv_one, one_mul, mul_one]
    exact (PiLp.norm_apply_le _ i).trans (hK x)
  · rw [norm_mul, norm_inv, g.1.2.2, inv_one, one_mul]
    exact hC x i

/-- Gauge transformations between bounded connections have bounded derivatives. -/
theorem exists_boundedGaugeGroup (hA : F.theory.IsField A) (hB : F.theory.IsField B)
    (h : F.IsGaugeEquivalent A B) : ∃ g : F.boundedGaugeGroup, F.gaugeTransform g.1.1 A = B := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨K, hK⟩ := hA.2
  obtain ⟨K', hK'⟩ := hB.2
  refine ⟨⟨⟨u, hu⟩, (K + K').toNNReal, fun x i => ?_⟩, rfl⟩
  have h1 : F.deriv i u x = u x * F.gaugeTransform u A x i - A x i * u x := by
    rw [gaugeTransform_apply, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x), one_mul, one_mul, add_sub_cancel_left]
  rw [h1]
  refine ((norm_sub_le _ _).trans ?_).trans (Real.le_coe_toNNReal _)
  rw [norm_mul, norm_mul, hu.2, one_mul, mul_one, add_comm]
  exact add_le_add ((PiLp.norm_apply_le _ i).trans (hK x)) ((PiLp.norm_apply_le _ i).trans (hK' x))

end QuaternionBundle

namespace Problem.SolutionSpace

open QuaternionBundle

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ Φ : Type*} [Zero Φ] {P : Problem F.theory Λ Φ}
  {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K]

/-- **Gauge transformations act on solutions.** -/
instance : MulAction F.boundedGaugeGroup (P.SolutionSpace K) where
  smul g z := ⟨(z.parameter, F.gaugeTransform (g⁻¹).1.1 z.field), IsInvariant.mem_solutions z.2
    (isField_gaugeTransform _ z.isSolution.isField) ⟨_, (g⁻¹).1.2, rfl⟩⟩
  one_smul z := SolutionSpace.ext rfl (by
    show F.gaugeTransform ((1 : F.boundedGaugeGroup)⁻¹).1.1 z.field = z.field
    rw [inv_one]
    exact gaugeTransform_one _)
  mul_smul g h z := SolutionSpace.ext (show z.parameter = z.parameter from rfl) (by
    show F.gaugeTransform ((g * h)⁻¹).1.1 z.field =
      F.gaugeTransform (g⁻¹).1.1 (F.gaugeTransform (h⁻¹).1.1 z.field)
    rw [mul_inv_rev, ← gaugeTransform_mul (h⁻¹).1.2 (g⁻¹).1.2]
    rfl)

@[simp]
theorem parameter_smul (g : F.boundedGaugeGroup) (z : P.SolutionSpace K) :
    (g • z).parameter = z.parameter := rfl

theorem field_smul (g : F.boundedGaugeGroup) (z : P.SolutionSpace K) :
    (g • z).field = F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.field := rfl

/-- **The orbits are the classes of gauge equivalence.** -/
theorem exists_smul_eq_iff {z w : P.SolutionSpace K} : (∃ g : F.boundedGaugeGroup, g • z = w) ↔
    z.parameter = w.parameter ∧ F.IsGaugeEquivalent z.field w.field := by
  refine ⟨fun ⟨g, hg⟩ => hg ▸ ⟨rfl, _, (g⁻¹).1.2, rfl⟩, fun ⟨h, h'⟩ => ?_⟩
  obtain ⟨g, hg⟩ := exists_boundedGaugeGroup z.isSolution.isField w.isSolution.isField h'
  exact ⟨g⁻¹, SolutionSpace.ext h
    ((congrArg (F.gaugeTransform · z.field) (funext fun x => inv_inv _)).trans hg)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Λ]

omit [BoundarylessManifold I M] [T2Space M] [P.IsInvariant K] in
/-- The distance of two solutions. -/
theorem edist_eq (z w : P.SolutionSpace K) : edist z w = max (edist z.parameter w.parameter)
    (max (eLpNorm (fun x => z.field x - w.field x) 2 T.volume)
      (eLpNorm (fun x => z.field x - w.field x) 4 T.volume)) := by
  rw [edist_def, MetricFrame.sectionDist_eq]
  exact (z.isSolution.isField.1.1.stronglyMeasurable.sub
    w.isSolution.isField.1.1.stronglyMeasurable).aestronglyMeasurable

instance : IsIsometricSMul F.boundedGaugeGroup (P.SolutionSpace K) where
  isometry_smul g z w := by
    have h (p : ℝ≥0∞) : eLpNorm (fun x => (g • z).field x - (g • w).field x) p T.volume =
        eLpNorm (fun x => z.field x - w.field x) p T.volume := by
      refine eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)
      rw [field_smul, field_smul]
      exact norm_gaugeTransform_sub_gaugeTransform (u := fun x => (g.1.1 x)⁻¹)
        ((inv_mem_gaugeGroup g.1.2).2 x) z.field w.field
    rw [edist_eq, edist_eq, h, h, parameter_smul, parameter_smul]

end Problem.SolutionSpace

end FurtherProofs.InstantonKnot
