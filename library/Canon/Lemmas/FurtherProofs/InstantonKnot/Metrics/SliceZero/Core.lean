/-
Zeros of class `L²_1` of the equation with gauge fixing for another metric are smooth.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding

/-!
# The embedding in `L⁴` for another metric

* `FurtherProofs.InstantonKnot.MetricBundle.IsJetField.isEmbedded`: the embedding in `L⁴` for
  another metric.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

namespace MetricBundle.IsJetField

/-- **The embedding in `L⁴` for another metric.** -/
theorem isEmbedded [BoundarylessManifold I M] [T2Space M] {n : ℕ} {T T' : MetricFrame I M n}
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
    {F' : MetricBundle T' W} {Y : M → V →L[ℝ] W} {Z : M → W →L[ℝ] V} {C C' D : ℝ≥0}
    (hY : IsJetField F F' Y C) (hZ : IsJetField F' F Z C') (h : ∀ x p, Z x (Y x p) = p)
    (h' : ∀ x p, Y x (Z x p) = p) (hD : F.IsEmbedded D) :
    F'.IsEmbedded (C * (C * (D * (4 * C' ^ 2)))) := by
  obtain ⟨e, -, he, -, -, hv⟩ := hY.exists_jetEquiv hZ h h'
  intro J
  obtain ⟨J, rfl⟩ := e.surjective J
  have h1 := he (e J)
  rw [e.symm_apply_apply] at h1
  have h2 : ‖J‖ₑ ≤ (4 * C' ^ 2 : ℝ≥0) * ‖e J‖ₑ := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
    exact_mod_cast h1
  rw [eLpNorm_congr_ae (hv J)]
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F.jetValue J) (c := C)
    (ae_of_all _ fun x => (Y x).le_of_opNorm_le (hY.norm_le x) _) 4).trans ?_
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc,
    mul_assoc, mul_assoc]
  exact mul_le_mul_right ((PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le
    (by norm_num) _).trans (mul_le_mul_right ((hD J).trans (mul_le_mul_right h2 _)) _)) _

end MetricBundle.IsJetField

end FurtherProofs.InstantonKnot
