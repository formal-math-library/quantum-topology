/-
First lemmas: cylinders over products.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification

/-!
# Cylinders over products: first lemmas

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.trans`: identifications compose.
-/

open scoped Manifold ContDiff
open Set Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear
  NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {N : Type*} [TopologicalSpace N] [ChartedSpace H₁ N]
  [IsManifold I₁ ∞ N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H₂ Q]
  [IsManifold I₂ ∞ Q]

/-- Identifications compose. -/
theorem IsIdentification.trans {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ N n}
    {T₂ : MetricFrame I₂ Q n} {i : OpenPartialHomeomorph Q N} {j : OpenPartialHomeomorph N M}
    (h : T₂.IsIdentification T₁ i) (h' : T₁.IsIdentification T j) :
    T₂.IsIdentification T (i.trans j) where
  contMDiffOn := h'.contMDiffOn.comp' h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp' h'.contMDiffOn_symm
  mfderiv_frame m x hx := by
    have h1 := mfderiv_comp x ((h'.contMDiffAt hx.2).mdifferentiableAt (by simp))
      ((h.contMDiffAt hx.1).mdifferentiableAt (by simp))
    refine (congrArg (fun L : TangentSpace I₂ x →L[ℝ] TangentSpace I (j (i x)) =>
      L (T₂.frame m x)) h1).trans ?_
    exact (congrArg (mfderiv I₁ I j (i x)) (h.mfderiv_frame m x hx.1)).trans
      (h'.mfderiv_frame m (i x) hx.2)

end FurtherProofs.InstantonKnot.MetricFrame
