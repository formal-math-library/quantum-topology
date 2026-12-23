/-
Sections over an orbifold and over its regular part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Below
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# Sections over the regular part

The inclusion of the regular part in an orbifold lifts to the sheets of the projection, so sections
over the orbifold restrict to sections over the regular part with the same derivatives.  A smooth
section over the regular part with compact support extends by zero.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isBelow_onRegular`: restrictions.
* `FurtherProofs.Orbifold.MetricBundle.isSmooth_extend`: extensions by zero.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

/-- **Sections over the orbifold restrict to the regular part.** -/
theorem MetricBundle.isBelow_onRegular {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    F.IsBelow F.onRegular val := fun x =>
  ⟨sheetAt x, mem_source_sheetAt x, isSheet_sheetAt x, F.isIdentification_sheet (isSheet_sheetAt x)⟩

/-- **A smooth section with compact support in the regular part, extended by zero.** -/
theorem MetricBundle.isSmooth_extend [T2Space X] [I.Boundaryless] {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {f : RegularPart I X → V} (hf : F.onRegular.IsSmooth f)
    (hc : HasCompactSupport f) : F.IsSmooth (extend val f 0) := by
  refine isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ val '' tsupport f
  · obtain ⟨x, -, rfl⟩ := hx
    rw [← F.isBelow_onRegular.isSmoothAt_comp_iff, extend_comp isOpenEmbedding_val.injective]
    exact hf.isSmoothAt x
  · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [(hc.isCompact.image isOpenEmbedding_val.continuous).isClosed.compl_mem_nhds hx]
      with z hz
    by_cases h : ∃ y : RegularPart I X, y.val = z
    · obtain ⟨y, rfl⟩ := h
      rw [isOpenEmbedding_val.injective.extend_apply]
      exact image_eq_zero_of_notMem_tsupport fun hy => hz ⟨y, hy, rfl⟩
    · exact extend_apply' _ _ _ h

end FurtherProofs.Orbifold
