/-
Sections over open parts of an orbifold agree near closed sets with smooth sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Extension of sections over orbifolds

A section which is smooth over an open set agrees near a closed part of it with a section that is
smooth everywhere: multiply by a cutoff.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isSmooth_eventuallyEq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- A section over an open set agrees near a closed part of it with a smooth section. -/
theorem MetricBundle.exists_isSmooth_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] [T2Space X] {n : ℕ} {T : MetricFrame I X n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {C O : Set X} (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) {w : X → V}
    (hw : ∀ x ∈ O, F.IsSmoothAt w x) : ∃ f, F.IsSmooth f ∧ ∀ x ∈ C, f =ᶠ[𝓝 x] w := by
  have : LocallyCompactSpace X := OrbifoldSpace.locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := OrbifoldSpace.sigmaCompactSpace_quotient I X
  obtain ⟨U, hU, hCU, hUO⟩ := normal_exists_closure_subset hC hO hCO
  obtain ⟨θ, hθ, hθ1, hθ0, -⟩ := exists_isSmoothFunction_one_nhds I hC
    (hCU.trans (interior_maximal subset_closure hU))
  refine ⟨fun x => θ x • w x, isSmooth_iff.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ O
    · exact (hw x hx).smul (hθ.isSmoothFunctionAt x)
    · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hUO h)] with y hy
      rw [hθ0 _ hy, zero_smul, Pi.zero_apply]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hθ1 x hx] with y hy
    rw [hy, one_smul]

end FurtherProofs.Orbifold
