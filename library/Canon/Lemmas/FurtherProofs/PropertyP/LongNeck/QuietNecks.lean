/-
The energy of solutions on long necks with finitely many critical classes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietSlices

/-!
# Slice terms with a quiet system of flat connections

Let the slice term on a neck have a quiet system of flat connections.  Then it is bounded on necks,
so that the charge bounds the energy of solutions on manifolds with long necks.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.exists_isBoundedOnNecks`: the term is bounded
  on necks.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
  {G κ : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}

/-- **The term is bounded on necks** if it has a quiet system of flat connections. -/
theorem SliceTerm.IsQuietSystem.exists_isBoundedOnNecks {S : SliceTerm hf q}
    {x : κ → Fin 3 → N → ℍ[ℝ]} (h : S.IsQuietSystem x) (ht : IsTwist f q) :
    ∃ ε > 0, ∃ D : ℝ≥0, S.IsBoundedOnNecks ε D := by
  obtain ⟨ε, hε, δ, hδ, K, H⟩ := h.exists_near_Icc
  refine ⟨ε, hε, S.exists_isBoundedOnNecks ht (X := range x) (r := δ) (K := |K|)
    (forall_mem_range.2 fun k => ⟨(h.isCritical k).1, fun i y => by rw [h.toFun_eq_zero]; rfl⟩) hδ
      fun O B a b hO hab habO hB hB0 hE t htab => ?_⟩
  obtain ⟨k, w, -, hw, hk⟩ := H B a b (by linarith [htab.1, htab.2])
    (isSlowSolution_Icc hO habO hB hB0 hE)
  refine ⟨x k, mem_range_self k, w t, hw t, fun i y => ((hk t htab).norm_sub_le i y).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)))⟩
  rw [abs_of_nonneg (by linarith [htab.1]), abs_of_nonpos (by linarith [htab.2]), neg_sub]
  rcases min_choice (t - a) (b - t) with h1 | h1 <;> rw [h1]
  · exact le_add_of_nonneg_right (Real.exp_pos _).le
  · exact le_add_of_nonneg_left (Real.exp_pos _).le

end FurtherProofs.PropertyP
