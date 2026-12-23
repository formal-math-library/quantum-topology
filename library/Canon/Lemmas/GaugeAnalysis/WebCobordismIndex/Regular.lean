/-
The index of a regular triple on a cobordism.
-/
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Unique

/-!
# The index at a regular instanton

The linearised operator of a regular triple is onto, so its index is the dimension of its kernel,
the space of the exponentially decaying solutions of the linearised equation.

## Main results

* `InstantonWeb.CylinderCobordism.HasIndex.eq_finrank`.
-/

open scoped Manifold ContDiff
open Set Module GaugeAnalysis.WebCobordismIndex

noncomputable section

namespace InstantonWeb.CylinderCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S₄ : Set (ℝ × M)} {S U w S' U' w' : Set M}
  {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃}
  {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'}
  {U₄ w₄ : Set (ℝ × M)} {X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄} {T : X.Triple} {d : ℤ}

/-- **The index at a regular instanton is the dimension of the kernel** of the linearised operator,
the space of the solutions of the linearised equation that decay at the ends. -/
theorem HasIndex.eq_finrank (h : X.HasIndex T d) (hr : X.IsRegular T) :
    d = finrank ℝ (Submodule.span ℝ {u | u ∈ X.variations T ∧ X.SolvesLinearized T u 0}) := by
  obtain ⟨hT, k, m, u, z, rfl, hli, hker, hspan, hz, hex⟩ := h
  obtain rfl : m = 0 := card_eq_of_existsUnique_span (image X hT) (zero_mem_obstructions X) z
    ![] hz (fun j => j.elim0) hex fun y hy => ⟨0, by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      exact hr y hy, fun _ _ => Subsingleton.elim _ _⟩
  have hs : Submodule.span ℝ {u | u ∈ X.variations T ∧ X.SolvesLinearized T u 0} =
      Submodule.span ℝ (range u) :=
    le_antisymm (Submodule.span_le.2 fun r hr => hspan r hr.1 hr.2)
      (Submodule.span_mono (range_subset_iff.2 hker))
  rw [hs, finrank_span_eq_card hli, Fintype.card_fin]
  simp

end InstantonWeb.CylinderCobordism

end
