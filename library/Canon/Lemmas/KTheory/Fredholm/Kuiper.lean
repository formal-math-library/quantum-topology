import Canon.Lemmas.FurtherNotions.FredholmPaths.PointClasses
import Mathlib.Topology.Homotopy.Affine

/-!
# Kuiper's theorem for families

A family of invertible operators of an infinite-dimensional separable real Hilbert space over a
compact space can be contracted to the identity by such families: it is first moved to a family with
values in a finite-dimensional space of operators.

## Main results

* `KTheory.exists_homotopicWith_finiteDimensional`: a map from a compact space to an open subset of
  a normed space can be moved into a subspace of finite dimension.
* `KTheory.homotopicWith_one_of_isUnit`: families of invertible operators over a compact space are
  null-homotopic.
-/

open Topology Set unitInterval

namespace KTheory

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- A map from a compact space to an open subset `U` of a normed space is homotopic in `U` to a map
with values in a subspace of finite dimension. -/
theorem exists_homotopicWith_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) (f : C(Y, E)) (hf : ∀ y, f y ∈ U) : ∃ (F : Submodule ℝ E) (g : C(Y, E)), FiniteDimensional ℝ F ∧
      (∀ y, g y ∈ F) ∧ f.HomotopicWith g fun h => ∀ y, h y ∈ U := by
  classical
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range f.continuous).exists_thickening_subset_open hU
    (range_subset_iff.2 hf)
  obtain ⟨t, -, ht, hft⟩ := (isCompact_range f.continuous).finite_cover_balls hδ
  lift t to Finset E using ht
  let w (y : Y) (a : E) : ℝ := max 0 (δ - dist (f y) a)
  have hw y : 0 < ∑ a ∈ t, w y a := by
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hft (mem_range_self y))
    exact Finset.sum_pos' (fun _ _ => le_max_left _ _)
      ⟨a, ha, lt_max_of_lt_right (sub_pos.2 hya)⟩
  let g : C(Y, E) := ⟨fun y => t.centerMass (w y) id, by
    unfold Finset.centerMass w
    exact (Continuous.inv₀ (by fun_prop) fun y => (hw y).ne').smul (by fun_prop)⟩
  have hg y : g y ∈ Metric.ball (f y) δ := by
    change t.centerMass (w y) id ∈ _
    rw [← Finset.centerMass_filter_ne_zero]
    refine (convex_ball _ _).centerMass_mem (fun _ _ => le_max_left _ _)
      (by rw [Finset.sum_filter_ne_zero]; exact hw y) fun a ha => ?_
    by_contra h
    exact (Finset.mem_filter.1 ha).2 (max_eq_left (by
      rw [id, Metric.mem_ball', not_lt] at h
      exact sub_nonpos.2 h))
  refine ⟨.span ℝ t, g, inferInstance, fun y => ?_, ⟨⟨.affine f g, fun s y => hδU ?_⟩⟩⟩
  · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (Submodule.subset_span ha))
  · refine Metric.mem_thickening_iff.2 ⟨f y, mem_range_self y, ?_⟩
    exact (convex_ball (f y) δ).segment_subset (Metric.mem_ball_self hδ) (hg y) (by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ s.2)

/-- **Kuiper's theorem for families.** Families of invertible operators over a compact space are
null-homotopic. -/
theorem homotopicWith_one_of_isUnit (T : C(Y, RealHilbert →L[ℝ] RealHilbert))
    (hT : ∀ y, IsUnit (T y)) : T.HomotopicWith 1 fun f => ∀ y, IsUnit (f y) := by
  obtain ⟨F, g, hF, hgF, h⟩ := exists_homotopicWith_finiteDimensional Units.isOpen T hT
  obtain ⟨Φ, h₀, h₁, hΦ⟩ :=
    FurtherNotions.exists_contraction .id FurtherNotions.not_finiteDimensional_realHilbert F
  have hg y : IsUnit (g y) := by
    obtain ⟨G⟩ := h
    simpa using G.prop 1 y
  exact h.trans ⟨⟨⟨⟨fun z => Φ (z.1, ⟨⟨g z.2, hgF _⟩, hg _⟩), by fun_prop⟩, fun _ => h₀ _,
    fun _ => h₁ _⟩, fun _ _ => hΦ _⟩⟩

end KTheory
