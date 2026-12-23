/-
The charts of a toric threefold that meet an invariant curve.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.Curves
import Canon.Lemmas.GromovWitten.ToricSpace.Manifold
import Canon.Lemmas.TopologicalVertex.Gluing.Effective

/-!
# The charts that meet an invariant curve

The compact invariant curve of an interior side lies in the charts of its two triangles, and no
other chart meets it.  The first chart contains all points but `∞`, and the second one all but `0`.

## Main results

* `GromovWitten.ToricTriangulation.InteriorSide.eq_source_or_eq_target`
* `GromovWitten.ToricTriangulation.InteriorSide.line_mem_source_iff`
* `GromovWitten.ToricTriangulation.InteriorSide.line_mem_target_iff`
-/

open Set
open scoped OnePoint

namespace GromovWitten.ToricTriangulation.InteriorSide

variable {X : ToricTriangulation} (e : X.InteriorSide) {z : OnePoint ℂ}

/-- The charts that **meet an invariant curve** are those of its two triangles. -/
theorem eq_source_or_eq_target {σ : Fin X.numTriangles} (h : e.line z ∈ (chart σ).source) :
    σ = e.source.1 ∨ σ = e.target.1 := by
  have h1 : e.start ∈ range (X.vertex σ) ∧ e.finish ∈ range (X.vertex σ) := by
    rw [chart_source] at h
    induction z using OnePoint.rec with
    | infty =>
      have h2 := chartMap_mem_piece.1 (h : X.chartMap e.target.1 0 ∈ _)
      rw [← e.vertex_target, ← e.vertex_target_succ]
      exact ⟨by_contra fun h3 => h2 _ h3 rfl, by_contra fun h3 => h2 _ h3 rfl⟩
    | coe u =>
      have h2 := chartMap_mem_piece.1 (h : X.chartMap e.source.1 _ ∈ _)
      exact ⟨by_contra fun h3 => h2 _ h3 (Pi.single_eq_of_ne (by simp) _),
        by_contra fun h3 => h2 _ h3 (Pi.single_eq_of_ne (by simp) _)⟩
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h1
  have hab : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ a = b + 1 := by decide
  obtain rfl | rfl | rfl := hab a b
  · exact absurd (X.vertex_injective e.source.1 (ha.symm.trans hb)) (by simp)
  · exact .inl (congrArg Prod.fst (X.eq_of_vertex_eq (a := (σ, a)) (b := e.source) ha hb))
  · exact .inr (congrArg Prod.fst (X.eq_of_vertex_eq (a := (σ, b)) (b := e.target)
      (hb.trans e.vertex_target.symm) (ha.trans e.vertex_target_succ.symm)))

/-- The chart of the first triangle contains all points of the curve but the last one. -/
theorem line_mem_source_iff : e.line z ∈ (chart e.source.1).source ↔ z ≠ ∞ := by
  rw [chart_source]
  induction z using OnePoint.rec with
  | infty =>
    refine iff_of_false (fun h => ?_) (not_not_intro rfl)
    have h1 := chartMap_mem_piece.1 (h : X.chartMap e.target.1 0 ∈ _) (e.target.2 + 2)
    refine h1 (fun ⟨k, hk⟩ => e.swap.apex_source_notMem ⟨k, hk⟩) rfl
  | coe u => exact iff_of_true (range_chartMap (X := X) _ ▸ ⟨_, rfl⟩) (OnePoint.coe_ne_infty u)

/-- The chart of the second triangle contains all points of the curve but the first one. -/
theorem line_mem_target_iff : e.line z ∈ (chart e.target.1).source ↔ z ≠ (0 : ℂ) := by
  rw [chart_source]
  induction z using OnePoint.rec with
  | infty => exact iff_of_true (range_chartMap (X := X) _ ▸ ⟨_, rfl⟩) (OnePoint.infty_ne_coe 0)
  | coe u =>
    rw [Ne, OnePoint.coe_eq_coe]
    refine ⟨fun h hu => ?_, fun hu => range_chartMap (X := X) _ ▸ ⟨_, (e.chartMap_single hu).symm⟩⟩
    have h1 := chartMap_mem_piece.1 (h : X.chartMap e.source.1 _ ∈ _) _ e.apex_source_notMem
    rw [hu, Pi.single_zero] at h1
    exact h1 rfl

end GromovWitten.ToricTriangulation.InteriorSide
