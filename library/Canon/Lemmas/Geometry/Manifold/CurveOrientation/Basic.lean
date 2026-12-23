import Canon.Geometry.Manifold.CurveOrientation

/-!
# Orientations of a curve: first properties

An orientation is determined by its charts, and even by any orientation contained in it. The
opposite of the opposite orientation is the orientation, and on a nonempty curve the opposite
orientation differs from the orientation. A subset with an orientation is a smooth curve through
each of its points.
-/

open Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {C : Set M}

namespace Manifold

namespace CurveOrientation

/-- Two orientations with the same charts are equal. -/
theorem ext_charts {o o' : CurveOrientation I C} (h : o.charts = o'.charts) : o = o' := by
  cases o
  cases o'
  cases h
  rfl

/-- An orientation whose charts are charts of another orientation is equal to it. -/
theorem eq_of_charts_subset {o o' : CurveOrientation I C} (h : o.charts ⊆ o'.charts) : o = o' :=
  ext_charts (Subset.antisymm h fun γ hγ => o.mem_charts γ (o'.isLocalParam γ hγ)
    fun γ' hγ' s hs t ht hst => o'.isCodirectedAt γ hγ γ' (h hγ') s hs t ht hst)

/-- The opposite of the opposite orientation is the orientation. -/
theorem reverse_reverse (o : CurveOrientation I C) : o.reverse.reverse = o :=
  ext_charts (Set.ext fun γ => by
    change (fun t => γ (- -t)) ∈ o.charts ↔ γ ∈ o.charts
    simp only [neg_neg])

/-- On a nonempty curve the opposite orientation is not the orientation. -/
theorem reverse_ne_self (o : CurveOrientation I C) (hC : C.Nonempty) : o.reverse ≠ o := by
  intro h
  obtain ⟨x, hx⟩ := hC
  obtain ⟨γ, hγ, -⟩ := o.exists_mem x hx
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, one_pos⟩
  have hγ' : γ ∈ o.reverse.charts := by
    rw [h]
    exact hγ
  have hco := o.isCodirectedAt γ hγ _ hγ' 0 h0 0 h0 (by simp)
  refine not_isCodirectedAt_comp_neg ((o.isLocalParam γ hγ).mdifferentiableAt h0)
    ((o.isLocalParam γ hγ).velocity_ne_zero h0) ?_
  rw [neg_zero]
  exact hco

/-- A subset with an orientation is a smooth curve through each of its points. -/
theorem isCurveAt (o : CurveOrientation I C) {x : M} (hx : x ∈ C) :
    IsCurveAt I C x (Ioo (-1) 1) := by
  obtain ⟨γ, hγ, h0⟩ := o.exists_mem x hx
  obtain ⟨harc, U, hU, hCU⟩ := o.isLocalParam γ hγ
  exact ⟨U, hU, γ, h0, harc, hCU⟩

end CurveOrientation

end Manifold
