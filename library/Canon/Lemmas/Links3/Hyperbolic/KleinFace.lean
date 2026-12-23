import Canon.Published3.Hyperbolic.KleinPolyhedron
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact faces of polyhedra in the Klein model

A face of a convex polyhedron of hyperbolic space is compact exactly when it has no point at
infinity, that is, when its plane contains no point of the unit sphere that satisfies the
inequalities of the polyhedron.

## Main results

* `Published3.Links.inner_ne_of_isCompact`: a compact face has no point at infinity.
* `Published3.Links.isCompact_face`: a face without a point at infinity is compact.
-/

open Set Filter Topology Metric

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Set (E × ℝ)} {q : E × ℝ}

/-- A compact face that is not empty has no point at infinity. -/
theorem inner_ne_of_isCompact (h : IsCompact {x ∈ KleinModel.polyhedron A | inner ℝ q.1 x = q.2})
    {y : E} (hy : y ∈ KleinModel.polyhedron A) (hyq : inner ℝ q.1 y = q.2) {u : E} (hu : ‖u‖ = 1)
    (hA : ∀ p ∈ A, inner ℝ p.1 u ≤ p.2) : inner ℝ q.1 u ≠ q.2 := by
  intro huq
  have h1 : Tendsto (fun t : ℝ => (1 - t) • y + t • u) (𝓝[<] 1) (𝓝 u) := by
    have h2 : Continuous fun t : ℝ => (1 - t) • y + t • u := by fun_prop
    simpa using (h2.tendsto 1).mono_left nhdsWithin_le_nhds
  refine (hu ▸ (h.isClosed.mem_of_tendsto h1 ?_).1.1 : (1 : ℝ) < 1).false
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ⟨h0, h1⟩
  refine ⟨⟨?_, fun p hp => ?_⟩, ?_⟩
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_pos.2 h1).le, Real.norm_of_nonneg h0.le, hu]
    nlinarith [hy.1]
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [hy.2 p hp, hA p hp]
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hyq, huq]
    ring

/-- A face without a point at infinity is compact. -/
theorem isCompact_face [FiniteDimensional ℝ E]
    (h : ∀ x, ‖x‖ = 1 → (∀ p ∈ A, inner ℝ p.1 x ≤ p.2) → inner ℝ q.1 x ≠ q.2) :
    IsCompact {x ∈ KleinModel.polyhedron A | inner ℝ q.1 x = q.2} := by
  have h1 : {x ∈ KleinModel.polyhedron A | inner ℝ q.1 x = q.2} =
      closedBall 0 1 ∩ ((⋂ p ∈ A, {x | inner ℝ p.1 x ≤ p.2}) ∩ {x | inner ℝ q.1 x = q.2}) := by
    ext x
    simp only [KleinModel.polyhedron, mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff,
      mem_iInter]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1.le, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨?_, h2⟩, h3⟩⟩
    exact lt_of_le_of_ne h1 fun h4 => h x h4 h2 h3
  rw [h1]
  refine (isCompact_closedBall 0 1).inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_biInter fun p _ => isClosed_le (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

end Published3.Links
