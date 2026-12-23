/-
Every point of the chart of a numbered graph has a stable map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinRoots
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModelLaws

/-!
# The points of the chart of a graph have stable maps

The polar maps that belong to the vectors at the vertices have their branch points in the unit disc.
So they have roots over the outside of a smaller disc, along which they are glued.

## Main results

* `GromovWitten.VertexModel.IsComplete.exists_isRoots`: the roots.
* `GromovWitten.FixedMaps.exists_isChartMap`: the stable maps.
-/

open Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten

/-- The polar map of a vector has roots, with its root vectors as velocities, over the outside of
every disc that contains the branch points. -/
theorem VertexModel.IsComplete.exists_isRoots {g n m r k : ℕ} {μ : Fin k → ℕ}
    {X : VertexModel g n m r μ} (hX : X.IsComplete) {x P t} (h : X.IsMap x P t) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ b ∈ X.branch x, ‖b‖ < ρ) : ∃ D, P.IsRoots ρ⁻¹ D ∧ ∀ i, curveDeriv (D i) 0 1 = t i := by
  classical
  obtain ⟨D, hD⟩ := (hX.isStable h).exists_isRoots hρ fun q hq hq' => by
    obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.1
      (hX.branchPoints_eq h ▸ Multiset.mem_filter.2 ⟨hq, hq'⟩)
    exact coe_mem_sphereDisc.2 (hb b hb')
  exact hD.exists_curveDeriv_eq (inv_pos.2 hρ) (hX.isRootVector h)

namespace FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d}

/-- The branch points of a point of the chart lie in a disc that is smaller than the unit disc. -/
theorem GraphChart.exists_norm_lt (y : GraphChart Γ hd) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ v, ∀ z ∈ (graphModel Γ hd v).branch (y.1 v), ‖z‖ < ρ := by
  refine Eventually.exists (f := 𝓝[<] 1) (.and ?_ (.and eventually_mem_nhdsWithin
    (eventually_all.2 fun v => (eventually_all_finite (Multiset.finite_toSet _)).2 fun z hz => ?_)))
  · exact nhdsWithin_le_nhds (eventually_gt_nhds one_pos)
  · exact nhdsWithin_le_nhds (eventually_gt_nhds ((y.2 v).2 z hz))

/-- **Every point of the chart** of a graph has a stable map. -/
theorem exists_isChartMap (y : GraphChart Γ hd) : ∃ f, IsChartMap y f := by
  have hΓ (v) : (graphModel Γ hd v).IsComplete := isComplete_graphModel hd
  choose P t hP using fun v => (hΓ v).exists_isMap (y.1 v) (y.2 v).1
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := y.exists_norm_lt
  choose D hD ht using fun v => (hΓ v).exists_isRoots (hP v) hρ0 (hρ v)
  obtain ⟨f, j, h⟩ := exists_isGraphGlued_of_isStable Γ hd ((one_lt_inv₀ hρ0).2 hρ1) hD
    fun v => (hΓ v).isStable (hP v)
  exact ⟨f, P, t, _, D, j, (one_lt_inv₀ hρ0).2 hρ1, hP, hD, ht, h⟩

end FixedMaps

end GromovWitten
