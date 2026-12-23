/-
Ends of a four-dimensional bifold on which it is a product.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Marked
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Isometry

/-!
# Product ends

Over the times of a product end a Riemannian bifold is the product of the line with a
three-dimensional one.
-/

open scoped Manifold
open GaugeAnalysis GaugeAnalysis.WebProductCylinder

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {A₃ : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ}

/-- **A product end is isometric to the product**: over its times the identity is an isometry from
the product of the line with the three-dimensional bifold. -/
theorem ProductEnd.isIsometryAt_product (e : ProductEnd g g₃ T) (hT : IsOpen T) {p : ℝ × M}
    (hp : p.1 ∈ T) : (metric g₃).IsIsometryAt g id p := by
  obtain ⟨i, x, hx, hxp⟩ := A₃.exists_chart p.2
  refine ⟨(none, i), e.index i, id, timeCons p.1 x, ⟨trivial, hx⟩, Prod.ext rfl hxp, ?_,
    (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, ?_⟩
  · rw [e.domain_index]
    exact ⟨hp, hx⟩
  · filter_upwards [(hT.preimage (PiLp.continuous_apply 2 _ (0 : Fin 4))).mem_nhds hp,
      ((A₃.isOpen_domain i).preimage CylinderModel.spaceProj.continuous).mem_nhds hx] with z hz hzi
    obtain ⟨t, y, rfl⟩ : ∃ t y, timeCons t y = z := ⟨_, _, joinTime_spaceProj z⟩
    refine ⟨e.chart_index i t hz y hzi, ?_⟩
    rw [jacobian_id, Matrix.transpose_one, one_mul, mul_one]
    exact e.gram_index i t hz y hzi

end InstantonWeb
