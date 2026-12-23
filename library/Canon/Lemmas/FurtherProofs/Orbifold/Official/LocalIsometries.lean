/-
Isometries of bifolds as isometries of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LiftMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GramMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsomorphismLifts

/-!
# Isometries of bifolds

An isometry of Riemannian bifolds near a point is an isometry of their orbifolds there, if it keeps
the orientation.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isIsometry_restrOpen`
-/

open scoped Manifold Topology Matrix
open Set Filter InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S : Set M} {A : BifoldAtlas n I M S}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [LindelofSpace M'] [T2Space M'] {S' : Set M'} {A' : BifoldAtlas n I' M' S'} {g : BifoldMetric A}
  {g' : BifoldMetric A'} {j : OpenPartialHomeomorph (Bifold A') (Bifold A)}

/-- In coordinates near a regular point a lift of an isometry keeps the Gram matrices. -/
private theorem exists_eventuallyEq {x : Bifold A'} {e : OpenPartialHomeomorph (Over A') (Over A)}
    (he : OrbifoldSpace.IsLift (I' := 𝓘(ℝ, Coord n)) (I := 𝓘(ℝ, Coord n)) j x e) {y : Over A'}
    (hy : y ∈ e.source) (hr : y ∈ (regular : Set (Over A')))
    (h : g'.IsIsometryAt g j (proj y : Bifold A')) : ∃ ψ : Coord n → Coord n,
      ψ y.coord = (e y).coord ∧ DifferentiableAt ℝ ψ y.coord ∧
        e ∘ Over.mk y.index =ᶠ[𝓝 y.coord] Over.mk (e y).index ∘ ψ ∧
          (jacobian ψ y.coord)ᵀ * g.gram (e y).index (ψ y.coord) * jacobian ψ y.coord =
            g'.gram y.index y.coord := by
  obtain ⟨ψ, hψ, hψd, hc⟩ := h.exists_lift y.coord_mem (chart_coord y) (e y).coord_mem
    ((chart_coord (e y)).trans (he.proj_apply hy))
  refine ⟨ψ, hψ, hψd.contMDiffAt.contDiffAt.differentiableAt (by simp), ?_, hc.self_of_nhds.2⟩
  obtain ⟨W, hW, hi⟩ : ∃ W ∈ 𝓝 (e y), InjOn (proj : Over A → Bifold A) W :=
    (he.mem_regular_iff hy).2 hr
  have h1 : Tendsto (Over.mk y.index) (𝓝 y.coord) (𝓝 y) := by
    rw [y.nhds_eq]
    exact tendsto_map
  have h2 : Tendsto (Over.mk (e y).index ∘ ψ) (𝓝 y.coord) (𝓝 (e y)) := by
    rw [(e y).nhds_eq]
    exact tendsto_map.comp (hψ ▸ hψd.contMDiffAt.continuousAt)
  filter_upwards [hc, h1.eventually (e.open_source.mem_nhds hy), h2.eventually hW,
    ((e.continuousAt hy).tendsto.comp h1).eventually hW,
    (A'.isOpen_domain y.index).mem_nhds y.coord_mem, hψd.contMDiffAt.continuousAt.eventually
      ((A.isOpen_domain (e y).index).mem_nhds (hψ ▸ (e y).coord_mem))] with r h3 h4 h5 h6 h7 h8
  refine hi h6 h5 ((he.proj_apply h4).trans ((congrArg j (proj_mk h7)).trans ?_))
  exact h3.1.symm.trans (proj_mk h8).symm

/-- **Isometries of bifolds near a point** are isometries of the orbifolds there, if they keep the
orientation. -/
theorem exists_isIsometry_restrOpen (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (ho' : A'.IsOriented) (hA' : ∀ i, Convex ℝ (A'.domain i))
    (hj : (metricFrame g' ho' hA').IsPositive (metricFrame g ho hA) j) {x : Bifold A'}
    (hx : g'.IsIsometryAt g j x) : ∃ (O : Set (Bifold A')) (hO : IsOpen O), x ∈ O ∧
      (metricFrame g' ho' hA').IsIsometry (metricFrame g ho hA) (j.restrOpen O hO) := by
  obtain ⟨O, hO', hO, hxO⟩ := eventually_nhds_iff.1 hx.eventually
  refine ⟨O, hO, hxO, fun y hy => ?_⟩
  obtain ⟨e, he⟩ := exists_isLift_of_isIsoAt hy (hO' y hy.2).isIsoAt
  refine ⟨e, he, he.contMDiffOn, he.contMDiffOn_symm, fun z hz => ⟨_, he.derivMatrix_mem
    (T := metricFrame g ho hA) (T' := metricFrame g' ho' hA') (fun z hz hr => ?_) hz,
      InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ e z⟩⟩
  obtain ⟨ψ, hψ, hψd, hc, hG⟩ := exists_eventuallyEq he hz hr (hO' _ (he.proj_mem_source hz).2)
  have h1 := Over.mk_coord z
  have h2 := Over.coord_mem (e z)
  rw [← hψ] at h2
  obtain ⟨R, -, hR, h2⟩ := (hasGram g' ho' hA' (Over.coord_mem z)).exists_matrix (f := e)
    (hasGram g ho hA h2)
    (h1.symm ▸ (he.contMDiffAt hz).mdifferentiableAt (by simp))
    (((Over.contMDiffOn_mk _).contMDiffAt ((A'.isOpen_domain _).mem_nhds
      (Over.coord_mem z))).mdifferentiableAt (by simp)) hψd
    (((Over.contMDiffOn_mk _).contMDiffAt ((A.isOpen_domain _).mem_nhds
      h2)).mdifferentiableAt (by simp)) hc
  rw [h1] at h2
  have h3 : (metricFrame g' ho' hA').cover.derivMatrix (metricFrame g ho hA).cover e z = R :=
    (metricFrame g ho hA).cover.eq_of_sum_smul_frame_eq fun a =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ e z a).symm.trans (h2 a)
  have h4 := (hj.restrOpen hO).det_pos he hz
  rw [h3] at h4 ⊢
  have h5 := congrArg Matrix.det (hR hG)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h5
  exact Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 (hR hG), by nlinarith⟩

end FurtherProofs.Orbifold.Official
