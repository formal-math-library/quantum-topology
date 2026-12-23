/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Capping
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Points

/-!
# A disc with marked points inside it

A marked surface with marked points inside a coordinate disc is the glueing of the surface with the
centre of the disc for these points, and of the sphere which caps the disc, marked at its pole and
at these points.

## Main definitions and results

* `FarTopology.ConformalBlocks.CapModel.sphere`: the sphere with the marked points.
* `FarTopology.ConformalBlocks.CapChart.exists_glueing_withPoints`: the glueing data.
-/

open Set Function Filter Metric BordismB BordismB.MarkedSurface Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace CapModel

variable (κ : CapModel)

/-- The first direction of the disc at the points of the sphere which caps it. -/
def innerRay (y : (standardSphere 1).surface.carrier) :
    Module.RaySpace (TangentSpace (𝓡 2) y) := by
  classical
  exact if h : y ≠ standardPoint 1 0 ∧ invFunOn κ.opening (ball 0 1) y ∈ ball 0 1 then
    Module.Ray.map (((κ.isLocalDiffeomorphAt_opening _ h.2).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv) (planeRay 0)
  else (standardSphere 1).ray (standardNumbering 1 0)

/-- **The sphere which caps a disc**, marked at its centre and at the points of the disc in `P`. -/
def sphere (P : Finset E2) : MarkedSurface :=
  (standardSphere 1).withPoints (by
    classical exact insert (standardPoint 1 0) (P.image κ.opening)) κ.innerRay

/-- The centre. -/
def point (P : Finset E2) : (κ.sphere P).points :=
  ⟨standardPoint 1 0, by classical exact Finset.mem_insert_self _ _⟩

/-- The marked points of the sphere. -/
theorem mem_points_sphere {P : Finset E2} {y : (standardSphere 1).surface.carrier} :
    y ∈ (κ.sphere P).points ↔ y = standardPoint 1 0 ∨ ∃ x ∈ P, κ.opening x = y := by
  classical exact Finset.mem_insert.trans (or_congr Iff.rfl Finset.mem_image)

/-- The direction at the pole. -/
theorem innerRay_standardPoint :
    κ.innerRay (standardPoint 1 0) = (standardSphere 1).ray (standardNumbering 1 0) := by
  classical exact dif_neg fun h => h.1 rfl

/-- The direction at a point of the disc. -/
theorem innerRay_opening {x : E2} (hx : ‖x‖ < 1)
    (A : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (κ.opening x))
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) κ.opening x v) :
    κ.innerRay (κ.opening x) = Module.Ray.map A (planeRay 0) := by
  classical
  have hx' : x ∈ ball (0 : E2) 1 := mem_ball_zero_iff.2 hx
  have hinv : invFunOn κ.opening (ball 0 1) (κ.opening x) = x :=
    κ.bijOn_opening.injOn.leftInvOn_invFunOn hx'
  refine (dif_pos ⟨κ.bijOn_opening.mapsTo hx', by rwa [hinv]⟩).trans ?_
  induction planeRay 0 using Module.Ray.ind with
  | h v hv =>
    refine (Module.Ray.map_apply _ v hv).trans (Eq.trans ?_ (Module.Ray.map_apply _ v hv).symm)
    congr 1
    exact (congrArg (fun z => (mfderiv (𝓡 2) (𝓡 2) κ.opening z : E2 →L[ℝ] E2) v) hinv).trans
      (hA v).symm

end CapModel

namespace CapChart

variable {X : MarkedSurface} (φ : CapChart X) (κ : CapModel)

/-- **A disc with marked points inside it**: the surface is the glueing of itself, with the centre
for these points, and the sphere which caps the disc. -/
theorem exists_glueing_withPoints {P : Finset E2} (hP : ∀ x ∈ P, ‖x‖ < 1)
    {r : ∀ y : X.surface.carrier, Module.RaySpace (TangentSpace (𝓡 2) y)}
    (hr : ∀ y : X.points, r y = X.ray y)
    (hr' : ∀ x, ‖x‖ < 1 → ∃ A : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (φ.toFun x),
      (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) φ.toFun x v) ∧ Module.Ray.map A (planeRay 0) = r (φ.toFun x))
    {B Y : Finset X.surface.carrier} (hB : ∀ y, y ∈ B ↔ y = φ.toFun 0 ∨ y ∈ X.points)
    (hY : ∀ y, y ∈ Y ↔ (∃ x ∈ P, φ.toFun x = y) ∨ y ∈ X.points) (b : (X.withPoints B r).points)
    (hb : b.1 = φ.toFun 0) :
    ∃ (c : _) (G : ((X.withPoints B r).union (κ.sphere P)).Glueing (sumInl _ _ b)
        (sumInr _ _ (κ.point P)) c (X.withPoints Y r)),
      G.collapse = φ.collapse κ ∧ range G.seam = φ.toFun '' Metric.sphere 0 1 := by
  obtain ⟨b, hbB⟩ := b
  obtain rfl : b = φ.toFun 0 := hb
  obtain ⟨c, G, hG, hs⟩ := φ.exists_glueing κ
  have hsub : φ.toFun '' Metric.sphere 0 1 ⊆ φ.toFun '' ball 0 4 :=
    image_mono (sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num)))
  have hmiss : ∀ {y}, y ∈ X.points → y ∉ φ.toFun '' ball 0 4 := by
    rintro _ hy ⟨x, hx, rfl⟩
    exact φ.notMem_points x hx hy
  have hoff : ∀ {x : E2}, ‖x‖ < 1 → φ.toFun x ∉ φ.toFun '' Metric.sphere 0 1 := by
    rintro x hx ⟨z, hz, he⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have := φ.injOn (mem_ball_zero_iff.2 (by rw [hz]; norm_num))
      (mem_ball_zero_iff.2 (hx.trans (by norm_num))) he
    exact hx.ne (this ▸ hz)
  have hpts : ∀ y, y ∈ Y ↔ y ∉ range G.seam ∧
      G.collapse y ∈ B.disjSum (κ.sphere P).points := fun y => by
    rw [hs, hG]
    refine ⟨fun hy => ?_, fun ⟨hy, hc⟩ => ?_⟩
    · rcases (hY y).1 hy with ⟨x, hx, rfl⟩ | hy
      · refine ⟨hoff (hP x hx), ?_⟩
        rw [φ.collapse_of_lt_one κ (hP x hx)]
        exact Finset.inr_mem_disjSum.2 (κ.mem_points_sphere.2 (Or.inr ⟨x, hx, rfl⟩))
      · refine ⟨fun h => hmiss hy (hsub h), ?_⟩
        rw [φ.collapse_of_notMem κ (hmiss hy)]
        exact Finset.inl_mem_disjSum.2 ((hB y).2 (Or.inr hy))
    · have hinj := G.bijOn_collapse.injOn
      have hmaps := G.bijOn_collapse.mapsTo
      rw [hs, hG] at hinj hmaps
      rcases hv : φ.collapse κ y with a | a <;> rw [hv] at hc
      · rcases (hB a).1 (Finset.inl_mem_disjSum.1 hc) with rfl | ha
        · exact (hmaps hy (Or.inl hv)).elim
        · exact (hY y).2 (Or.inr (hinj (fun h => hmiss ha (hsub h)) hy
            ((φ.collapse_of_notMem κ (hmiss ha)).trans hv.symm) ▸ ha))
      · rcases κ.mem_points_sphere.1 (Finset.inr_mem_disjSum.1 hc) with rfl | ⟨x, hx, rfl⟩
        · exact (hmaps hy (Or.inr hv)).elim
        · exact (hY y).2 (Or.inl ⟨x, hx, hinj (hoff (hP x hx)) hy
            ((φ.collapse_of_lt_one κ (hP x hx)).trans hv.symm)⟩)
  refine ⟨c, {
    isGlueingMap := ?_
    seam := G.seam
    collapse := G.collapse
    injective_seam := G.injective_seam
    collapse_seam := G.collapse_seam
    bijOn_collapse := G.bijOn_collapse
    contMDiffOn_collapse := G.contMDiffOn_collapse
    preservesAt_collapse := G.preservesAt_collapse
    exists_polar := G.exists_polar
    continuous_pinch := G.continuous_pinch
    mem_points_iff := hpts
    ray_eq := ?_
    lagrangian_eq := G.lagrangian_eq }, hG, hs⟩
  · obtain ⟨hpq, A, hA, hAo, hAr⟩ := G.isGlueingMap
    refine ⟨fun h => hpq (Subtype.ext (congrArg Subtype.val h :)), A, hA, hAo, ?_⟩
    refine (congrArg c ?_).trans (hAr.trans κ.innerRay_standardPoint.symm)
    change r (φ.toFun 0) = φ.base.ray φ.point
    obtain ⟨D, hD, hDr⟩ := hr' 0 (by simp)
    rw [← hDr, φ.ray_point]
    induction planeRay 0 using Module.Ray.ind with
    | h v hv =>
      refine (Module.Ray.map_apply _ v hv).trans (Eq.trans ?_ (Module.Ray.map_apply _ v hv).symm)
      congr 1
      exact hD v
  · rintro ⟨y, hy⟩ ⟨x, hx⟩ hyx
    change G.collapse y = x at hyx
    rcases (hY y).1 hy with ⟨z, hz, rfl⟩ | hyX
    · have hz1 := hP z hz
      have hz4 : z ∈ ball (0 : E2) 4 := mem_ball_zero_iff.2 (hz1.trans (by norm_num))
      have hyG : φ.toFun z ∉ range G.seam := by
        rw [hs]
        exact hoff hz1
      obtain ⟨D, hD, -⟩ := G.preservesAt_collapse (φ.toFun z) hyG
      obtain ⟨A, hA, hAr⟩ := hr' z hz1
      have hev : G.collapse ∘ φ.toFun =ᶠ[𝓝 z] Sum.inr ∘ κ.opening := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz1 : z ∈ ball (0 : E2) 1)]
          with w hw
        exact (congrFun hG _).trans (φ.collapse_of_lt_one κ (mem_ball_zero_iff.1 hw))
      have hDA : ∀ v, D (A v) = mfderiv (𝓡 2) (𝓡 2) κ.opening z v := fun v => by
        rw [hD, hA]
        refine (mfderiv_comp_apply z ((G.contMDiffAt_collapse hyG).mdifferentiableAt (by simp))
          ((φ.isLocalDiffeomorphAt z hz4).mdifferentiableAt (by simp)) v).symm.trans ?_
        refine (DFunLike.congr_fun hev.mfderiv_eq v).trans ?_
        exact DFunLike.congr_fun (Manifold.mfderiv_inr_comp κ.opening z) v
      obtain rfl : Sum.inr (κ.opening z) = x := hev.eq_of_nhds.symm.trans hyx
      refine ⟨D, hD, ?_⟩
      refine Eq.trans ?_ (κ.innerRay_opening hz1 (A.trans D) hDA).symm
      change Module.Ray.map D (r (φ.toFun z)) = _
      rw [← hAr]
      induction planeRay 0 using Module.Ray.ind with
      | h v hv => rfl
    · have hcy := (congrFun hG y).trans (φ.collapse_of_notMem κ (hmiss hyX))
      obtain rfl : Sum.inl y = x := hcy.symm.trans hyx
      have hyB := φ.mem_base_points.2 (Or.inr hyX)
      obtain ⟨D, hD, hDr⟩ := G.ray_eq ⟨y, hyX⟩ ⟨Sum.inl y, Finset.inl_mem_disjSum.2 hyB⟩ hcy
      refine ⟨D, hD, (congrArg (Module.Ray.map D) (hr ⟨y, hyX⟩)).trans (hDr.trans ?_)⟩
      exact (φ.base_ray_of_mem (x := ⟨y, hyB⟩) hyX).trans (hr ⟨y, hyX⟩).symm

end CapChart

end FarTopology.ConformalBlocks

end
