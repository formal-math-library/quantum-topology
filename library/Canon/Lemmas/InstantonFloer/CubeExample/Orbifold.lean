/-
The metrics of all 1-simplices of the example on the 3-sphere, with orbifold charts.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Sphere
import Canon.Lemmas.InstantonFloer.TubeOrbifold

/-!
# The metrics of the example on the 3-sphere

On the 3-sphere a simplex that stays carries the cylinder of the metric of its vertex, as in `ℝ³`.
The orbifold charts of a completed surface of `ℝ × ℝ³` stay close to it, so they are charts of its
image in `ℝ × S³`, and the metric of the edge pulls back to their forms.

## Main definitions and results

* `InstantonFloer.CubeExample.isConeAnglePiMetric_cylinderForm_sphere`: the cylinder of a vertex.
* `InstantonFloer.CubeExample.sphereVertexForm_of_outside`: the metrics of the vertices agree
  outside the ball.
* `InstantonFloer.CubeExample.exists_sphereOrbifold`: the orbifold of a completed surface.
-/

open Set Metric WithLp
open Manifold (IsConeAnglePiMetric blendForm blendForm_apply)
open Manifold.ConeTube
open scoped ContDiff Manifold

noncomputable section

namespace InstantonFloer.CubeExample

/-- The cylinder of the metric of a vertex, as a form on `ℝ × ℝ³`. -/
def stillForm (k : ZMod 3) : ℝ × E₃ → ℝ × E₃ →L[ℝ] ℝ × E₃ →L[ℝ] ℝ :=
  cylinderForm (M := euclideanSpace) (vertexForm k)

/-- The cylinder of the metric of a vertex is smooth off the cylinder over its link. -/
theorem contDiffOn_stillForm (k : ZMod 3) :
    ContDiffOn ℝ ∞ (stillForm k) (univ ×ˢ exampleSet k)ᶜ := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  have h : ContDiffOn ℝ ∞ (coneForm (exampleSet k) exampleRadius) (exampleSet k)ᶜ :=
    contDiffOn_coneForm (k := 1) finrank_euclideanSpace_fin (isRegularZeroSet_exampleSet k)
      (isClosed_exampleSet k) (hasTube_exampleRadius k).1
  have h' : ContDiffOn ℝ ∞ (fun x : ℝ × E₃ => coneForm (exampleSet k) exampleRadius x.2)
      (univ ×ˢ exampleSet k)ᶜ :=
    h.comp contDiff_snd.contDiffOn fun x hx hm => hx ⟨trivial, hm⟩
  exact (contDiffOn_const (c := v.1 * w.1)).add
    ((h'.clm_apply (contDiffOn_const (c := v.2))).clm_apply (contDiffOn_const (c := w.2)))

/-- The cylinder of the metric of a vertex has cone angle `π` along the cylinder over its link in
the 3-sphere. -/
theorem isConeAnglePiMetric_cylinderForm_sphere (k : ZMod 3) :
    IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod (𝓡 3)) (univ ×ˢ (Knot.stereoInv '' exampleSet k))
      (cylinderForm (M := threeSphere) (sphereVertexForm k)) := by
  have h := isConeAnglePiMetric_sphereCylinderForm (G := stillForm k)
    (isConeAnglePiMetric_cylinderForm k) (contDiffOn_stillForm k)
    (isClosed_univ.prod (isClosed_exampleSet k)) fun x hx => norm_le_two_of_mem_exampleSet hx.2
  rwa [prodMap_image_prod, image_id, show sphereCylinderForm (stillForm k) =
    cylinderForm (M := threeSphere) (sphereVertexForm k) from
      funext fun z => sphereCylinderForm_eq_cylinderForm _ k z (Or.inr fun v w => rfl)] at h

/-- Outside the ball the metrics of the vertices agree. -/
theorem sphereVertexForm_of_outside (j k : ZMod 3) {y : S₃}
    (hy : y ∉ Knot.stereoInv '' closedBall 0 1) : sphereVertexForm j y = sphereVertexForm k y := by
  have key : vertexBlend j (y : E₄) = vertexBlend k (y : E₄) := by
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    rw [vertexBlend, vertexBlend, blendForm_apply, blendForm_apply]
    rcases eq_or_ne (poleCutoff y) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · obtain ⟨x, rfl⟩ := exists_stereoInv_eq h0
      rw [Knot.stereoProj_stereoInv, show coneForm (exampleSet j) exampleRadius x =
        coneForm (exampleSet k) exampleRadius x from vertexForm_of_outside j k
          (not_le.1 fun h => hy ⟨x, mem_closedBall_zero_iff.2 h, rfl⟩)]
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    congrArg (fun B : E₄ →L[ℝ] E₄ →L[ℝ] ℝ => B (sphereDiff y v) (sphereDiff y w)) key

/-! ### The orbifold of a completed surface -/

/-- The radius of the tubes is positive. -/
theorem exampleRadius_pos : 0 < exampleRadius := (hasTube_exampleRadius 0).2.1

/-- The map `(t, x) ↦ (t, stereoInv x)` of Euclidean space-time into the cylinder over `S³`. -/
def spaceTimeStereo (z : WithLp 2 (ℝ × E₃)) : ℝ × S₃ := (z.fst, Knot.stereoInv z.snd)

/-- The map is an open embedding. -/
theorem isOpenEmbedding_spaceTimeStereo : Topology.IsOpenEmbedding spaceTimeStereo :=
  (Topology.IsOpenEmbedding.id.prodMap Knot.isOpenEmbedding_stereoInv).comp
    timeSpace.symm.toHomeomorph.isOpenEmbedding

/-- **The orbifold charts around a completed surface** in the cylinder over the 3-sphere. -/
def sphereCharts (j : ZMod 3) (S : Set (ℝ × S₃))
    (hS : S = Prod.map id Knot.stereoInv '' exampleSurface j) :
    ComplementaryLemmas.ConeCharts (ℝ × S₃) S :=
  (TubeOrbifold.orbifold finrank_spaceTime (isRegularZeroSet_exampleTube j)
    (isClosed_exampleTube j) exampleRadius_pos).map isOpenEmbedding_spaceTimeStereo
      (fun z => timeSpace (z.1, Knot.stereoProj z.2)) S
      (fun z => by
        rw [hS]
        exact (Topology.IsOpenEmbedding.id.prodMap
          Knot.isOpenEmbedding_stereoInv).injective.mem_set_image (a := (z.fst, z.snd)))
      fun z hz => by
        rw [hS] at hz
        obtain ⟨x, -, rfl⟩ := hz
        exact Prod.ext rfl (congrArg Knot.stereoInv (Knot.stereoProj_stereoInv x.2))

variable {j : ZMod 3} {S : Set (ℝ × S₃)} (hS : S = Prod.map id Knot.stereoInv '' exampleSurface j)

include hS in
/-- The point of space-time over a point of the surface. -/
theorem timeSpace_mem_exampleTube (x : S) :
    timeSpace (x.1.1, Knot.stereoProj x.1.2) ∈ exampleTube j := by
  obtain ⟨y, hy, e⟩ := hS.subset x.2
  rw [← e]
  show (y.1, Knot.stereoProj (Knot.stereoInv y.2 : E₄)) ∈ exampleSurface j
  rwa [Knot.stereoProj_stereoInv]

/-- The charts around the surface are smooth. -/
theorem contMDiff_sphereCharts (x : S) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ ((sphereCharts j S hS).chart x) := by
  have hc := timeSpace.symm.contDiff.comp (TubeOrbifold.contDiff_orbifold_chart finrank_spaceTime
    (isRegularZeroSet_exampleTube j) (isClosed_exampleTube j) exampleRadius_pos
    ⟨_, timeSpace_mem_exampleTube hS x⟩)
  exact (contMDiff_iff_contDiff.2 hc.fst).prodMk
    (Knot.contMDiff_stereoInv.comp (contMDiff_iff_contDiff.2 hc.snd))

/-- The forms of the charts around the surface are the pullbacks of the metric of the edge. -/
theorem sphereCharts_metric (x : S) {q : ℂ × ℂ} (hq : q.2 ≠ 0) (a b : ℂ × ℂ) :
    (sphereCharts j S hS).metric x q a b = sphereEdgeForm j ((sphereCharts j S hS).chart x q)
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ((sphereCharts j S hS).chart x) q a)
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ((sphereCharts j S hS).chart x) q b) := by
  have hx := timeSpace_mem_exampleTube hS x
  set O := TubeOrbifold.orbifold finrank_spaceTime (isRegularZeroSet_exampleTube j)
    (isClosed_exampleTube j) exampleRadius_pos
  set φ : ℂ × ℂ → ℝ × E₃ := fun q => timeSpace.symm (O.chart ⟨_, hx⟩ q)
  have hd : DifferentiableAt ℝ (O.chart ⟨_, hx⟩) q := (TubeOrbifold.contDiff_orbifold_chart
    finrank_spaceTime (isRegularZeroSet_exampleTube j) (isClosed_exampleTube j) exampleRadius_pos
    ⟨_, hx⟩).differentiable (by simp) q
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ q := by
    have h1 := timeSpace.symm.differentiableAt.comp q hd
    exact h1.fst.mdifferentiableAt.prodMk h1.snd.mdifferentiableAt
  have he : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.map (id : ℝ → ℝ) Knot.stereoInv) (φ q) :=
    mdifferentiableAt_id.prodMap (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
  have hn : ‖(φ q).2‖ ≤ 3 := by
    obtain ⟨y, hy, hyd⟩ := TubeOrbifold.exists_dist_chart_le finrank_spaceTime
      (isRegularZeroSet_exampleTube j) (isClosed_exampleTube j) exampleRadius_pos ⟨_, hx⟩ q
    have h1 := (dist_coords_le (O.chart ⟨_, hx⟩ q) y).2.trans hyd
    have h2 := norm_le_two_of_mem_exampleSurface (mem_exampleTube.1 hy)
    have h3 := norm_le_norm_add_norm_sub' (O.chart ⟨_, hx⟩ q).snd y.snd
    show ‖(O.chart ⟨_, hx⟩ q).snd‖ ≤ 3
    linarith [exampleRadius_le]
  refine (TubeOrbifold.metric_eq_pullback finrank_spaceTime (isRegularZeroSet_exampleTube j)
    (isClosed_exampleTube j) exampleRadius_pos ⟨_, hx⟩ hq a b).trans ?_
  refine (toCylinderForm_symm _ _ _ _).symm.trans ?_
  rw [← mfderiv_timeSpace_symm hd a, ← mfderiv_timeSpace_symm hd b]
  refine (sphereCylinderForm_pullback _ hn _ _).symm.trans ?_
  exact congrArg₂ (fun a b => sphereEdgeForm j (Prod.map id Knot.stereoInv (φ q)) a b)
    (mfderiv_comp_apply q he hφ a).symm (mfderiv_comp_apply q he hφ b).symm

include hS in
/-- **The orbifold of a completed surface** in the cylinder over the 3-sphere: all its charts are
smooth, and their forms are the pullbacks of the metric of the edge. -/
theorem exists_sphereOrbifold : ∃ O : ConeAngleOrbifold (ℝ × S₃) S,
    (∀ x, ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (O.chart x)) ∧
      ∀ x (q : ℂ × ℂ), q.2 ≠ 0 → ∀ a b, O.metric x q a b = sphereEdgeForm j (O.chart x q)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (O.chart x) q a)
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (O.chart x) q b) := by
  have hc : IsClosed S := by
    have he : Topology.IsClosedEmbedding fun x : closedBall (0 : E₃) 2 => Knot.stereoInv x :=
      (Knot.isOpenEmbedding_stereoInv.continuous.comp continuous_subtype_val).isClosedEmbedding
        (Knot.isOpenEmbedding_stereoInv.injective.comp Subtype.val_injective)
    have h := (Topology.IsClosedEmbedding.id.prodMap he).isClosedMap _
      ((isClosed_exampleSurface j).preimage ((continuous_id (X := ℝ)).prodMap
        (continuous_subtype_val (p := (· ∈ closedBall (0 : E₃) 2)))))
    rw [hS]
    convert h using 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hb := mem_closedBall_zero_iff.2 (norm_le_two_of_mem_exampleSurface hx)
      exact ⟨(x.1, ⟨x.2, hb⟩), hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  obtain ⟨O, hO, hOg, -⟩ := (sphereCharts j S hS).exists_orbifold (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (by simp) hc (g := sphereEdgeForm j) (hS ▸ isConeAnglePiMetric_sphereEdgeForm j)
    (contMDiff_sphereCharts hS) fun x q hq =>
      ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext (sphereCharts_metric hS x hq a)
  exact ⟨O, hO, fun x q hq a b => by rw [hOg x q hq]; rfl⟩

end InstantonFloer.CubeExample
