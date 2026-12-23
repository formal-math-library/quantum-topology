/-
Parametrisations of a surface with edge by the half-plane.
-/
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Knot.GordonLitherland.InwardPush
import Canon.Lemmas.Knot.GordonLitherland.TangentCone

/-!
# Half-plane parameters on a surface with edge

Every point of a surface with edge, on the edge or not, has a chart that flattens the surface onto
a half-plane: at an interior point the chart is moved so that the half-plane contains its image.
The inverse of such a chart, restricted to the plane, is a parametrisation by the half-plane, and
two of them differ by a local diffeomorphism of the half-plane; their unit normals differ by the
sign of its Jacobian determinant.

## Main definitions

* `Knot.EdgeParam F C`: a chart flattening `F` onto a half-plane with edge `C`.
* `Knot.EdgeParam.param`, `Knot.EdgeParam.coord`, `Knot.EdgeParam.dom`, `Knot.EdgeParam.normal`:
  the parametrisation, the parameters of a point, the domain and the unit normal.
* `Knot.EdgeParam.change`: the change of parameters.

## Main results

* `Knot.exists_edgeParam`: every point of the surface has one.
* `Knot.EdgeParam.fderiv_param_comp_change`, `Knot.EdgeParam.normal_change`: the rules of change.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

/-- An interior point of a surface has a chart flattening the surface onto a half-plane whose edge
misses the domain, so the surface is a surface with any closed edge that misses the point. -/
theorem IsSurfaceAt.isSurfaceWithEdgeAt {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (h : IsSurfaceAt F p)
    (hC : IsClosed C) (hp : p ∉ C) : IsSurfaceWithEdgeAt F C p := by
  obtain ⟨φ, hφ, hps, hF⟩ := h
  set c : (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.single 1 (1 - φ p 1) with hc
  have hc0 : c 0 = 0 := by simp [hc]
  have hc1 : c 1 = 1 - φ p 1 := by simp [hc]
  set U : Set (EuclideanSpace ℝ (Fin 3)) := φ.source ∩ φ ⁻¹' {y | φ p 1 - 1 < y 1} ∩ Cᶜ with hU
  have hUo : IsOpen U := (φ.isOpen_inter_preimage
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 3)).continuous)).inter
      hC.isOpen_compl
  set ψ := (φ.restr U).trans (Homeomorph.addRight c).toOpenPartialHomeomorph with hψdef
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) :=
    StructureGroupoid.trans_mem_maximalAtlas
      (restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hUo)
      (addRight_mem_contDiffGroupoid ∞ c)
  have hsrc : ψ.source = φ.source ∩ U := by
    simp [hψdef, hUo.interior_eq]
  have happ : ∀ x, ψ x = φ x + c := fun x => by simp [hψdef]
  have htgt : ∀ y ∈ ψ.target, y - c ∈ φ.target ∧ φ.symm (y - c) ∈ U ∧
      0 < y 1 := fun y hy => by
    have hx : ψ.symm y ∈ φ.source ∩ U := hsrc ▸ ψ.map_target hy
    have he : φ (ψ.symm y) + c = y := by rw [← happ, ψ.right_inv hy]
    have he' : φ (ψ.symm y) = y - c := eq_sub_of_add_eq he
    refine ⟨he' ▸ φ.map_source hx.1, by rw [← he', φ.left_inv hx.1]; exact hx.2, ?_⟩
    have h1 : φ p 1 - 1 < φ (ψ.symm y) 1 := hx.2.1.2
    have h2 : φ (ψ.symm y) 1 + c 1 = y 1 := by
      conv_rhs => rw [← he]
      rw [PiLp.add_apply]
    linarith [hc1]
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · rw [hsrc]
    exact ⟨hps, ⟨hps, show φ p 1 - 1 < φ p 1 by linarith⟩, hp⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
      have hx' : x ∈ φ.source ∩ U := hsrc ▸ hx
      have h0 : φ x 0 = 0 := chart_mem_of_mem hF hx'.1 hxF
      refine ⟨ψ.map_source hx, ?_, (htgt _ (ψ.map_source hx)).2.2.le⟩
      rw [happ, PiLp.add_apply, h0, hc0, add_zero]
    · rintro y ⟨hy, hy0, -⟩
      obtain ⟨ht, hU', -⟩ := htgt y hy
      have hmem : y - c ∈ φ '' (φ.source ∩ F) := by
        rw [hF]
        exact ⟨ht, show (y - c) 0 = 0 by rw [PiLp.sub_apply, hy0, hc0, sub_zero]⟩
      obtain ⟨x, ⟨hx, hxF⟩, he⟩ := hmem
      refine ⟨x, ⟨?_, hxF⟩, by rw [happ, he, sub_add_cancel]⟩
      rw [hsrc]
      rw [← he, φ.left_inv hx] at hU'
      exact ⟨hx, hU'⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, hxC⟩, rfl⟩
      exact absurd hxC (hsrc ▸ hx : x ∈ φ.source ∩ U).2.2
    · rintro y ⟨hy, -, hy1⟩
      exact absurd hy1 (htgt y hy).2.2.ne'

/-- A chart of space that flattens the set `F` onto a half-plane with edge the set `C`. -/
structure EdgeParam (F C : Set (EuclideanSpace ℝ (Fin 3))) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  /-- The chart is smooth with smooth inverse. -/
  mem_atlas : chart ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
  /-- The chart flattens the surface onto the half-plane. -/
  image_surface : chart '' (chart.source ∩ F) = chart.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0
      = 0 ∧ 0 ≤ y 1}
  /-- The chart flattens the edge onto the edge of the half-plane. -/
  image_edge : chart '' (chart.source ∩ C) = chart.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0
      ∧ y 1 = 0}

/-- Every point of a surface with closed edge lies in a half-plane chart. -/
theorem exists_edgeParam {F C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C) (hint : ∀ p ∈ F \
    C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) :
    ∃ c : EdgeParam F C, p ∈ c.chart.source := by
  obtain ⟨φ, hφ, hps, h1, h2⟩ : IsSurfaceWithEdgeAt F C p := by
    by_cases hpC : p ∈ C
    · exact hedge p hpC
    · exact (hint p ⟨hp, hpC⟩).isSurfaceWithEdgeAt hC hpC
  exact ⟨⟨φ, hφ, h1, h2⟩, hps⟩

namespace EdgeParam

/-- The inclusion of the plane of parameters `(p, q)` as `(0, q, p)`. -/
def planeEmb : (ℝ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 2 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

/-- The first coordinate of the inclusion of the plane is zero. -/
@[simp] theorem planeEmb_zero (q : (ℝ × ℝ)) : planeEmb q 0 = 0 := by simp [planeEmb]

/-- The middle coordinate of the inclusion of the plane is the second parameter. -/
@[simp] theorem planeEmb_one (q : (ℝ × ℝ)) : planeEmb q 1 = q.2 := by simp [planeEmb]

/-- The last coordinate of the inclusion of the plane is the first parameter. -/
@[simp] theorem planeEmb_two (q : (ℝ × ℝ)) : planeEmb q 2 = q.1 := by simp [planeEmb]

/-- A vector with first coordinate zero is in the plane of parameters. -/
theorem planeEmb_coords {y : EuclideanSpace ℝ (Fin 3)} (h : y 0 = 0) : planeEmb (y 2, y 1) = y := by
  ext k
  fin_cases k <;> simp [h]

/-- The coordinates `(y₂, y₁)` of a point of space. -/
def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) :=
  ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).prod
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)

/-- The coordinates of a point of space, spelled out. -/
@[simp] theorem planeProj_apply (y : EuclideanSpace ℝ (Fin 3)) : planeProj y = (y 2, y 1) := rfl

/-- The determinant of an endomorphism of the plane from the images of the standard basis. -/
theorem det_plane (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    A.det = (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1 := by
  have h := LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, ContinuousLinearMap.coe_coe, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- A linear map from the plane into space, after an endomorphism of the plane, has its cross
product of the standard basis multiplied by the determinant. -/
theorem cross_comp_plane (D : (ℝ × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    :
    cross (D (A (1, 0))) (D (A (0, 1))) = A.det • cross (D (1, 0)) (D (0, 1)) := by
  have h : ∀ ξ : (ℝ × ℝ), D ξ = ξ.1 • D (1, 0) + ξ.2 • D (0, 1) := fun ξ => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h (A (1, 0)), h (A (0, 1)), det_plane]
  ext k
  fin_cases k <;> simp [cross] <;> ring

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} (c d : EdgeParam F C)

/-- The parametrisation of the surface by the plane. -/
def param : (ℝ × ℝ) → (EuclideanSpace ℝ (Fin 3)) := c.chart.symm ∘ planeEmb

/-- The parameters of a point. -/
def coord : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) := planeProj ∘ c.chart

/-- The domain of the parametrisation. -/
def dom : Set (ℝ × ℝ) := planeEmb ⁻¹' c.chart.target

/-- The domain of the parametrisation is open. -/
theorem isOpen_dom : IsOpen c.dom := c.chart.open_target.preimage planeEmb.continuous

/-- The parametrisation is smooth on its domain. -/
theorem contDiffOn_param : ContDiffOn ℝ ∞ c.param c.dom := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas c.mem_atlas
  rw [contMDiffOn_iff_contDiffOn] at h
  exact h.comp planeEmb.contDiff.contDiffOn fun _ h => h

/-- The parameters depend smoothly on the point. -/
theorem contDiffOn_coord : ContDiffOn ℝ ∞ c.coord c.chart.source := by
  have h := contMDiffOn_of_mem_maximalAtlas c.mem_atlas
  rw [contMDiffOn_iff_contDiffOn] at h
  exact planeProj.contDiff.comp_contDiffOn h

/-- The parametrisation lands in the domain of the chart. -/
theorem param_mem_source {q : (ℝ × ℝ)} (hq : q ∈ c.dom) : c.param q ∈ c.chart.source :=
  c.chart.map_target hq

/-- The chart at a point of the parametrisation. -/
theorem chart_param {q : (ℝ × ℝ)} (hq : q ∈ c.dom) : c.chart (c.param q) = planeEmb q :=
  c.chart.right_inv hq

/-- The parameters of a point of the parametrisation. -/
theorem coord_param {q : (ℝ × ℝ)} (hq : q ∈ c.dom) : c.coord (c.param q) = q := by
  rw [coord, Function.comp_apply, c.chart_param hq]
  simp

/-- The half-plane is carried into the surface. -/
theorem param_mem {q : (ℝ × ℝ)} (hq : q ∈ c.dom) (h0 : 0 ≤ q.2) : c.param q ∈ F := by
  have h : planeEmb q ∈ c.chart '' (c.chart.source ∩ F) := by
    rw [c.image_surface]
    exact ⟨hq, planeEmb_zero q, by rwa [planeEmb_one]⟩
  obtain ⟨x, ⟨hx, hxF⟩, he⟩ := h
  rwa [param, Function.comp_apply, ← he, c.chart.left_inv hx]

/-- A point of the half-plane goes to the edge exactly if it is on the axis. -/
theorem param_mem_edge_iff {q : (ℝ × ℝ)} (hq : q ∈ c.dom) : c.param q ∈ C ↔ q.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hy : c.chart (c.param q) ∈ c.chart '' (c.chart.source ∩ C) :=
      mem_image_of_mem _ ⟨c.param_mem_source hq, h⟩
    rw [c.image_edge, c.chart_param hq] at hy
    simpa using hy.2.2
  · have hy : planeEmb q ∈ c.chart '' (c.chart.source ∩ C) := by
      rw [c.image_edge]
      exact ⟨hq, planeEmb_zero q, by rwa [planeEmb_one]⟩
    obtain ⟨x, ⟨hx, hxC⟩, he⟩ := hy
    rwa [param, Function.comp_apply, ← he, c.chart.left_inv hx]

/-- The chart at a point of the surface. -/
theorem chart_flat {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ c.chart.source) (hxF : x ∈ F) :
    c.chart x 0 = 0 ∧ 0 ≤ c.chart x 1 :=
  chart_mem_of_mem c.image_surface hx hxF

/-- A point of the surface in the chart is a point of the parametrisation. -/
theorem coord_mem_dom {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ c.chart.source) (hxF : x ∈ F) :
    c.coord x ∈ c.dom ∧ 0 ≤ (c.coord x).2 ∧ c.param (c.coord x) = x := by
  have he : planeEmb (c.coord x) = c.chart x :=
    planeEmb_coords (c.chart_flat hx hxF).1
  refine ⟨?_, (c.chart_flat hx hxF).2, ?_⟩
  · rw [dom, mem_preimage, he]
    exact c.chart.map_source hx
  · rw [param, Function.comp_apply, he, c.chart.left_inv hx]

/-- The parametrisation is differentiable. -/
theorem hasFDerivAt_param {q : (ℝ × ℝ)} (hq : q ∈ c.dom) :
    HasFDerivAt c.param (fderiv ℝ c.param q) q :=
  ((c.contDiffOn_param.differentiableOn (by simp)).differentiableAt
    (c.isOpen_dom.mem_nhds hq)).hasFDerivAt

/-- The derivative of the parametrisation is that of the inverse chart. -/
theorem fderiv_param {q : (ℝ × ℝ)} (hq : q ∈ c.dom) (ξ : (ℝ × ℝ)) :
    fderiv ℝ c.param q ξ = fderiv ℝ c.chart.symm (planeEmb q) (planeEmb ξ) := by
  rw [((differentiableAt_chart_symm c.mem_atlas hq).hasFDerivAt.comp q
    planeEmb.hasFDerivAt).fderiv (𝕜 := ℝ) (f := c.param)]
  rfl

/-- The chart undoes the derivative of the parametrisation. -/
theorem fderiv_chart_fderiv_param {q : (ℝ × ℝ)} (hq : q ∈ c.dom) (ξ : (ℝ × ℝ)) :
    fderiv ℝ c.chart (c.param q) (fderiv ℝ c.param q ξ) = planeEmb ξ := by
  rw [c.fderiv_param hq]
  have h := fderiv_chart_comp_symm c.mem_atlas (c.param_mem_source hq) (planeEmb ξ)
  rwa [c.chart_param hq] at h

/-- The derivative of the parametrisation is injective. -/
theorem fderiv_param_injective {q : (ℝ × ℝ)} (hq : q ∈ c.dom) :
    Function.Injective (fderiv ℝ c.param q) := fun ξ η h => by
  have h' := congrArg (fderiv ℝ c.chart (c.param q)) h
  rw [c.fderiv_chart_fderiv_param hq, c.fderiv_chart_fderiv_param hq] at h'
  exact Prod.ext (by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h')
    (by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h')

/-- The tangent cone of the surface is the image of the derivative of the parametrisation. -/
theorem mem_tangentConeAt_iff {q : (ℝ × ℝ)} (hq : q ∈ c.dom) (h0 : 0 ≤ q.2)
    {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ tangentConeAt ℝ F (c.param q) ↔ w ∈ range (fderiv ℝ c.param q) := by
  have hps := c.param_mem_source hq
  rw [mem_tangentConeAt_iff_of_edgeChart c.mem_atlas c.image_surface hps (c.param_mem hq h0)]
  constructor
  · refine fun h => ⟨planeProj (fderiv ℝ c.chart (c.param q) w), ?_⟩
    have he : planeEmb (planeProj (fderiv ℝ c.chart (c.param q) w)) =
        fderiv ℝ c.chart (c.param q) w := planeEmb_coords h
    rw [c.fderiv_param hq, he, ← c.chart_param hq, fderiv_chart_symm_comp c.mem_atlas hps]
  · rintro ⟨ξ, rfl⟩
    rw [c.fderiv_chart_fderiv_param hq, planeEmb_zero]

/-- The positive tangent cone at the edge is the image of the half-plane. -/
theorem mem_posTangentConeAt_iff {q : (ℝ × ℝ)} (hq : q ∈ c.dom) (h0 : q.2 = 0)
    {w : EuclideanSpace ℝ (Fin 3)} :
    w ∈ posTangentConeAt F (c.param q) ↔ ∃ ξ : (ℝ × ℝ), 0 ≤ ξ.2 ∧ fderiv ℝ c.param q ξ = w := by
  have hps := c.param_mem_source hq
  rw [mem_posTangentConeAt_iff_of_edgeChart c.mem_atlas c.image_surface hps
    (c.param_mem hq h0.ge) (by rw [c.chart_param hq, planeEmb_one, h0])]
  constructor
  · refine fun h => ⟨planeProj (fderiv ℝ c.chart (c.param q) w), h.2, ?_⟩
    have he : planeEmb (planeProj (fderiv ℝ c.chart (c.param q) w)) =
        fderiv ℝ c.chart (c.param q) w := planeEmb_coords h.1
    rw [c.fderiv_param hq, he, ← c.chart_param hq, fderiv_chart_symm_comp c.mem_atlas hps]
  · rintro ⟨ξ, hξ, rfl⟩
    rw [c.fderiv_chart_fderiv_param hq]
    simpa using hξ

/-- The normal vector `∂ₚ × ∂_q` of the parametrisation. -/
def rawNormal (q : (ℝ × ℝ)) : (EuclideanSpace ℝ (Fin 3)) := cross (fderiv ℝ c.param q (1, 0))
    (fderiv ℝ c.param q (0, 1))

/-- The unit normal of the parametrisation. -/
def normal (q : (ℝ × ℝ)) : (EuclideanSpace ℝ (Fin 3)) := ‖c.rawNormal q‖⁻¹ • c.rawNormal q

/-- The normal vector does not vanish. -/
theorem rawNormal_ne_zero {q : (ℝ × ℝ)} (hq : q ∈ c.dom) : c.rawNormal q ≠ 0 := by
  refine fun h => ?_
  have hinj := c.fderiv_param_injective hq
  have hT : fderiv ℝ c.param q (1, 0) ≠ 0 := fun h0 => by
    have := hinj (h0.trans (map_zero _).symm)
    simp at this
  have hpos := inner_cross_self_pos hT (v := fderiv ℝ c.param q (0, 1)) fun a ha => by
    rw [← map_smul] at ha
    simpa using hinj ha
  rw [rawNormal] at h
  rw [h, inner_zero_left] at hpos
  exact lt_irrefl _ hpos

/-- The unit normal is smooth. -/
theorem contDiffOn_normal : ContDiffOn ℝ ∞ c.normal c.dom := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ c.param) c.dom :=
    c.contDiffOn_param.fderiv_of_isOpen c.isOpen_dom (by simp)
  have hr : ContDiffOn ℝ ∞ c.rawNormal c.dom := by
    have hp := contDiffOn_euclidean.1 (hd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ)))))
    have hq := contDiffOn_euclidean.1 (hd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ)))))
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · simpa [rawNormal, cross] using ((hp 1).mul (hq 2)).sub ((hp 2).mul (hq 1))
    · simpa [rawNormal, cross] using ((hp 2).mul (hq 0)).sub ((hp 0).mul (hq 2))
    · simpa [rawNormal, cross] using ((hp 0).mul (hq 1)).sub ((hp 1).mul (hq 0))
  exact ((hr.norm ℝ fun q hq => c.rawNormal_ne_zero hq).inv
    fun q hq => norm_ne_zero_iff.2 (c.rawNormal_ne_zero hq)).smul hr

/-- The unit normal has length one. -/
theorem norm_normal {q : (ℝ × ℝ)} (hq : q ∈ c.dom) : ‖c.normal q‖ = 1 := by
  rw [normal, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (c.rawNormal_ne_zero hq))]

/-- The unit normal is orthogonal to the derivative of the parametrisation. -/
theorem inner_normal (q : (ℝ × ℝ)) (ξ : (ℝ × ℝ)) : ⟪c.normal q, fderiv ℝ c.param q ξ⟫_ℝ = 0 := by
  have h : fderiv ℝ c.param q ξ =
      ξ.1 • fderiv ℝ c.param q (1, 0) + ξ.2 • fderiv ℝ c.param q (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h, normal, rawNormal, inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right,
    inner_cross_left, inner_cross_right, mul_zero, mul_zero, add_zero, mul_zero]

/-- A vector orthogonal to the surface is a multiple of the unit normal. -/
theorem eq_smul_normal {q : (ℝ × ℝ)} (hq : q ∈ c.dom) {a : EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ ξ, ⟪a, fderiv ℝ c.param q ξ⟫_ℝ = 0) : a = ⟪a, c.normal q⟫_ℝ • c.normal q := by
  have h0 := c.rawNormal_ne_zero hq
  have h := eq_smul_cross_of_inner_eq_zero (inner_self_ne_zero.2 h0) (ha (1, 0)) (ha (0, 1))
  have hn : ‖c.rawNormal q‖ ≠ 0 := norm_ne_zero_iff.2 h0
  conv_lhs => rw [h]
  rw [normal, inner_smul_right, smul_smul, real_inner_self_eq_norm_sq]
  congr 1
  rw [← show c.rawNormal q = cross (fderiv ℝ c.param q (1, 0)) (fderiv ℝ c.param q (0, 1))
    from rfl]
  field_simp

/-- The change of parameters. -/
def change : (ℝ × ℝ) → (ℝ × ℝ) := d.coord ∘ c.param

/-- The points at which the change of parameters is defined. -/
def common : Set (ℝ × ℝ) := c.dom ∩ c.param ⁻¹' d.chart.source

/-- The parameters at which the change is defined form an open set. -/
theorem isOpen_common : IsOpen (c.common d) :=
  c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_dom d.chart.open_source

/-- The change of parameters is smooth. -/
theorem contDiffOn_change : ContDiffOn ℝ ∞ (c.change d) (c.common d) :=
  d.contDiffOn_coord.comp (c.contDiffOn_param.mono inter_subset_left) inter_subset_right

/-- The change of parameters on the half-plane. -/
theorem param_change {q : (ℝ × ℝ)} (hq : q ∈ c.common d) (h0 : 0 ≤ q.2) :
    c.change d q ∈ d.common c ∧ 0 ≤ (c.change d q).2 ∧ d.param (c.change d q) = c.param q := by
  obtain ⟨h1, h2, h3⟩ := d.coord_mem_dom hq.2 (c.param_mem hq.1 h0)
  refine ⟨⟨h1, ?_⟩, h2, h3⟩
  show d.param (c.change d q) ∈ c.chart.source
  rw [change, Function.comp_apply, h3]
  exact c.param_mem_source hq.1

/-- The change of parameters keeps the open half-plane. -/
theorem change_snd_pos {q : (ℝ × ℝ)} (hq : q ∈ c.common d) (h0 : 0 < q.2) :
    0 < (c.change d q).2 := by
  obtain ⟨h1, h2, h3⟩ := c.param_change d hq h0.le
  refine lt_of_le_of_ne h2 fun he => ?_
  have := (d.param_mem_edge_iff h1.1).2 he.symm
  rw [h3, c.param_mem_edge_iff hq.1] at this
  exact h0.ne' this

/-- The changes of parameters undo each other. -/
theorem change_change {q : (ℝ × ℝ)} (hq : q ∈ c.common d) (h0 : 0 ≤ q.2) :
    d.change c (c.change d q) = q := by
  show c.coord (d.param (c.change d q)) = q
  rw [(c.param_change d hq h0).2.2, c.coord_param hq.1]

/-- Inside the half-plane the derivatives of two parametrisations differ by that of the change. -/
theorem fderiv_param_comp_change {q : (ℝ × ℝ)} (hq : q ∈ c.common d) (h0 : 0 < q.2) (ξ : (ℝ × ℝ)) :
    fderiv ℝ c.param q ξ = fderiv ℝ d.param (c.change d q) (fderiv ℝ (c.change d) q ξ) := by
  have hev : c.param =ᶠ[𝓝 q] d.param ∘ c.change d := by
    filter_upwards [(c.isOpen_common d).mem_nhds hq,
      (isOpen_lt continuous_const continuous_snd).mem_nhds h0] with r hr hr0
    exact ((c.param_change d hr (le_of_lt hr0)).2.2).symm
  rw [hev.fderiv_eq, fderiv_comp q
    (d.hasFDerivAt_param (c.param_change d hq h0.le).1.1).differentiableAt
    ((c.contDiffOn_change d).contDiffAt ((c.isOpen_common d).mem_nhds hq) |>.differentiableAt
      (by simp))]
  rfl

/-- The Jacobian determinant of a change of parameters is not zero. -/
theorem det_change_ne_zero {q : (ℝ × ℝ)} (hq : q ∈ c.common d) (h0 : 0 < q.2) :
    (fderiv ℝ (c.change d) q).det ≠ 0 := by
  refine fun hdet => c.rawNormal_ne_zero hq.1 ?_
  rw [rawNormal, c.fderiv_param_comp_change d hq h0, c.fderiv_param_comp_change d hq h0,
    cross_comp_plane, hdet, zero_smul]

/-- The unit normals differ by the sign of the Jacobian determinant. -/
theorem normal_change {q : (ℝ × ℝ)} (hq : q ∈ c.common d) (h0 : 0 < q.2) :
    |(fderiv ℝ (c.change d) q).det| • c.normal q =
      (fderiv ℝ (c.change d) q).det • d.normal (c.change d q) := by
  have hne := c.det_change_ne_zero d hq h0
  have hd := d.rawNormal_ne_zero (c.param_change d hq h0.le).1.1
  have hd' : ‖d.rawNormal (c.change d q)‖ ≠ 0 := norm_ne_zero_iff.2 hd
  have e : c.rawNormal q = (fderiv ℝ (c.change d) q).det • d.rawNormal (c.change d q) := by
    rw [rawNormal, c.fderiv_param_comp_change d hq h0, c.fderiv_param_comp_change d hq h0,
      cross_comp_plane]
    rfl
  have hab : |(fderiv ℝ (c.change d) q).det| ≠ 0 := abs_ne_zero.2 hne
  rw [normal, normal, e, norm_smul, Real.norm_eq_abs]
  simp only [smul_smul]
  congr 1
  field_simp

end EdgeParam

end Knot
