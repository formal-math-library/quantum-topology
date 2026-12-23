import Canon.Lemmas.SurfaceKnot.OfKnotColouring
import Canon.Lemmas.SurfaceKnot.Reparam
import Canon.Lemmas.SurfaceKnot.StateSumCongr

/-!
# The members of a family of surfaces as official surface-knots

The proof of the invariance of the state sum uses families of embeddings of a surface with an atlas
of positively compatible charts. Such an atlas is an oriented smooth structure, and each member of
a family is a surface-knot in the official sense, with the same projection, heights and normals.
Conversely every official surface-knot is the member of a family at every time.

## Main definitions

* `Published2.Links.SurfaceKnot.Surface`: the surface with the smooth structure of an atlas.
* `Published2.Links.SurfaceKnot.member`: the member of a family at a time, as a surface-knot.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E3 E4)

variable {M : Type*} [TopologicalSpace M]

/-- The surface `M` with the smooth structure given by an atlas. -/
def Surface (_ : Atlas M) : Type _ := M

variable (A : Atlas M)

instance : TopologicalSpace (Surface A) := inferInstanceAs (TopologicalSpace M)

instance [CompactSpace M] : CompactSpace (Surface A) := inferInstanceAs (CompactSpace M)

instance [T2Space M] : T2Space (Surface A) := inferInstanceAs (T2Space M)

instance : ChartedSpace E2 (Surface A) where
  atlas := range A.chart
  chartAt := A.chart
  mem_chart_source := A.mem_source
  chart_mem_atlas := mem_range_self

instance : IsManifold (𝓡 2) ∞ (Surface A) :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨a, rfl⟩ := he
    obtain ⟨b, rfl⟩ := he'
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      Function.comp_id, Function.id_comp, preimage_id]
    exact A.smooth_change a b

/-- The standard orientation of the plane. -/
def planeOrientation : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) :=
  _root_.Orientation.reindex ℝ E2 (finCongr finrank_euclideanSpace_fin).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- The orientation of the surface for which every chart of the atlas is positive. -/
def orientation : Manifold.Orientation (𝓡 2) (Surface A) where
  toFun _ := planeOrientation
  locally_const a := by
    filter_upwards [(A.chart a).open_source.mem_nhds (A.mem_source a)] with x hx
    have hxx : x ∈ (chartAt E2 x).source := A.mem_source x
    have hxa : x ∈ (chartAt E2 a).source := hx
    refine ⟨Manifold.coordChangeEquiv (I := 𝓡 2) hxx hxa, fun _ => rfl, ?_⟩
    have hcard : Fintype.card (Fin (Module.finrank ℝ E2)) = Module.finrank ℝ E2 := by simp
    refine (_root_.Orientation.map_eq_iff_det_pos planeOrientation
      (Manifold.coordChangeEquiv (I := 𝓡 2) hxx hxa) hcard).2 ?_
    have hdet : LinearMap.det (Manifold.coordChangeEquiv (I := 𝓡 2) hxx hxa : E2 →ₗ[ℝ] E2) =
      (tangentCoordChange (𝓡 2) x a x).det := rfl
    have hT : fderiv ℝ (A.chart a ∘ (A.chart x).symm) (A.chart x x) =
        tangentCoordChange (𝓡 2) x a x := by
      rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      rfl
    rw [hdet, ← hT]
    exact A.det_change_pos x a _ ⟨(A.chart x).map_source (A.mem_source x), by
      rwa [mem_preimage, (A.chart x).left_inv (A.mem_source x)]⟩

variable {A} [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- A member of a family, read in the chart around a point, is smooth near that point. -/
theorem contDiffAt_comp_symm (e : Family A) (t : ℝ) (a : M) :
    ContDiffAt ℝ ∞ (e.toFun t ∘ (A.chart a).symm) (A.chart a a) := by
  have h := (e.contDiffOn a).comp (f := fun x : E2 => (t, x)) (s := (A.chart a).target)
    (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨mem_univ t, hx⟩
  exact h.contDiffAt ((A.chart a).open_target.mem_nhds ((A.chart a).map_source (A.mem_source a)))

omit [CompactSpace M] [T2Space M] in
/-- A member of a family is smooth for the structure of the atlas. -/
theorem contMDiff_toFun (e : Family A) (t : ℝ) :
    ContMDiff (M := Surface A) (𝓡 2) (𝓡 4) ∞ (e.toFun t) := fun a =>
  contMDiffAt_iff_source.2 (contDiffAt_comp_symm e t a).contMDiffAt.contMDiffWithinAt

omit [CompactSpace M] [T2Space M] in
/-- The differential of a member of a family is its derivative in the chart around the point. -/
theorem mfderiv_toFun (e : Family A) (t : ℝ) (a : M) :
    mfderiv (M := Surface A) (𝓡 2) (𝓡 4) (e.toFun t) a =
      fderiv ℝ (e.toFun t ∘ (A.chart a).symm) (A.chart a a) := by
  have h := ((contMDiff_toFun e t) a).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine h.mfderiv.trans ?_
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

omit [CompactSpace M] [T2Space M] in
/-- The derivative of a member of a family in a chart is injective. -/
theorem injective_fderiv (e : Family A) (t : ℝ) (a : M) :
    Function.Injective (fderiv ℝ (e.toFun t ∘ (A.chart a).symm) (A.chart a a)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hsum : ∑ i, v i • A.tangent (e.toFun t) a i = 0 := by
    rw [← hv]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v]
    simp [Atlas.tangent]
  exact PiLp.ext (Fintype.linearIndependent_iff.1 (e.immersion t a) _ hsum)

/-- The member of a family at a time, as an official surface-knot: the embedding of the surface
with the smooth structure and the orientation of the atlas. -/
def member (e : Family A) (t : ℝ) : SurfaceKnot (Surface A) where
  orientation := orientation A
  toFun := e.toFun t
  contMDiff := contMDiff_toFun e t
  injective := e.injective t
  mfderiv_injective a := (congrArg (fun L : E2 →L[ℝ] E4 => Function.Injective L)
    (mfderiv_toFun e t a)).mpr (injective_fderiv e t a)

omit [CompactSpace M] [T2Space M] in
/-- The charts of the atlas are positive for the orientation. -/
theorem isPositiveChart (a : Surface A) :
    _root_.SurfaceKnot.IsPositiveChart (orientation A) a :=
  Equiv.apply_symm_apply (_root_.Orientation.reindex ℝ E2 (finCongr finrank_euclideanSpace_fin)) _

omit [CompactSpace M] [T2Space M] in
/-- The charts of the atlas keep their coordinates in the positive charts of the orientation. -/
theorem chartFlip_eq (a : Surface A) :
    _root_.SurfaceKnot.chartFlip (orientation A) a = ContinuousLinearEquiv.refl ℝ E2 :=
  if_pos (isPositiveChart a)

omit [CompactSpace M] [T2Space M] in
/-- The official atlas of the oriented surface has the same charts near each point. -/
theorem atlas_chart_apply (a b : Surface A) :
    (_root_.SurfaceKnot.atlas (orientation A)).chart a b = A.chart a b := by
  rw [_root_.SurfaceKnot.atlas_chart_apply, chartFlip_eq]
  rfl

omit [CompactSpace M] [T2Space M] in
/-- The inverse charts of the official atlas are the given ones. -/
theorem atlas_chart_symm_apply (a : Surface A) (x : E2) :
    ((_root_.SurfaceKnot.atlas (orientation A)).chart a).symm x = (A.chart a).symm x := by
  rw [_root_.SurfaceKnot.atlas_chart_symm_apply, chartFlip_eq]
  rfl

variable (e : Family A) (t : ℝ)

/-- The projection is that of the official surface-knot. -/
theorem shadow_member : (member e t).shadow = e.shadow t := rfl

/-- The height is that of the official surface-knot. -/
theorem height_member : (member e t).height = e.level t := rfl

/-- The normal of the projection is that of the official surface-knot. -/
theorem normal_member (a : M) : (member e t).normal a = e.normal t a := by
  rw [Family.normal, Family.shadowTangent_eq, Family.shadowTangent_eq]
  refine (congrArg (· • _) (if_pos (isPositiveChart a))).trans ?_
  exact one_smul ℝ _

/-- The member of a family at a time as a family at rest. -/
def rest : Family A where
  toFun _ := e.toFun t
  continuous_uncurry := (e.continuous_toFun t).comp continuous_snd
  injective _ := e.injective t
  contDiffOn a := (e.contDiffOn a).comp (f := fun p : ℝ × E2 => (t, p.2))
    (contDiff_const.prodMk contDiff_snd).contDiffOn fun _ hx => ⟨mem_univ t, hx.2⟩
  immersion _ := e.immersion t

/-- The ambient isotopy at rest. -/
def restAmbient : (rest e t).Ambient where
  toHomeo _ := Homeomorph.refl E4
  continuous_uncurry := continuous_snd
  continuous_symm := continuous_snd
  apply_eq _ _ := rfl

end Published2.Links.SurfaceKnot
