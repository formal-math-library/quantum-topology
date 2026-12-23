/-
The topology of the bundles of oriented frames of a manifold.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Manifold.Orientation.SpinStructure

/-!
# The topology of the bundles of oriented frames

The bundle of positively oriented frames of an `n`-dimensional manifold with model space `H` is
charted on the product of `H` and the `n`-tuples of vectors of the model vector space: near a
frame, another frame is given by its base point and by the coordinates of its vectors.  So it is
locally path-connected and semilocally simply connected.  With a Riemannian metric, the
positively oriented orthonormal frames are a retract of it, by the Gram–Schmidt process, and
inherit these properties.

## Main definitions

* `FurtherNotions.SpinReduction.frameChartedSpace o`: the charts of the oriented frame bundle.
* `FurtherNotions.SpinReduction.orthonormalFrame o`: the retraction of the oriented frame bundle to
  the bundle of oriented orthonormal frames.
* `FurtherNotions.SpinReduction.orthonormalDeformation o`: its deformation to the identity.
* `FurtherNotions.SpinReduction.orthonormalHomotopyEquiv o`: the inclusion of the orthonormal frames
  as a homotopy equivalence.

## Main statements

* `FurtherNotions.SpinReduction.locallyPathConnectedSpace_orthonormalFrames`,
  `FurtherNotions.SpinReduction.semilocallySimplyConnected_orthonormalFrames` and
  `FurtherNotions.SpinReduction.pathConnectedSpace_orthonormalFrames`: the topology of the bundle of
  oriented orthonormal frames.
-/

open scoped Manifold ContDiff Topology
open Module Manifold Bundle

noncomputable section

namespace FurtherNotions.SpinReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tuples of vectors that form a basis with the orientation of a given basis are an open
set. -/
theorem isOpen_setOf_orientation_eq {n : ℕ} (b₀ : Basis (Fin n) ℝ E) :
    IsOpen {w : Fin n → E | ∃ b : Basis (Fin n) ℝ E,
      b.orientation = b₀.orientation ∧ ⇑b = w} := by
  have h : {w : Fin n → E | ∃ b : Basis (Fin n) ℝ E, b.orientation = b₀.orientation ∧ ⇑b = w} =
      {w | 0 < b₀.det w} := by
    ext w
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (Basis.orientation_eq_iff_det_pos b₀ b).1 hb.symm
    · intro hw
      have hw' := b₀.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 (ne_of_gt hw))
      refine ⟨Basis.mk hw'.1 hw'.2.ge, ?_, Basis.coe_mk _ _⟩
      refine ((Basis.orientation_eq_iff_det_pos b₀ _).2 ?_).symm
      rwa [Basis.coe_mk]
  rw [h]
  have : FiniteDimensional ℝ E := b₀.finiteDimensional_of_finite
  refine isOpen_lt continuous_const ?_
  refine Continuous.congr ?_ fun w => (b₀.det_apply w).symm
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  exact ((b₀.coord i).continuous_of_finiteDimensional).comp (continuous_apply j)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Charts

variable [IsManifold I 1 M] {o : Orientation I M}

/-- Near a frame, the oriented frame bundle is homeomorphic to an open subset of the product of
the model space and the tuples of vectors of the model vector space: a frame goes to the
coordinates of its base point and of its vectors in a chart of the manifold. -/
theorem exists_openPartialHomeomorph (q₀ : OrientedFrameBundle o) :
    ∃ φ : OpenPartialHomeomorph (OrientedFrameBundle o)
      (ModelProd H (Fin (finrank ℝ E) → E)), q₀ ∈ φ.source ∧ ∀ q ∈ φ.source,
        q.1.1 ∈ (chartAt H q₀.1.1).source ∧ (φ q).1 = chartAt H q₀.1.1 q.1.1 := by
  classical
  set x₀ : M := q₀.1.1
  obtain ⟨b₀, hb₀, -⟩ := q₀.2
  obtain ⟨V, hVsub, hVo, hxV⟩ := eventually_nhds_iff.1 (o.locally_const x₀)
  let e := trivializationAt E (TangentSpace I) x₀
  let c := chartAt H x₀
  let b₁ : Basis (Fin (finrank ℝ E)) ℝ E := b₀
  let W : Set (Fin (finrank ℝ E) → E) :=
    {w | ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, b.orientation = b₁.orientation ∧ ⇑b = w}
  have hW : IsOpen W := isOpen_setOf_orientation_eq b₁
  -- a tuple of tangent vectors at a point of `V` is a frame when its coordinates are in `W`
  have hiff : ∀ y ∈ V, ∀ v : Fin (finrank ℝ E) → TangentSpace I y,
      IsOrientedFrame o (y, fun i => ⟨y, v i⟩) ↔ (fun i => (e ⟨y, v i⟩).2) ∈ W := by
    intro y hy v
    obtain ⟨A, hA, hAo⟩ := hVsub y hy
    constructor
    · rintro ⟨b, hb, hv⟩
      refine ⟨b.map A, ?_, funext fun i => ?_⟩
      · exact ((Basis.orientation_map b A).trans (by rw [hb, hAo])).trans hb₀.symm
      · have h1 : v i = b i := TotalSpace.mk_inj.1 (hv i)
        rw [h1]
        exact hA (b i)
    · rintro ⟨b, hb, hv⟩
      let b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀) := b
      have hb' : b'.orientation = o.toFun x₀ := Eq.trans hb hb₀
      refine ⟨b'.map A.symm, ?_, fun i => congrArg (TotalSpace.mk y) ?_⟩
      · rw [Basis.orientation_map, hb', ← hAo, ← Orientation.map_symm, Equiv.symm_apply_apply]
      · refine (A.symm_apply_eq.2 ?_).symm
        exact (congrFun hv i).trans (hA (v i)).symm
  have hsrc : ∀ q : OrientedFrameBundle o, q.1.1 ∈ c.source → ∀ i, q.1.2 i ∈ e.source :=
    fun q hq i => by
      rw [← OrientedFrameBundle.totalSpaceMk_vec q i]
      exact e.mem_source.2 hq
  have hg : ∀ z : H × (Fin (finrank ℝ E) → E), z.1 ∈ c.target → c.symm z.1 ∈ V → z.2 ∈ W →
      IsOrientedFrame o
        (c.symm z.1, fun i => e.toOpenPartialHomeomorph.symm (c.symm z.1, z.2 i)) := by
    intro z hz hzV hzW
    have hb : c.symm z.1 ∈ e.baseSet := c.map_target hz
    have h1 := (hiff (c.symm z.1) hzV fun i => e.symm (c.symm z.1) (z.2 i)).2
    simp only [e.mk_symm hb] at h1
    refine h1 ?_
    convert hzW using 2 with i
    rw [e.apply_symm_apply' hb]
  let f : OrientedFrameBundle o → ModelProd H (Fin (finrank ℝ E) → E) := fun q =>
    (c q.1.1, fun i => (e (q.1.2 i)).2)
  let T : Set (ModelProd H (Fin (finrank ℝ E) → E)) :=
    {z | (z.1 ∈ c.target ∧ c.symm z.1 ∈ V) ∧ z.2 ∈ W}
  let g : ModelProd H (Fin (finrank ℝ E) → E) → OrientedFrameBundle o := fun z =>
    if h : z ∈ T then ⟨_, hg z h.1.1 h.1.2 h.2⟩ else q₀
  have hgT : ∀ z ∈ T, (g z).1 =
      (c.symm z.1, fun i => e.toOpenPartialHomeomorph.symm (c.symm z.1, z.2 i)) :=
    fun z hz => congrArg Subtype.val (dif_pos hz)
  have hfT : ∀ q : OrientedFrameBundle o, q.1.1 ∈ V ∩ c.source → f q ∈ T := by
    rintro q ⟨hqV, hqc⟩
    refine ⟨⟨c.map_source hqc, ?_⟩, ?_⟩
    · change c.symm (c q.1.1) ∈ V
      rwa [c.left_inv hqc]
    · have h1 := (hiff q.1.1 hqV (OrientedFrameBundle.vec q)).1
      simp only [OrientedFrameBundle.totalSpaceMk_vec] at h1
      exact h1 q.2
  exact ⟨{ toFun := f
           invFun := g
           source := {q | q.1.1 ∈ V ∩ c.source}
           target := T
           map_source' := hfT
           map_target' := fun z hz => by
             change (g z).1.1 ∈ V ∩ c.source
             rw [hgT z hz]
             exact ⟨hz.1.2, c.map_target hz.1.1⟩
           left_inv' := fun q hq => by
             have h1 : c.symm (c q.1.1) = q.1.1 := c.left_inv hq.2
             refine Subtype.ext ((hgT _ (hfT q hq)).trans (Prod.ext h1 (funext fun i => ?_)))
             have h2 : (q.1.2 i).1 = q.1.1 :=
               congrArg TotalSpace.proj (OrientedFrameBundle.totalSpaceMk_vec q i).symm
             exact (congrArg (fun y => e.toOpenPartialHomeomorph.symm (y, (e (q.1.2 i)).2))
               (h1.trans h2.symm)).trans (e.symm_apply_mk_proj (hsrc q hq.2 i))
           right_inv' := fun z hz => by
             change (c (g z).1.1, fun i => (e ((g z).1.2 i)).2) = z
             rw [hgT z hz]
             refine Prod.ext (c.right_inv hz.1.1) (funext fun i => ?_)
             exact congrArg Prod.snd (e.apply_symm_apply' (c.map_target hz.1.1))
           open_source := (hVo.inter c.open_source).preimage
             (continuous_fst.comp continuous_subtype_val)
           open_target := ((c.isOpen_inter_preimage_symm hVo).preimage continuous_fst).inter
             (hW.preimage continuous_snd)
           continuousOn_toFun := by
             refine ContinuousOn.prodMk ?_ (continuousOn_pi.2 fun i => ?_)
             · exact c.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn
                 fun q hq => hq.2
             · exact continuous_snd.comp_continuousOn (e.continuousOn.comp
                 ((continuous_apply i).comp (continuous_snd.comp
                   continuous_subtype_val)).continuousOn fun q hq => hsrc q hq.2 i)
           continuousOn_invFun := by
             refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr ?_ hgT)
             have h1 : ContinuousOn (fun z : ModelProd H (Fin (finrank ℝ E) → E) => c.symm z.1) T :=
               c.continuousOn_symm.comp continuous_fst.continuousOn fun z hz => hz.1.1
             refine h1.prodMk (continuousOn_pi.2 fun i => ?_)
             exact e.toOpenPartialHomeomorph.continuousOn_symm.comp (h1.prodMk
               ((continuous_apply i).comp continuous_snd).continuousOn)
               fun z hz => e.mem_target.2 (c.map_target hz.1.1) },
    ⟨hxV, mem_chart_source H x₀⟩, fun q hq => ⟨hq.2, rfl⟩⟩

variable (o) in
/-- The charts of the oriented frame bundle, with values in the product of the model space of the
manifold and the tuples of vectors of the model vector space. -/
@[reducible]
def frameChartedSpace :
    ChartedSpace (ModelProd H (Fin (finrank ℝ E) → E)) (OrientedFrameBundle o) where
  atlas := Set.range fun q : OrientedFrameBundle o => (exists_openPartialHomeomorph q).choose
  chartAt q := (exists_openPartialHomeomorph q).choose
  mem_chart_source q := (exists_openPartialHomeomorph q).choose_spec.1
  chart_mem_atlas q := Set.mem_range_self q

variable (o) in
/-- The oriented frame bundle is locally path-connected. -/
theorem locallyPathConnectedSpace_orientedFrames :
    LocallyPathConnectedSpace (OrientedFrameBundle o) :=
  letI := frameChartedSpace o
  ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners
    (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → E)) _

variable (o) in
/-- The oriented frame bundle is semilocally simply connected. -/
theorem semilocallySimplyConnected_orientedFrames :
    SemilocallySimplyConnected (OrientedFrameBundle o) :=
  letI := frameChartedSpace o
  ChartedSpace.semilocallySimplyConnected_of_modelWithCorners
    (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → E)) _

end Charts

section Orthonormal

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (o : Orientation I M)

/-- A smooth family of inner products on the tangent spaces is continuous. -/
theorem isContinuousRiemannianBundle_tangentSpace :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := by
  obtain ⟨g, hg, h⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  exact ⟨g, hg.continuous, h⟩

/-- The deformation of the oriented frame bundle onto the orthonormal frames by the Gram–Schmidt
process: the data and their properties. -/
theorem exists_deformation_orientedFrames :
    ∃ D : C(OrientedFrameBundle o × unitInterval, OrientedFrameBundle o),
      (∀ p, D (p, 0) = p) ∧ (∀ p t, (D (p, t)).1.1 = p.1.1) ∧
      (∀ p, Orthonormal ℝ (OrientedFrameBundle.vec (D (p, 1)))) ∧
      ∀ p, Orthonormal ℝ (OrientedFrameBundle.vec p) → ∀ t, D (p, t) = p :=
  have := isContinuousRiemannianBundle_tangentSpace (I := I) (M := M)
  OrientedFrameBundle.exists_orthonormal_deformation_of_riemannianBundle o

/-- The inclusion of the oriented orthonormal frames in the oriented frame bundle. -/
def orthonormalInclusion : C(OrientedOrthonormalFrameBundle o, OrientedFrameBundle o) where
  toFun := Subtype.val
  continuous_toFun := continuous_subtype_val

/-- The oriented orthonormal frame that the Gram–Schmidt process makes of an oriented frame. -/
def orthonormalFrame : C(OrientedFrameBundle o, OrientedOrthonormalFrameBundle o) where
  toFun p := ⟨(exists_deformation_orientedFrames o).choose (p, 1),
    (exists_deformation_orientedFrames o).choose_spec.2.2.1 p⟩
  continuous_toFun := ((map_continuous _).comp (Continuous.prodMk_left 1)).subtype_mk _

/-- The Gram–Schmidt process keeps orthonormal frames. -/
@[simp]
theorem orthonormalFrame_coe (q : OrientedOrthonormalFrameBundle o) :
    orthonormalFrame o q.1 = q :=
  Subtype.ext ((exists_deformation_orientedFrames o).choose_spec.2.2.2 q.1 q.2 1)

/-- The deformation of the oriented frame bundle onto the orthonormal frames. -/
def orthonormalDeformation : (ContinuousMap.id (OrientedFrameBundle o)).Homotopy
    ((orthonormalInclusion o).comp (orthonormalFrame o)) where
  toFun z := (exists_deformation_orientedFrames o).choose z.swap
  continuous_toFun := (map_continuous _).comp continuous_swap
  map_zero_left := (exists_deformation_orientedFrames o).choose_spec.1
  map_one_left _ := rfl

/-- The inclusion of the oriented orthonormal frames in the oriented frame bundle is a homotopy
equivalence. -/
def orthonormalHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (OrientedOrthonormalFrameBundle o) (OrientedFrameBundle o) where
  toFun := orthonormalInclusion o
  invFun := orthonormalFrame o
  left_inv := by
    have h : (orthonormalFrame o).comp (orthonormalInclusion o) = ContinuousMap.id _ :=
      ContinuousMap.ext (orthonormalFrame_coe o)
    rw [h]
  right_inv := ⟨(orthonormalDeformation o).symm⟩

/-- The bundle of oriented orthonormal frames is locally path-connected. -/
theorem locallyPathConnectedSpace_orthonormalFrames :
    LocallyPathConnectedSpace (OrientedOrthonormalFrameBundle o) :=
  have := locallyPathConnectedSpace_orientedFrames o
  (Topology.IsQuotientMap.of_inverse (map_continuous (orthonormalInclusion o))
    (map_continuous (orthonormalFrame o)) (orthonormalFrame_coe o)).locallyPathConnectedSpace

/-- The bundle of oriented orthonormal frames is semilocally simply connected. -/
theorem semilocallySimplyConnected_orthonormalFrames :
    SemilocallySimplyConnected (OrientedOrthonormalFrameBundle o) :=
  (semilocallySimplyConnected_orientedFrames o).of_retraction (orthonormalInclusion o)
    (orthonormalFrame o) (orthonormalFrame_coe o)

/-- The bundle of oriented orthonormal frames of a connected manifold is path-connected, if the
manifold has an oriented frame, as it does in positive dimension. -/
theorem pathConnectedSpace_orthonormalFrames [ConnectedSpace M]
    [Nonempty (OrientedFrameBundle o)] :
    PathConnectedSpace (OrientedOrthonormalFrameBundle o) :=
  ⟨Nonempty.map (orthonormalFrame o) inferInstance, fun p q => by
    have h := (OrientedFrameBundle.joined p.1 q.1).map (map_continuous (orthonormalFrame o))
    rwa [orthonormalFrame_coe, orthonormalFrame_coe] at h⟩

end Orthonormal

end FurtherNotions.SpinReduction
