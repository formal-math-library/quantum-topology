/-
The volume of an orbifold over the three-sphere, off a link and an arc.
-/
import Canon.Lemmas.InstantonFloer.HopfField
import Canon.Lemmas.MeasureTheory.RestrictMap
import Canon.Lemmas.MeasureTheory.SphereImage
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere
import Canon.Lemmas.FurtherProofs.SingularForms.Stars

/-!
# The volume over the complement of a link

The three-sphere carries its round measure and, over the complement of a link and an arc, a metric
with given Gram matrices.  The volume of the metric is the round measure with the root of the
determinant of the Gram matrices as density.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.map_volume`: the volume of an open set of a manifold over
  the sphere, on which the projection is injective.
* `FurtherProofs.Orbifold.IsSphere.map_volume`: the volume of an orbifold which is the sphere.
* `FurtherProofs.Orbifold.IsSphere.integral_comp`: integrals over the orbifold.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology ENNReal
open Set SingularInstanton Manifold Filter MeasureTheory Module Metric
open Quaternion (linearIsometryEquivTuple)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The volume of the parallelepiped of a unit quaternion and three tangent vectors. -/
theorem volume_parallelepiped_mul_imUnit {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    volume (parallelepiped fun i : Option (Fin 3) => i.elim (linearIsometryEquivTuple x)
      fun i => linearIsometryEquivTuple (∑ a, M i a • (x * imUnit a))) =
        ENNReal.ofReal |M.det| := by
  let L : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] := ⟨LinearMap.mulLeft ℝ x, fun v => by simp [hx]⟩
  let Q := linearIsometryEquivTuple
  let K : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (Q.symm.trans (L.toLinearIsometryEquiv rfl)).trans Q
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let w : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i =>
    (finSuccEquiv 3 i).elim (Q 1) fun i => Q (∑ a, M i a • imUnit a)
  have h1 : (parallelepiped fun i : Option (Fin 3) => i.elim (Q x)
      fun i => Q (∑ a, M i a • (x * imUnit a))) = K '' parallelepiped w := by
    refine .trans ?_ (image_parallelepiped K.toLinearEquiv.toLinearMap w).symm
    rw [← parallelepiped_comp_equiv _ (finSuccEquiv 3)]
    refine congrArg parallelepiped (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [w, K, L]
  have h2 : b.toBasis.det w = M.det := by
    have h3 (i j : Fin 3) : b.toBasis.toMatrix w i.succ j.succ = M j i := by
      obtain ⟨-, e1, e2, e3⟩ := sum_smul_imUnit_components (M j)
      fin_cases i
      exacts [e1, e2, e3]
    have h4 (i : Fin 4) : b.toBasis.toMatrix w i 0 = if i = 0 then 1 else 0 := by
      fin_cases i <;> simp [b, w, Q, Basis.toMatrix_apply]
    have h5 : (b.toBasis.toMatrix w).submatrix (Fin.succAbove 0) Fin.succ = Mᵀ := Matrix.ext h3
    rw [Basis.det_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ, h5]
    simp [h4]
  refine (congrArg volume h1).trans ?_
  rw [K.image_eq_preimage_symm, K.symm.measurePreserving.measure_preimage_emb
    K.symm.toHomeomorph.measurableEmbedding, ← h2, ← Measure.addHaar_parallelepiped,
    b.addHaar_eq_volume]

namespace IsReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N}

/-- The determinant of the turning matrices is continuous. -/
theorem continuousOn_det (h : IsReading V G A₀ R F p) :
    ContinuousOn (fun x => (R x).det) (V ∩ sphere 0 1) := by
  refine (continuous_id.matrix_det (R := ℝ)).comp_continuousOn
    (continuousOn_pi.2 fun i => continuousOn_pi.2 fun a => ?_)
  have h1 : SmoothOn (fun x => R x i a) (V ∩ sphere 0 1) :=
    ContDiffOn.mono (h.smoothOn i a) fun x hx => hx.1
  exact h1.continuousOn inter_subset_right

/-- The density of the metric is measurable over `V`. -/
theorem aemeasurable_density (h : IsReading V G A₀ R F p) (μ : Measure (EuclideanSpace ℝ (Fin 4)))
    {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : MeasurableSet S)
    (hSV : ∀ q ∈ S, toQuaternion q ∈ V ∩ sphere 0 1) :
    AEMeasurable (fun q => ENNReal.ofReal √(G (toQuaternion q)).det) (μ.restrict S) := by
  have h1 : ContinuousOn (fun q => ENNReal.ofReal (R (toQuaternion q)).det⁻¹) S :=
    ENNReal.continuous_ofReal.comp_continuousOn ((h.continuousOn_det.comp
      linearIsometryEquivTuple.symm.continuous.continuousOn hSV).inv₀
        fun x hx => (h.det_pos (hSV x hx).1).ne')
  refine (h1.aemeasurable hS).congr (ae_restrict_of_forall_mem hS fun x hx => ?_)
  beta_reduce
  rw [h.sqrt_det (hSV x hx).1]

variable [I.Boundaryless]

/-- The projection is open over `V`. -/
theorem image_mem_nhdsWithin (h : IsReading V G A₀ R F p) (hy : p y ∈ V) {W : Set N}
    (hW : W ∈ 𝓝 y) : (fun z => linearIsometryEquivTuple (p z)) '' W ∈
      𝓝[sphere 0 1] linearIsometryEquivTuple (p y) := by
  obtain ⟨Ψ, hΨ, h1, h2⟩ := h.exists_section hy
  have h3 : Tendsto (fun x => (extChartAt I y).symm (Ψ x)) (𝓝 (p y)) (𝓝 y) := by
    have h4 := (continuousAt_extChartAt_symm (I := I) y).tendsto
    rw [extChartAt_to_inv, ← h1.self_of_nhds] at h4
    exact h4.comp hΨ.continuousAt
  have h4 := (linearIsometryEquivTuple.symm.continuous.tendsto' (linearIsometryEquivTuple (p y)) _
    (LinearIsometryEquiv.symm_apply_apply _ _)).eventually (h2.and (h3.eventually hW))
  refine mem_inf_principal.2 (h4.mono fun x hx hx' => ⟨_, hx.2, ?_⟩)
  dsimp only
  rw [hx.1, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 hx', inv_one, one_smul,
    LinearIsometryEquiv.apply_symm_apply]

/-- The images of open sets over `V` are measurable. -/
theorem measurableSet_image (h : IsReading V G A₀ R F p) {W : Set N} (hW : IsOpen W)
    (hWV : MapsTo p W V) : MeasurableSet ((fun z => linearIsometryEquivTuple (p z)) '' W) := by
  set S := (fun z => linearIsometryEquivTuple (p z)) '' W
  have h1 : S = sphere 0 1 ∩ interior {x | x ∈ sphere 0 1 → x ∈ S} := by
    refine Subset.antisymm ?_ fun x hx => interior_subset hx.2 hx.1
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans (h.norm_eq_one y)),
      mem_interior_iff_mem_nhds.2 (mem_inf_principal.1
        (h.image_mem_nhdsWithin (hWV hy) (hW.mem_nhds hy)))⟩
  rw [h1]
  exact isClosed_sphere.measurableSet.inter isOpen_interior.measurableSet

/-- The projection is locally injective over `V`. -/
theorem exists_injOn (h : IsReading V G A₀ R F p) (hy : p y ∈ V) {W : Set N} (hW : W ∈ 𝓝 y) :
    ∃ U ⊆ W, IsOpen U ∧ y ∈ U ∧ U ⊆ (chartAt H y).source ∧ MapsTo p U V ∧ InjOn p U := by
  obtain ⟨Ψ, -, h1, -⟩ := h.exists_section hy
  obtain ⟨k, hk, h2⟩ := h.exists_gauge hy
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem h1 hW)
    (inter_mem ((T.isOpen_source k).mem_nhds hk) (chart_source_mem_nhds H y)))
  have h3 : U ⊆ (extChartAt I y).source := fun z hz => by
    rw [extChartAt_source]
    exact (hU hz).2.2
  exact ⟨U, fun z hz => (hU hz).1.2, hUo, hyU, fun z hz => (hU hz).2.2,
    fun z hz => (h2 z (hU hz).2.1).1, fun z hz z' hz' hzz => (extChartAt I y).injOn (h3 hz) (h3 hz')
      ((hU hz).1.1.symm.trans ((congrArg Ψ hzz).trans (hU hz').1.1))⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N]

/-- The volume of a measurable set in one chart, on which the projection is injective. -/
theorem volume_eq_lintegral (h : IsReading V G A₀ R F p) {c : N} {A : Set N} (hA : MeasurableSet A)
    (hAc : A ⊆ (chartAt H c).source) (hAV : MapsTo p A V) (hi : InjOn p A) :
    T.volume A = ∫⁻ q in (fun z => linearIsometryEquivTuple (p z)) '' A,
      ENNReal.ofReal √(G (toQuaternion q)).det
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val := by
  have hAc' : A ⊆ (extChartAt I c).source := by rwa [extChartAt_source]
  let μ := (finBasis ℝ E).addHaar
  set s := (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' A with hs
  have hsm : MeasurableSet s := measurableSet_extChartAt_target_inter_preimage c hA
  let Q := linearIsometryEquivTuple
  let q := p ∘ (extChartAt I c).symm
  have hf : (fun z => Q (q z)) '' s = (fun z => Q (p z)) '' A := by
    rw [hs, ← (extChartAt I c).image_eq_target_inter_inv_preimage hAc', image_image]
    exact image_congr fun y hy => congrArg (Q ∘ p) ((extChartAt I c).left_inv (hAc' hy))
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ E + 1 := by
    let B : Basis (Fin 3) ℝ E := (T.isLocalFrameOn _).toBasisAt (T.mem_source_index c)
    rw [finrank_eq_card_basis B, finrank_euclideanSpace_fin, Fintype.card_fin]
  have hV : ∀ z ∈ s, q z ∈ V ∩ sphere 0 1 := fun z hz =>
    ⟨hAV hz.2, mem_sphere_zero_iff_norm.2 (h.norm_eq_one _)⟩
  have hp : ∀ z ∈ s, ContDiffAt ℝ ∞ q z := fun z hz => (h.contMDiff.contMDiffAt.comp z
    ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless c).mem_nhds hz.1))).contDiffAt
  have hfi : InjOn (fun z => Q (q z)) s := fun z hz z' hz' hzz =>
    (extChartAt I c).symm.injOn hz.1 hz'.1 (hi hz.2 hz'.2 (Q.injective hzz))
  have hR : ContinuousOn (fun z => (R (q z)).det) s := h.continuousOn_det.comp
    (fun z hz => (hp z hz).continuousAt.continuousWithinAt) hV
  have hfs : MeasurableSet ((fun z => Q (q z)) '' s) := hsm.image_of_continuousOn_injOn
    (fun z hz => (Q.continuous.continuousAt.comp (hp z hz).continuousAt).continuousWithinAt) hfi
  rw [frameVolume_apply_of_subset T.frame c hA hAc, chartVolume_apply T.frame c hA, ← hf,
    setLIntegral_toSphere_image (ι := Fin 3) (f := fun z => Q (q z)) μ hsm volume
      (f' := fun z => Q.toContinuousLinearEquiv.toContinuousLinearMap ∘L fderiv ℝ q z)
      (fun z hz => (Q.toContinuousLinearEquiv.hasFDerivAt.comp z
        ((hp z hz).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt) hfi
      (J := fun z => ENNReal.ofReal (R (q z)).det * chartDensity T.frame c z) hd
      (fun z hz => (Q.norm_map _).trans (h.norm_eq_one _)) ?_ ?_ ?_]
  · refine setLIntegral_congr_fun hsm fun z hz => ?_
    have h1 : toQuaternion (Q (q z)) = q z := Q.symm_apply_apply _
    have h2 := h.det_pos (hV z hz).1
    rw [h1, h.sqrt_det (hV z hz).1, mul_right_comm, ← ENNReal.ofReal_mul h2.le,
      mul_inv_cancel₀ h2.ne', ENNReal.ofReal_one, one_mul]
  · exact (ENNReal.continuous_ofReal.comp_continuousOn hR).aemeasurable hsm |>.mul
      (((T.continuousOn_chartDensity c).mono inter_subset_left).aemeasurable hsm)
  · intro z hz
    have h1 : chartDensity T.frame c z =
        (μ (parallelepiped fun i => chartVectorField (T.frame i) c z))⁻¹ := by
      unfold chartDensity
      congr 3
      exact funext fun i => tangentCoordChange_apply_eq_chartVectorField (T.frame i) c hz.1
    have h2 : chartDensity T.frame c z ≠ 0 := fun h0 => by
      simpa [h0] using T.toReal_chartDensity_pos c hz.1
    have h3 := T.chartDensity_ne_top c hz.1
    rw [h1, ne_eq, ENNReal.inv_eq_zero] at h2
    rw [h1, ne_eq, ENNReal.inv_eq_top] at h3
    have h4 (i : Fin 3) : fderiv ℝ q z (chartVectorField (T.frame i) c z) =
        ∑ a, R (q z) i a • (q z * imUnit a) :=
      (fderiv_comp_extChartAt_symm_chartVectorField (T.frame i) c hz.1
        (h.contMDiff.mdifferentiableAt (by simp))).trans (h.mfderiv_frame i (hV z hz).1)
    refine ⟨fun i => chartVectorField (T.frame i) c z, h3, ?_⟩
    rw [h1, mul_assoc, ENNReal.inv_mul_cancel h3 h2, mul_one, ← abs_of_pos (h.det_pos (hV z hz).1),
      ← volume_parallelepiped_mul_imUnit (x := q z) (h.norm_eq_one _)]
    refine congrArg volume (congrArg parallelepiped (funext fun i => ?_))
    rcases i with _ | i
    exacts [rfl, congrArg Q (h4 i)]
  · refine h.aemeasurable_density _ hfs ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (congrArg (· ∈ V ∩ sphere 0 1) (Q.symm_apply_apply (q z))).mpr (hV z hz)

/-- The volume of an open set in one chart, on which the projection is injective. -/
theorem map_volume_of_subset (h : IsReading V G A₀ R F p) {c : N} {W : Set N} (hW : IsOpen W)
    (hWc : W ⊆ (chartAt H c).source) (hWV : MapsTo p W V) (hi : InjOn p W) :
    (T.volume.restrict W).map (fun z => linearIsometryEquivTuple (p z)) =
      (((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val).withDensity fun q =>
        ENNReal.ofReal √(G (toQuaternion q)).det).restrict
          ((fun z => linearIsometryEquivTuple (p z)) '' W) := by
  have hm : Measurable fun z => linearIsometryEquivTuple (p z) :=
    (linearIsometryEquivTuple.continuous.comp h.contMDiff.continuous).measurable
  ext B hB
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), Measure.restrict_apply hB,
    withDensity_apply _ (hB.inter (h.measurableSet_image hW hWV)), h.volume_eq_lintegral
      ((hm hB).inter hW.measurableSet) (inter_subset_right.trans hWc)
      (hWV.mono_left inter_subset_right) (hi.mono inter_subset_right), inter_comm,
    image_inter_preimage, inter_comm]

/-- **The volume** of an open set on which the projection is injective. -/
theorem map_volume (h : IsReading V G A₀ R F p) {W : Set N} (hW : IsOpen W) (hi : InjOn p W)
    (hV : MapsTo p W V) :
    (T.volume.restrict W).map (fun y => linearIsometryEquivTuple (p y)) =
      (((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val).withDensity fun q =>
        ENNReal.ofReal √(G (toQuaternion q)).det).restrict {q | toQuaternion q ∈ p '' W} := by
  have hm : Measurable fun z => linearIsometryEquivTuple (p z) :=
    (linearIsometryEquivTuple.continuous.comp h.contMDiff.continuous).measurable
  have hS : {q | toQuaternion q ∈ p '' W} = (fun z => linearIsometryEquivTuple (p z)) '' W :=
    ext fun q => exists_congr fun y => and_congr_right fun _ =>
      LinearIsometryEquiv.eq_symm_apply linearIsometryEquivTuple
  rw [hS]
  refine map_restrict_eq_of_forall hm hW.measurableSet (h.measurableSet_image hW hV)
    (fun y hy z hz hyz => hi hy hz (linearIsometryEquivTuple.injective hyz)) fun y hy => ?_
  obtain ⟨U, hUW, hU, hyU, hUc, hUV, hUi⟩ := h.exists_injOn (hV hy) (hW.mem_nhds hy)
  refine ⟨U, hUW, nhdsWithin_mono _ ?_ (h.image_mem_nhdsWithin (hV hy) (hU.mem_nhds hyU)),
    h.measurableSet_image hU hUV, h.map_volume_of_subset hU hUc hUV hUi⟩
  rintro _ ⟨z, -, rfl⟩
  exact mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans (h.norm_eq_one z))

end IsReading

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {V : Set ℍ[ℝ]}
  {G R : Gram} {A₀ : Form} {F : QuaternionBundle T} {r : X → ℍ[ℝ]}

/-- The map to the sphere is continuous. -/
theorem continuous (h : IsSphere V G A₀ R F r) : Continuous r :=
  (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 h.isReading.contMDiff.continuous

/-- The points of the orbifold go to unit quaternions. -/
theorem norm_eq_one (h : IsSphere V G A₀ R F r) (x : X) : ‖r x‖ = 1 := by
  have h1 := h.isReading.norm_eq_one (lift x)
  rwa [Function.comp_apply, proj_lift] at h1

/-- The points over `V` form an open set of the manifold above the orbifold. -/
theorem isOpen (h : IsSphere V G A₀ R F r) : IsOpen ((r ∘ proj) ⁻¹' V : Set (Cover I X)) :=
  isClosed_compl_iff.1 h.isThin.isClosed

/-- The points over `V` form an open set of the orbifold. -/
theorem isOpen_preimage (h : IsSphere V G A₀ R F r) : IsOpen (r ⁻¹' V) :=
  (isOpenQuotientMap_proj I X).isQuotientMap.isOpen_preimage.1 h.isOpen

/-- The points of `V` are those of the orbifold over `V`. -/
theorem image_preimage (h : IsSphere V G A₀ R F r) :
    (fun x => linearIsometryEquivTuple (r x)) '' (r ⁻¹' V) = {q | toQuaternion q ∈ V} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hq
    obtain ⟨x, hx⟩ := h.subset_range hq
    exact ⟨x, mem_preimage.2 (hx ▸ hq),
      (LinearIsometryEquiv.eq_symm_apply linearIsometryEquivTuple).1 hx⟩

variable [I.Boundaryless]

/-- The set `V` is measurable. -/
theorem measurableSet (h : IsSphere V G A₀ R F r) : MeasurableSet {q | toQuaternion q ∈ V} := by
  rw [← h.image_preimage, ← image_preimage_eq (r ⁻¹' V) (isOpenQuotientMap_proj I X).surjective,
    image_image]
  exact h.isReading.measurableSet_image h.isOpen fun y hy => hy

variable [MeasurableSpace X] [BorelSpace X]

/-- **The volume** over the complement of the link and the arc. -/
theorem map_volume (h : IsSphere V G A₀ R F r) :
    (T.volume.restrict (r ⁻¹' V)).map (fun x => linearIsometryEquivTuple (r x)) =
      (((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val).withDensity fun q =>
        ENNReal.ofReal √(G (toQuaternion q)).det).restrict {q | toQuaternion q ∈ V} := by
  have hm : Measurable fun x => linearIsometryEquivTuple (r x) :=
    (linearIsometryEquivTuple.continuous.comp h.continuous).measurable
  rw [← h.image_preimage]
  refine map_restrict_eq_of_forall hm h.isOpen_preimage.measurableSet
    (h.image_preimage ▸ h.measurableSet) (fun y hy z hz hyz => h.injective
      (linearIsometryEquivTuple.injective hyz)) fun x hx => ?_
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_proj I X).surjective x
  obtain ⟨U, hUW, hU, hyU, hUc, hUV, hUi⟩ := h.isReading.exists_injOn hx (h.isOpen.mem_nhds hx)
  have h1 := T.map_restrict_of_encard_eq hU (k := 1) fun u hu _ => encard_eq_one.2 ⟨u,
    Subset.antisymm (fun z hz => hUi hz.1 hu (congrArg r hz.2)) (singleton_subset_iff.2 ⟨hu, rfl⟩)⟩
  rw [Nat.cast_one, one_smul] at h1
  refine ⟨proj '' U, image_subset_iff.2 hUW, ?_, ?_, ?_⟩
  · rw [image_image]
    refine nhdsWithin_mono _ ?_ (h.isReading.image_mem_nhdsWithin hx (hU.mem_nhds hyU))
    rintro _ ⟨z, -, rfl⟩
    exact mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans (h.norm_eq_one z))
  · rw [image_image]
    exact h.isReading.measurableSet_image hU hUV
  · rw [← h1, Measure.map_map hm continuous_proj.measurable, image_image]
    exact h.isReading.map_volume_of_subset hU hUc hUV hUi

/-- Integrals over the orbifold are integrals over the sphere. -/
theorem integral_comp (h : IsSphere V G A₀ R F r) {φ : ℍ[ℝ] → ℝ} (hc : ContinuousOn φ V)
    (hφ : ∀ q, q ∉ V → φ q = 0) :
    ∫ x, φ (r x) ∂T.volume = sphereIntegral fun q => √(G q).det * φ q := by
  have hm : Measurable fun x => linearIsometryEquivTuple (r x) :=
    (linearIsometryEquivTuple.continuous.comp h.continuous).measurable
  have h0 : T.volume.restrict (r ⁻¹' V) = T.volume := Measure.restrict_eq_self_of_ae_mem
    (T.ae_volume_iff.2 ((measure_eq_zero_iff_ae_notMem.1 h.isThin.measure_eq_zero).mono
      fun y hy => not_not.1 hy))
  have h1 : ∫ x, φ (r x) ∂T.volume = ∫ q, φ (toQuaternion q) ∂(T.volume.restrict (r ⁻¹' V)).map
      fun x => linearIsometryEquivTuple (r x) := by
    rw [integral_map hm.aemeasurable, h0]
    · rfl
    · rw [h.map_volume]
      exact (hc.comp linearIsometryEquivTuple.symm.continuous.continuousOn
        fun q hq => hq).aestronglyMeasurable h.measurableSet
  rw [h1, h.map_volume, restrict_withDensity h.measurableSet,
    integral_withDensity_eq_integral_toReal_smul₀
      (h.isReading.aemeasurable_density _ h.measurableSet ?_)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by rw [hφ _ hq, smul_zero],
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
  · refine integral_congr_ae (.of_forall fun q => ?_)
    simp [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  · intro q hq
    obtain ⟨x, hx⟩ := h.subset_range hq
    exact ⟨hq, hx ▸ mem_sphere_zero_iff_norm.2 (h.norm_eq_one x)⟩

end FurtherProofs.Orbifold.IsSphere
