/-
The volume of an orbifold over the product of the line and the three-sphere, off a surface and a
sheet.
-/
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.FurtherProofs.SingularCobordism.Descent
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold
import Canon.Lemmas.FurtherProofs.SingularCobordism.SelfDual
import Canon.Lemmas.FurtherProofs.SingularForms.Volume

/-!
# The volume over a cobordism

The product `ℝ × S³` carries the measure of the line and the round sphere and, over the complement
of a surface and a sheet, a metric with given Gram matrices.  The volume of the metric is this
measure with the root of the determinant of the Gram matrices as density.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.volume_eq_lintegral`: the volume of a set of a
  manifold over `ℝ × S³`, on which the projection is injective.
* `FurtherProofs.Orbifold.IsCobordism.map_volume`: **the volume** of an orbifold which is
  `ℝ × S³`.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology ENNReal
open Set SingularInstanton Manifold Filter MeasureTheory Module
open Quaternion (linearIsometryEquivTuple)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The volume of the parallelepiped of a unit quaternion and four tangent vectors of `ℝ × S³`. -/
theorem volume_parallelepiped_prod_mul_imUnit {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (volume : Measure ℝ).prod volume (parallelepiped fun i : Option (Fin 4) =>
      i.elim (0, linearIsometryEquivTuple x) fun i => (M i 0,
        linearIsometryEquivTuple (∑ a : Fin 3, M i a.succ • (x * imUnit a)))) =
          ENNReal.ofReal |M.det| := by
  let Q := linearIsometryEquivTuple
  let e (i : Option (Fin 4)) : ℝ × EuclideanSpace ℝ (Fin 4) :=
    i.elim (0, Q x) (Fin.cons (1, 0) fun a => (0, Q (x * imUnit a)))
  -- the parallelepiped of the frame
  have h1 : (volume : Measure ℝ).prod volume (parallelepiped e) = 1 := by
    have h1 := volume_parallelepiped_mul_imUnit hx 1
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Matrix.det_one, abs_one, ENNReal.ofReal_one] at h1
    have h2 := prod_parallelepiped_option (volume : Measure (EuclideanSpace ℝ (Fin 4)))
      (fun i : Option (Fin 3) => i.elim (Q x) fun i => Q (x * imUnit i)) one_pos
    rw [h1, ENNReal.ofReal_one, one_mul] at h2
    rw [← h2, ← parallelepiped_comp_equiv e
      ((Equiv.swap none (some none)).trans (finSuccEquiv 3).symm.optionCongr)]
    refine congrArg _ (congrArg _ (funext fun i => ?_))
    rcases i with _ | _ | i
    · rfl
    · rfl
    · rw [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
  let A : Matrix (Option (Fin 4)) (Option (Fin 4)) ℝ := fun i j =>
    i.elim (j.elim 1 0) fun i => j.elim 0 (M i)
  have h2 : A.det = M.det := by
    let σ := (Equiv.optionEquivSumPUnit.{0} (Fin 4)).symm
    have h2 : A.submatrix σ σ = .fromBlocks M 0 0 1 :=
      Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> rfl
    rw [← Matrix.det_submatrix_equiv_self σ, h2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      mul_one]
  have h3 : ⊤ ≤ Submodule.span ℝ (range e) := by
    by_contra hc
    have h3 := Measure.addHaar_submodule ((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin 4)))) _ fun h => hc h.ge
    refine one_ne_zero (h1.symm.trans (measure_mono_null ?_ h3))
    rintro _ ⟨t, -, rfl⟩
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have h4 := addHaar_parallelepiped_eq_mul ((volume : Measure ℝ).prod
    (volume : Measure (EuclideanSpace ℝ (Fin 4)))) (basisOfTopLeSpanOfCardEqFinrank e h3 (by simp))
      fun i => ∑ j, A i j • basisOfTopLeSpanOfCardEqFinrank e h3 (by simp) j
  rw [Basis.det_sum_smul, coe_basisOfTopLeSpanOfCardEqFinrank, h1, mul_one, h2] at h4
  rw [← h4]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  rw [Fintype.sum_option]
  rcases i with _ | i
  · exact ((congrArg _ (Finset.sum_eq_zero fun j _ => zero_smul ℝ (e (some j)))).trans
      ((add_zero _).trans (one_smul ℝ _))).symm
  · have h5 : ∑ j, M i j • e (some j) =
        (M i 0, Q (∑ a : Fin 3, M i a.succ • (x * imUnit a))) := by
      rw [Fin.sum_univ_succ, map_sum]
      simp only [map_smul]
      refine Prod.ext ?_ ?_ <;> simp [e, Prod.fst_sum, Prod.snd_sum]
    exact ((congrArg₂ _ (zero_smul ℝ (e none)) h5).trans (zero_add _)).symm

namespace IsCobordismReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
  {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]} {y : N} (h : IsCobordismReading W G A₀ R F p)
include h

/-- The determinant of the turning matrices is continuous. -/
theorem continuousOn_det :
    ContinuousOn (fun q : ℝ × ℍ[ℝ] => (R q.1 q.2).det) {q | q.2 ∈ W q.1 ∧ ‖q.2‖ = 1} := by
  refine (continuous_id.matrix_det (R := ℝ)).comp_continuousOn
    (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => ?_)
  have h1 {q : ℝ × ℍ[ℝ]} (hq : ‖q.2‖ = 1) : ‖q.2‖⁻¹ • q.2 = q.2 := by rw [hq, inv_one, one_smul]
  refine ((h.isSmoothOver μ ν).continuousOn.mono fun q hq => ?_).congr fun q hq => ?_
  · exact (congrArg (· ∈ W q.1) (h1 hq.2)).mpr hq.1
  · exact congrArg (R q.1 · μ ν) (h1 hq.2).symm

/-- The density of the metric is measurable over `W`. -/
theorem aemeasurable_density (m : Measure (ℝ × EuclideanSpace ℝ (Fin 4)))
    {S : Set (ℝ × EuclideanSpace ℝ (Fin 4))} (hS : MeasurableSet S)
    (hSW : ∀ q ∈ S, toQuaternion q.2 ∈ W q.1 ∧ ‖toQuaternion q.2‖ = 1) :
    AEMeasurable (fun q => ENNReal.ofReal √(G q.1 (toQuaternion q.2)).det) (m.restrict S) := by
  have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
      ENNReal.ofReal (R q.1 (toQuaternion q.2)).det⁻¹) S :=
    ENNReal.continuous_ofReal.comp_continuousOn ((h.continuousOn_det.comp (continuous_fst.prodMk
      (linearIsometryEquivTuple.symm.continuous.comp continuous_snd)).continuousOn hSW).inv₀
        fun q hq => (h.det_pos (hSW q hq).1).ne')
  refine (h1.aemeasurable hS).congr (ae_restrict_of_forall_mem hS fun q hq => ?_)
  beta_reduce
  rw [h.sqrt_det (hSW q hq).1]

variable [I.Boundaryless]

/-- The projection is locally injective over `W`. -/
theorem exists_injOn (hy : (p y).2 ∈ W (p y).1) : ∃ U, IsOpen U ∧ y ∈ U ∧
    U ⊆ (chartAt H y).source ∧ (∀ z ∈ U, (p z).2 ∈ W (p z).1) ∧ InjOn p U := by
  obtain ⟨Ψ, -, h1, -⟩ := h.exists_section hy
  obtain ⟨k, hk, h2⟩ := h.exists_gauge hy
  obtain ⟨U, hU, hUo, hyU⟩ := mem_nhds_iff.1 (inter_mem h1
    (inter_mem ((T.isOpen_source k).mem_nhds hk) (chart_source_mem_nhds H y)))
  have h3 : U ⊆ (extChartAt I y).source := fun z hz => by
    rw [extChartAt_source]
    exact (hU hz).2.2
  exact ⟨U, hUo, hyU, fun z hz => (hU hz).2.2, fun z hz => (h2 z (hU hz).2.1).1,
    fun z hz z' hz' hzz => (extChartAt I y).injOn (h3 hz) (h3 hz')
      ((hU hz).1.symm.trans ((congrArg Ψ hzz).trans (hU hz').1))⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N]

/-- The volume of a measurable set in one chart, on which the projection is injective; its image is
measurable. -/
theorem volume_eq_lintegral {c : N} {A : Set N} (hA : MeasurableSet A)
    (hAc : A ⊆ (chartAt H c).source) (hAW : ∀ z ∈ A, (p z).2 ∈ W (p z).1) (hi : InjOn p A) :
    MeasurableSet ((fun z => ((p z).1, linearIsometryEquivTuple (p z).2)) '' A) ∧ T.volume A =
      ∫⁻ q in (fun z => ((p z).1, linearIsometryEquivTuple (p z).2)) '' A,
        ENNReal.ofReal √(G q.1 (toQuaternion q.2)).det ∂cylinderMeasure := by
  have hAc' : A ⊆ (extChartAt I c).source := by rwa [extChartAt_source]
  let μ := (finBasis ℝ E).addHaar
  set s := (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' A with hs
  have hsm : MeasurableSet s := measurableSet_extChartAt_target_inter_preimage c hA
  let Q : (ℝ × ℍ[ℝ]) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr linearIsometryEquivTuple.toContinuousLinearEquiv
  let q := p ∘ (extChartAt I c).symm
  have hf : (fun z => Q (q z)) '' s = (fun z => Q (p z)) '' A := by
    rw [hs, ← (extChartAt I c).image_eq_target_inter_inv_preimage hAc', image_image]
    exact image_congr fun y hy => congrArg (Q ∘ p) ((extChartAt I c).left_inv (hAc' hy))
  have hd : finrank ℝ E = finrank ℝ ℝ + 3 := by
    let B : Basis (Fin 4) ℝ E := (T.isLocalFrameOn _).toBasisAt (T.mem_source_index c)
    rw [finrank_eq_card_basis B, finrank_self, Fintype.card_fin]
  have hW : ∀ z ∈ s, (q z).2 ∈ W (q z).1 ∧ ‖(q z).2‖ = 1 := fun z hz =>
    ⟨hAW _ hz.2, h.norm_eq_one _⟩
  have hp : ∀ z ∈ s, ContDiffAt ℝ ∞ q z := fun z hz => (h.contMDiff.contMDiffAt.comp z
    ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless c).mem_nhds hz.1))).contDiffAt
  have hfi : InjOn (fun z => Q (q z)) s := fun z hz z' hz' hzz =>
    (extChartAt I c).symm.injOn hz.1 hz'.1 (hi hz.2 hz'.2 (Q.injective hzz))
  have hR : ContinuousOn (fun z => (R (q z).1 (q z).2).det) s := h.continuousOn_det.comp
    (fun z hz => (hp z hz).continuousAt.continuousWithinAt) hW
  have hfs : MeasurableSet ((fun z => Q (q z)) '' s) := hsm.image_of_continuousOn_injOn
    (fun z hz => (Q.continuous.continuousAt.comp (hp z hz).continuousAt).continuousWithinAt) hfi
  refine ⟨hf ▸ hfs, ?_⟩
  refine (frameVolume_apply_of_subset T.frame c hA hAc).trans ((chartVolume_apply T.frame c
    hA).trans (.symm (.trans (congrArg (fun S => ∫⁻ q in S, ENNReal.ofReal
      √(G q.1 (toQuaternion q.2)).det ∂cylinderMeasure) hf.symm) ?_)))
  refine (setLIntegral_prod_toSphere_image (ι := Fin 4) (f := fun z => Q (q z)) μ hsm volume
    (volume : Measure ℝ) (f' := fun z => Q.toContinuousLinearMap ∘L fderiv ℝ q z)
    (fun z hz => (Q.hasFDerivAt.comp z
        ((hp z hz).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt) hfi
    (J := fun z => ENNReal.ofReal (R (q z).1 (q z).2).det * chartDensity T.frame c z)
    finrank_euclideanSpace_fin hd (fun z hz => (linearIsometryEquivTuple.norm_map _).trans
      (hW z hz).2) ?_ ?_ ?_).trans ?_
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
    have h4 (i : Fin 4) : fderiv ℝ q z (chartVectorField (T.frame i) c z) =
        (R (q z).1 (q z).2 i 0, ∑ a : Fin 3, R (q z).1 (q z).2 i a.succ • ((q z).2 * imUnit a)) :=
      (fderiv_comp_extChartAt_symm_chartVectorField (T.frame i) c hz.1
        (h.contMDiff.mdifferentiableAt (by simp))).trans (h.mfderiv_frame i (hW z hz).1)
    refine ⟨fun i => chartVectorField (T.frame i) c z, h3, ?_⟩
    rw [h1, mul_assoc, ENNReal.inv_mul_cancel h3 h2, mul_one,
      ← abs_of_pos (h.det_pos (hW z hz).1), ← volume_parallelepiped_prod_mul_imUnit (hW z hz).2]
    refine congrArg _ (congrArg parallelepiped (funext fun i => ?_))
    rcases i with _ | i
    exacts [rfl, congrArg Q (h4 i)]
  · refine h.aemeasurable_density _ hfs ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (congrArg (fun x => x ∈ W (q z).1 ∧ ‖x‖ = 1)
      (linearIsometryEquivTuple.symm_apply_apply (q z).2)).mpr (hW z hz)
  · refine setLIntegral_congr_fun hsm fun z hz => ?_
    have h1 : toQuaternion (Q (q z)).2 = (q z).2 := linearIsometryEquivTuple.symm_apply_apply _
    have h2 : (Q (q z)).1 = (q z).1 := rfl
    have h3 := h.det_pos (hW z hz).1
    beta_reduce
    rw [h1, h2, h.sqrt_det (hW z hz).1, mul_right_comm, ← ENNReal.ofReal_mul h3.le,
      mul_inv_cancel₀ h3.ne', ENNReal.ofReal_one, one_mul]

/-- The volume of an open set in one chart, on which the projection is injective. -/
theorem map_volume_of_subset {c : N} {U : Set N} (hU : IsOpen U) (hUc : U ⊆ (chartAt H c).source)
    (hUW : ∀ z ∈ U, (p z).2 ∈ W (p z).1) (hi : InjOn p U) :
    (T.volume.restrict U).map (fun z => ((p z).1, linearIsometryEquivTuple (p z).2)) =
      (cylinderMeasure.withDensity fun q => ENNReal.ofReal √(G q.1 (toQuaternion q.2)).det).restrict
        ((fun z => ((p z).1, linearIsometryEquivTuple (p z).2)) '' U) := by
  have hp := h.contMDiff.continuous
  have hm : Measurable fun z => ((p z).1, linearIsometryEquivTuple (p z).2) :=
    (hp.fst.prodMk (linearIsometryEquivTuple.continuous.comp hp.snd)).measurable
  ext B hB
  rw [Measure.map_apply hm hB, Measure.restrict_apply (hm hB), Measure.restrict_apply hB,
    withDensity_apply _ (hB.inter (h.volume_eq_lintegral hU.measurableSet hUc hUW hi).1),
    (h.volume_eq_lintegral ((hm hB).inter hU.measurableSet) (inter_subset_right.trans hUc)
      (fun z hz => hUW z hz.2) (hi.mono inter_subset_right)).2, inter_comm,
    image_inter_preimage, inter_comm]

end IsCobordismReading

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
  {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}

/-- **The volume** over the complement of surface and sheet. -/
theorem IsCobordism.map_volume (h : IsCobordism V G A₀ R F r) :
    T.volume.map (fun x => ((r x).1, linearIsometryEquivTuple (r x).2)) =
      (cylinderMeasure.restrict {p | toQuaternion p.2 ∈ V p.1}).withDensity fun p =>
        ENNReal.ofReal √(G p.1 (toQuaternion p.2)).det := by
  let f (x : X) : ℝ × EuclideanSpace ℝ (Fin 4) := ((r x).1, linearIsometryEquivTuple (r x).2)
  let D : Set (ℝ × EuclideanSpace ℝ (Fin 4)) := {p | toQuaternion p.2 ∈ V p.1}
  have hm : Measurable f := (h.continuous.fst.prodMk
    (linearIsometryEquivTuple.continuous.comp h.continuous.snd)).measurable
  have hi : Function.Injective f := fun x y hxy => h.injective
    (Prod.ext (Prod.ext_iff.1 hxy).1 (linearIsometryEquivTuple.injective (Prod.ext_iff.1 hxy).2))
  have hD {x : X} (hx : (r x).2 ∈ V (r x).1) : f x ∈ D :=
    (congrArg (· ∈ V (r x).1) (linearIsometryEquivTuple.symm_apply_apply _)).mpr hx
  -- countably many open sets on which the projection is injective
  have : SecondCountableTopology H := I.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (Cover I X) := ChartedSpace.secondCountable_of_sigmaCompact H _
  choose! U hU hyU hUc hUV hUi using fun (y : Cover I X) (hy : (r (proj y)).2 ∈ V (r (proj y)).1) =>
    h.isReading.exists_injOn hy
  obtain ⟨c, hcV, hcc, hc⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U)
    (s := {y : Cover I X | (r (proj y)).2 ∈ V (r (proj y)).1}) fun y hy =>
      mem_nhdsWithin_of_mem_nhds ((hU y hy).mem_nhds (hyU y hy))
  have hcc' := hcc.to_subtype
  have h1 (y : c) : MeasurableSet ((fun z => f (proj z)) '' U y) :=
    (h.isReading.volume_eq_lintegral (hU y (hcV y.2)).measurableSet (hUc y (hcV y.2))
      (hUV y (hcV y.2)) (hUi y (hcV y.2))).1
  have h2 : D = ⋃ y : c, (fun z => f (proj z)) '' U y := by
    refine Subset.antisymm (fun q hq => ?_) (iUnion_subset fun y => ?_)
    · obtain ⟨x, hx⟩ := h.mem_range hq
      obtain ⟨z, rfl⟩ := (isOpenQuotientMap_proj I X).surjective x
      obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 (hc (show (r (proj z)).2 ∈ V (r (proj z)).1 from
        hx ▸ hq))
      refine mem_iUnion.2 ⟨⟨y, hy⟩, z, hz, ?_⟩
      dsimp only [f]
      rw [hx]
      exact Prod.ext rfl (linearIsometryEquivTuple.apply_symm_apply _)
    · rintro _ ⟨z, hz, rfl⟩
      exact hD (hUV y (hcV y.2) z hz)
  have h3 : MeasurableSet D := h2 ▸ .iUnion h1
  have h4 : ∀ᵐ q ∂T.volume.map f, q ∈ D :=
    (ae_map_iff hm.aemeasurable h3).2 (h.ae_mem.mono fun x => hD)
  refine (Measure.restrict_eq_self_of_ae_mem h4).symm.trans ?_
  rw [← restrict_withDensity h3, h2, Measure.restrict_iUnion_congr]
  intro y
  have hy := hcV y.2
  have h5 := T.map_restrict_of_encard_eq (hU y hy) (k := 1) fun u hu _ => encard_eq_one.2 ⟨u,
    Subset.antisymm (fun z hz => hUi y hy hz.1 hu (congrArg r hz.2))
      (singleton_subset_iff.2 ⟨hu, rfl⟩)⟩
  rw [Nat.cast_one, one_smul] at h5
  have h6 : f ⁻¹' ((fun z => f (proj z)) '' U y) = proj '' U y := by
    rw [← image_image, preimage_image_eq _ hi]
  rw [Measure.restrict_map hm (h1 y), h6, ← h5, Measure.map_map hm continuous_proj.measurable]
  exact h.isReading.map_volume_of_subset (hU y hy) (hUc y hy) (hUV y hy) (hUi y hy)

end FurtherProofs.Orbifold
