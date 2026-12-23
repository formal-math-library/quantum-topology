/-
Sections and self-dual two-forms over bifolds with cylindrical ends in charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormComponents
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SelfDualPairs

/-!
# Sections and self-dual two-forms in the charts of a bifold with ends

The sections and the self-dual two-forms of the bundle of a bifold are functions, their values on
the vectors of orthonormal frames.  In a chart the components of a section and a self-dual two-form
at a point are a smooth invertible linear function of these values.  So estimates for the functions
and for the components in charts are the same.

## Main results

* `FurtherProofs.Orbifold.Official.isReadAt_toValue`: the components over a bifold.
* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.isReadAt_readValue`: the components over a
  bifold with cylindrical ends.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Matrix Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis
open FarTopology.Excision (selfDual)
open FarTopology.Excision.ParallelFrame (spinCLM)
open FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.PropertyP (FormSpace rotated valueTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Values

variable (R : Matrix (Fin 4) (Fin 4) ℝ)

/-- The values on the vectors of a frame are linear. -/
private def frameMap : End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := frameValue R
      map_add' := fun w w' => PiLp.ext fun i => by
        refine Fin.cases ?_ (fun a => ?_) i
        · simp [frameValue]
        · simp [frameValue, PropertyP.selfDual, rotated, Finset.sum_add_distrib]
          abel
      map_smul' := fun c w => PiLp.ext fun i => by
        refine Fin.cases ?_ (fun a => ?_) i
        · simp [frameValue]
        · simp [frameValue, PropertyP.selfDual, rotated, Finset.smul_sum, smul_comm c] }

/-- The linear equations of self-dual two-forms on the vectors of a frame. -/
private def equations : End3 × (Fin 4 → Fin 4 → End3) →L[ℝ]
    End3 × (Fin 4 → Fin 4 → End3) × (Fin 4 → Fin 4 → End3) × (Fin 3 → End3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (w.1 - skewOf (spinCLM w.1),
        fun μ ν => w.2 μ ν - skewOf (spinCLM (w.2 μ ν)), fun μ ν => w.2 ν μ + w.2 μ ν,
        fun a => rotated Rᵀ w.2 (a + 1).succ (a + 2).succ - rotated Rᵀ w.2 0 a.succ)
      map_add' := fun w w' => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp
          abel
        · funext μ ν
          simp
          abel
        · funext μ ν
          simp
          abel
        · funext a
          simp [rotated, Finset.sum_add_distrib]
          abel
      map_smul' := fun c w => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp [smul_sub]
        · funext μ ν
          simp [smul_sub]
        · funext μ ν
          simp
        · funext a
          simp [rotated, Finset.smul_sum, smul_comm c, smul_sub] }

/-- A two-form is zero if six of its values are. -/
private theorem eq_zero_of_swap {f : Fin 4 → Fin 4 → ℍ[ℝ]} (hf : ∀ j k, f k j = -f j k)
    (h : ∀ a : Fin 3, f 0 a.succ = 0 ∧ f (a + 1).succ (a + 2).succ = 0) (j k : Fin 4) :
    f j k = 0 := by
  have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
  have h0 (j : Fin 4) : f j j = 0 := self_eq_neg.1 (hf j j)
  have h1 : f 0 1 = 0 ∧ f 2 3 = 0 := h 0
  have h2 : f 0 2 = 0 ∧ f 3 1 = 0 := h 1
  have h3 : f 0 3 = 0 ∧ f 1 2 = 0 := h 2
  fin_cases j <;> fin_cases k <;>
    simp [h0, h1, h2, h3, hf 0 1, hf 0 2, hf 0 3, hf 2 3, hf 3 1, hf 1 2]

variable {R}

private theorem eq_zero_of_equations (hR : IsUnit R.det) {w : End3 × (Fin 4 → Fin 4 → End3)}
    (h : frameMap R w = 0) (h' : equations R w = 0) : w = 0 := by
  have h1 : spinCLM w.1 = 0 := congrArg (fun v : FormSpace => v 0) h
  have h2 (a : Fin 3) : spinCLM (rotated Rᵀ w.2 0 a.succ) +
      spinCLM (rotated Rᵀ w.2 (a + 1).succ (a + 2).succ) = 0 :=
    congrArg (fun v : FormSpace => v a.succ) h
  have h3 : w.1 - skewOf (spinCLM w.1) = 0 := congrArg Prod.fst h'
  have h4 (μ ν : Fin 4) : w.2 μ ν - skewOf (spinCLM (w.2 μ ν)) = 0 :=
    congrFun₂ (congrArg (fun v => v.2.1) h') μ ν
  have h5 (μ ν : Fin 4) : w.2 ν μ = -w.2 μ ν :=
    eq_neg_of_add_eq_zero_left (congrFun₂ (congrArg (fun v => v.2.2.1) h') μ ν)
  have h6 (a : Fin 3) : rotated Rᵀ w.2 (a + 1).succ (a + 2).succ = rotated Rᵀ w.2 0 a.succ :=
    sub_eq_zero.1 (congrFun (congrArg (fun v => v.2.2.2) h') a)
  have h7 (a : Fin 3) : spinCLM (rotated Rᵀ w.2 0 a.succ) = 0 := by
    have h7 := h2 a
    rwa [h6, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h7
  have h8 (j k : Fin 4) : rotated Rᵀ (fun μ ν => spinCLM (w.2 μ ν)) j k = 0 := by
    have h9 (j k : Fin 4) : rotated Rᵀ (fun μ ν => spinCLM (w.2 μ ν)) j k =
        spinCLM (rotated Rᵀ w.2 j k) := by
      simp [rotated]
    rw [h9]
    exact eq_zero_of_swap (f := fun j k => spinCLM (rotated Rᵀ w.2 j k))
      (fun j k => by rw [rotated_swap Rᵀ h5, map_neg])
        (fun a => ⟨h7 a, (congrArg spinCLM (h6 a)).trans (h7 a)⟩) j k
  have h9 : (fun μ ν => spinCLM (w.2 μ ν)) = 0 := by
    have h9 := congrArg (rotated Rᵀ⁻¹) (funext₂ h8)
    rw [PropertyP.rotated_rotated, Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),
      PropertyP.rotated_one] at h9
    rw [h9]
    funext μ ν
    simp [rotated]
  refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
  · rw [sub_eq_zero.1 h3, h1, map_zero]
    rfl
  · rw [sub_eq_zero.1 (h4 μ ν), congrFun₂ h9 μ ν]
    exact map_zero skewOf

/-- A section and a two-form at a point in another chart and another frame. -/
private def turnValues (J : Matrix (Fin 4) (Fin 4) ℝ) (h : End3) :
    End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] End3 × (Fin 4 → Fin 4 → End3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (star h * w.1 * h, fun μ ν => star h * rotated Jᵀ w.2 μ ν * h)
      map_add' := fun w w' => by
        refine Prod.ext ?_ ?_
        · simp [mul_add, add_mul]
        · funext μ ν
          simp [rotated, Finset.sum_add_distrib, mul_add, add_mul]
      map_smul' := fun c w => by
        refine Prod.ext ?_ ?_
        · simp [mul_smul_end3, smul_mul_end3]
        · funext μ ν
          simp [rotated, smul_comm _ c, ← Finset.smul_sum, mul_smul_end3, smul_mul_end3] }

private theorem isInvertible_turnValues {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : IsUnit J.det)
    {h : End3} (hh : IsRotation h) : (turnValues J h).IsInvertible := by
  have h1 : h * star h = 1 := FarTopology.Excision.FrameHolonomy.mul_star_of_isRotation hh
  have h2 (a : End3) : h * (star h * a * h) * star h = a := by
    rw [mul_assoc (star h), ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
  have h3 {a : End3} (ha : star h * a * h = 0) : a = 0 := by rw [← h2 a, ha, mul_zero, zero_mul]
  have hinj : Function.Injective (turnValues J h) := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h4 : rotated Jᵀ w.2 = 0 :=
      funext₂ fun μ ν => h3 (congrFun₂ (congrArg Prod.snd hw) μ ν)
    have h5 := congrArg (rotated Jᵀ⁻¹) h4
    rw [PropertyP.rotated_rotated, Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]),
      PropertyP.rotated_one] at h5
    refine Prod.ext (h3 (congrArg Prod.fst hw)) (h5.trans ?_)
    funext μ ν
    simp [rotated]
  exact ⟨(LinearEquiv.ofInjectiveEndo (turnValues J h).toLinearMap hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W R} {P : BifoldBundle A} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

private theorem contDiffOn_rotated (i : charts A) (w : Fin 4 → Fin 4 → End3) (j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => rotated (InstantonKnot.Official.root (overMetric g) i x)ᵀ w j k)
      (A.domain i) := by
  have h (j μ : Fin 4) := contDiffOn_euclidean.1
    (InstantonKnot.Official.contDiffOn_column (overMetric g) i j) μ
  exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
    ((h j μ).mul (h k ν)).smul contDiffOn_const

private theorem contDiffOn_frameMap (i : charts A) : ContDiffOn ℝ ∞
    (fun x => frameMap (InstantonKnot.Official.root (overMetric g) i x)) (A.domain i) :=
  contDiffOn_clm_apply.2 fun w => (PiLp.contDiff_toLp (n := ∞)).comp_contDiffOn
    (contDiffOn_pi.2 fun k => Fin.cases contDiffOn_const (fun a =>
      (spinCLM.contDiff.comp_contDiffOn (contDiffOn_rotated g i w.2 0 a.succ)).add
        (spinCLM.contDiff.comp_contDiffOn (contDiffOn_rotated g i w.2 _ _))) k)

private theorem contDiffOn_equations (i : charts A) : ContDiffOn ℝ ∞
    (fun x => equations (InstantonKnot.Official.root (overMetric g) i x)) (A.domain i) :=
  contDiffOn_clm_apply.2 fun w => contDiffOn_const.prodMk (contDiffOn_const.prodMk
    (contDiffOn_const.prodMk (contDiffOn_pi.2 fun a =>
      (contDiffOn_rotated g i w.2 _ _).sub (contDiffOn_rotated g i w.2 0 a.succ))))

variable {g} in
private theorem equations_eq_zero (v : SelfDualPair g P) {i : charts A} {x : Coord 4}
    (hx : x ∈ A.domain i) :
    equations (InstantonKnot.Official.root (overMetric g) i x) (v.1.1 i x, v.1.2 i x) = 0 := by
  obtain ⟨⟨γ, β⟩, hγ, hβ, hs⟩ := v
  refine Prod.ext ?_ (Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext (funext₂ fun μ ν => ?_)
    (funext fun a => ?_)))
  · exact sub_eq_zero.2 (InstantonKnot.Official.skewOf_spinValue (hγ.2.2.1 i x)).symm
  · exact sub_eq_zero.2 (InstantonKnot.Official.skewOf_spinValue (hβ.2.2.1 i x μ ν)).symm
  · exact eq_neg_iff_add_eq_zero.1 (hβ.2.2.2.1 i x μ ν)
  · have h1 := transpose_frameMatrix_mul g (Over.mk i x)
    have h2 := det_frameMatrix_pos g (Over.mk i x)
    rw [frameMatrix, Over.index_mk, Over.coord_mk hx] at h1 h2
    have h3 := selfDual_rotated (hβ.2.2.2.1 i x) h1 h2 a
    have h4 : selfDual g β i x = β i x := funext₂ (hs i x hx)
    rw [h4] at h3
    have h5 (w : End3) : (2 : ℝ) • w = w + w := two_smul ℝ w
    exact sub_eq_zero.2 (add_left_cancel (h3.trans (h5 _)))

/-- The components in the chart of a chosen point. -/
private theorem isReadAt_toValue_lift {y : Over A} (hy : lift (proj y) = y) :
    (quaternionBundle g ho hA hB).values.IsReadAt (fun v : SelfDualPair g P => toValue g hA v.1)
      (fun x => (A.chart y.index x : Bifold A))
        (fun v x => (v.1.1 y.index x, v.1.2 y.index x)) y.coord := by
  have hy' : y ∈ (metricFrame g ho hA).cover.source ((metricFrame g ho hA).cover.index
      (lift (A.chart y.index y.coord : Bifold A))) :=
    (congrArg (fun z => y ∈ (metricFrame g ho hA).cover.source
      ((metricFrame g ho hA).cover.index z)) hy).mpr
        ((metricFrame g ho hA).cover.mem_source_index y)
  obtain ⟨σ, hσ, hi, h⟩ := exists_read_toValue g ho hA hB hy'
  have hd := (A.isOpen_domain y.index).mem_nhds y.coord_mem
  have hm : ContMDiffAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ (Over.mk y.index) y.coord :=
    (Over.contMDiffOn_mk y.index).contMDiffAt hd
  refine MetricBundle.isReadAt_of_injective (φ := Over.mk y.index)
    (L := fun x => σ (Over.mk y.index x) ∘L
      frameMap (InstantonKnot.Official.root (overMetric g) y.index x))
    (N := fun x => equations (InstantonKnot.Official.root (overMetric g) y.index x))
    ⟨Over.diffeomorph A y.index, y.coord_mem, fun _ _ => rfl⟩ ((Over.mk_coord y).trans hy.symm)
    (ContDiffAt.clm_comp (ContMDiffAt.contDiffAt (hσ.comp_of_eq hm (Over.mk_coord y)))
      ((contDiffOn_frameMap g y.index).contDiffAt hd))
    ((contDiffOn_equations g y.index).contDiffAt hd)
    (fun v hv hv' => eq_zero_of_equations (det_frameMatrix_pos g y).ne'.isUnit (hi ?_) hv') ?_
  · rw [map_zero]
    exact (congrArg (fun z => σ z (frameMap (InstantonKnot.Official.root (overMetric g) y.index
      y.coord) v)) (Over.mk_coord y)).symm.trans hv
  · have h1 := hm.continuousAt.tendsto.eventually ((congrArg nhds (Over.mk_coord y)).symm ▸ h)
    filter_upwards [h1, hd] with x hx hxd
    refine ⟨?_, fun v => ⟨?_, ?_⟩⟩
    · exact proj_mk hxd
    · exact equations_eq_zero v hxd
    · refine (hx v.1 v.2.1 v.2.2.1).trans ?_
      rw [frameMatrix, Over.index_mk, Over.coord_mk hxd]
      rfl

/-- **The components of sections and self-dual two-forms** in the charts of a bifold. -/
theorem isReadAt_toValue {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    (quaternionBundle g ho hA hB).values.IsReadAt (fun v : SelfDualPair g P => toValue g hA v.1)
      (fun x => (A.chart i x : Bifold A)) (fun v x => (v.1.1 i x, v.1.2 i x)) z := by
  obtain ⟨U, ψ, hψ, hzU, hψz, -⟩ := exists_toChosen hz
  obtain ⟨w, hw⟩ := exists_isFrameChange P hψ
  have h1 := isReadAt_toValue_lift g ho hA hB (y := chosen i z)
    (congrArg lift (proj_lift (X := Bifold A) (A.chart i z)))
  rw [← hψz] at h1
  refine h1.comp (M := fun x => turnValues (jacobian ψ x) (w x))
    (isLocalDiffeomorphAt_of_isLift hψ hzU) ?_ (isInvertible_turnValues
      (ho _ _ _ _ hψ z hzU).ne'.isUnit (hw.isRotation hzU)) ?_
  · have h2 (α μ : Fin 4) : ContDiffOn ℝ ∞ (fun x => jacobian ψ x α μ) U := fun x hx =>
      (contDiffAt_jacobian (hw.contDiffAt hx) α μ).contDiffWithinAt
    have h3 := BifoldConnection.contDiff_star.comp_contDiffOn hw.contDiffOn
    exact (contDiffOn_clm_apply.2 fun v => ((h3.clm_comp contDiffOn_const).clm_comp
      hw.contDiffOn).prodMk (contDiffOn_pi.2 fun μ => contDiffOn_pi.2 fun ν => (h3.clm_comp
        (ContDiffOn.sum fun α _ => ContDiffOn.sum fun γ _ => ((h2 α μ).mul (h2 γ ν)).smul
          contDiffOn_const)).clm_comp hw.contDiffOn)).contDiffAt (hψ.1.mem_nhds hzU)
  · filter_upwards [hψ.1.mem_nhds hzU] with x hx
    refine ⟨hψ.2.2.2.2 x hx, fun v => Prod.ext ?_ (funext₂ fun μ ν => ?_)⟩
    · refine Eq.trans ?_ (mul_assoc (star (w x)) _ (w x)).symm
      rw [hw.mul_zeroForm v.2.1 hx, ← mul_assoc, (hw.isRotation hx).1, one_mul]
    · refine Eq.trans ?_ (mul_assoc (star (w x)) _ (w x)).symm
      refine Eq.trans ?_ (congrArg (star (w x) * ·) (hw.mul_twoForm v.2.2.1 hx μ ν)).symm
      rw [← mul_assoc, (hw.isRotation hx).1, one_mul]

variable {κ : Type*} {g} {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ}
  {ho} {hA} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  (m : D.Model ho hA S δ)

/-- **The components of sections and self-dual two-forms** in the charts of a bifold with ends. -/
theorem BifoldEnds.Model.isReadAt_readValue {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
    m.bundle.values.IsReadAt (fun v : SelfDualPair g P => m.readValue v)
      (fun z => (A.chart i z : Bifold A)) (fun v z => (v.1.1 i z, v.1.2 i z)) z := by
  let n (v : SelfDualPair g P) : SelfDualPair g P := ⟨(-v.1.1, v.1.2), isZeroForm_neg v.2.1, v.2.2⟩
  have h1 : (quaternionBundle g ho hA m.isConnection).values.IsReadAt
      (fun v : SelfDualPair g P => toValue g hA (n v).1) (fun z => (A.chart i z : Bifold A))
        (fun v z => (v.1.1 i z, v.1.2 i z)) z := by
    obtain ⟨φ, L, L', h1, h2, h3, h4, h5⟩ := isReadAt_toValue g ho hA m.isConnection (P := P) hz
    let M := (-(ContinuousLinearMap.id ℝ End3)).prodMap (.id ℝ (Fin 4 → Fin 4 → End3))
    refine ⟨φ, fun x => M ∘L L x, fun x => L' x ∘L M, h1, h2, contDiffAt_const.clm_comp h3,
      h4.clm_comp contDiffAt_const, h5.mono fun x hx => ⟨hx.1, fun v => ⟨?_, ?_⟩⟩⟩
    · refine Eq.trans ?_ (congrArg M (hx.2 (n v)).1)
      exact Prod.ext (neg_neg (v.1.1 i x)).symm rfl
    · exact (hx.2 (n v)).2
  refine h1.map (fun v => isSmooth_toValue g ho hA m.isConnection (n v).2.1 (n v).2.2.1)
    (m.isBundleMap.isFibreMap_values fun x _ => m.matrix_mem x) (isInvertible_formMap ?_ _)
  exact Matrix.isUnit_det_of_right_inverse (valueTurn_mul_valueTurn_inv (m.matrix_mem _))

end FurtherProofs.Orbifold.Official
