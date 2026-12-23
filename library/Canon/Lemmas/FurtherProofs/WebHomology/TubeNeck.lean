/-
The complement of two circles in the cylinder over the three-sphere is a collar of a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Multiples
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusOrientation
import Canon.Lemmas.FurtherProofs.WebHomology.TubeMap
import Canon.Lemmas.FurtherProofs.WebHomology.TubeSlice

/-!
# The neck at the boundary of a tube

At the time zero there is one of the two circles of the Hopf link in the cylinder over the
three-sphere.  Without this circle and without the lines over the other one, the cylinder is a neck:
the product of an interval and the boundary of a tube about the circle.

In the coordinates of the tube, the points of the neck are positive multiples of the points of a
sphere in the product of the line and the plane.

## Main result

* `FurtherProofs.TightWeb.IsHopfSphere.exists_tubeNeck`: **the neck**.
-/

open scoped Manifold ContDiff Quaternion
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonWeb (ThreeSphere)
open Orbifold TightWeb SkeinTriangle

/-- Vectors in terms of a real and a complex coordinate. -/
private def vectorCoords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun v := (v 0, ⟨v 1, v 2⟩)
      invFun p := !₂[p.1, p.2.re, p.2.im]
      map_add' v w := rfl
      map_smul' r v := by simp [Prod.ext_iff, Complex.ext_iff]
      left_inv v := by ext i; fin_cases i <;> rfl
      right_inv p := rfl }

section Collar

private theorem vectorCoords_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    vectorCoords x ≠ 0 :=
  (map_ne_zero_iff _ vectorCoords.injective).2 (ne_zero_of_mem_unit_sphere x)

private theorem contMDiff_vectorCoords : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ) ∞
    fun p : ℝ × CircleSphere => vectorCoords p.2.2 :=
  vectorCoords.contDiff.contMDiff.comp (contMDiff_coe_snd.comp contMDiff_snd)

/-- The lengths of the vectors of the collar. -/
private def factor (p : ℝ × CircleSphere) : ℝ :=
  √((1 + p.1) / ((1 - p.1) * vectorSize (vectorCoords p.2.2)))

/-- Polar coordinates of the vectors round the circle. -/
private def polarFun (p : ℝ × CircleSphere) : ℝ × Circle × ℂ :=
  ((factor p • vectorCoords p.2.2).1, p.2.1, (factor p • vectorCoords p.2.2).2)

/-- The inverse of the polar coordinates. -/
private def polarInv (q : ℝ × Circle × ℂ) : ℝ × CircleSphere :=
  ((vectorSize (q.1, q.2.2) - 1) / (vectorSize (q.1, q.2.2) + 1), q.2.1,
    direction (vectorCoords.symm (q.1, q.2.2)))

section

variable {p : ℝ × CircleSphere} (hp : p.1 ∈ Ioo (-1 : ℝ) 1)
include hp

private theorem factor_pos : 0 < factor p := by
  have h1 := vectorSize_pos (vectorCoords_ne_zero p.2.2)
  have h2 : 0 < 1 - p.1 := by linarith [hp.2]
  have h3 : 0 < 1 + p.1 := by linarith [hp.1]
  exact Real.sqrt_pos.2 (by positivity)

private theorem vectorSize_factor :
    vectorSize (factor p • vectorCoords p.2.2) = (1 + p.1) / (1 - p.1) := by
  have h1 := vectorSize_pos (vectorCoords_ne_zero p.2.2)
  have h2 : 0 < 1 - p.1 := by linarith [hp.2]
  have h3 : 0 < 1 + p.1 := by linarith [hp.1]
  rw [vectorSize_smul (factor_pos hp).ne', factor, Real.sq_sqrt (by positivity)]
  field_simp

private theorem contMDiffAt_factor : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ factor p := by
  have h1 := vectorSize_pos (vectorCoords_ne_zero p.2.2)
  have h2 : 0 < 1 - p.1 := by linarith [hp.2]
  have h3 : 0 < 1 + p.1 := by linarith [hp.1]
  have h4 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × CircleSphere => vectorSize (vectorCoords p.2.2)) p :=
    (contDiffAt_vectorSize (vectorCoords_ne_zero p.2.2)).comp_contMDiffAt
      (f := fun p : ℝ × CircleSphere => vectorCoords p.2.2) (contMDiff_vectorCoords p)
  have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => √((1 + q.1) / ((1 - q.1) * q.2)))
      (p.1, vectorSize (vectorCoords p.2.2)) :=
    ((contDiffAt_const.add contDiffAt_fst).div ((contDiffAt_const.sub contDiffAt_fst).mul
      contDiffAt_snd) (mul_pos h2 h1).ne').sqrt (div_pos h3 (mul_pos h2 h1)).ne'
  exact ContMDiffAt.comp (g := fun q : ℝ × ℝ => √((1 + q.1) / ((1 - q.1) * q.2))) p h5.contMDiffAt
    (contMDiffAt_fst.prodMk_space h4)

private theorem contMDiffAt_polarFun : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3))
    (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ polarFun p := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun p : ℝ × CircleSphere => factor p • vectorCoords p.2.2) p :=
    (contMDiffAt_factor hp).smul (contMDiff_vectorCoords p)
  exact (contDiff_fst.contMDiff.contMDiffAt.comp p h1).prodMk
    (((contMDiff_fst.comp (Remodel.diffeomorph productChange _).contMDiff).comp contMDiff_snd
      p).prodMk (contDiff_snd.contMDiff.contMDiffAt.comp p h1))

private theorem polarInv_polarFun : polarInv (polarFun p) = p := by
  have h1 : 0 < 1 - p.1 := by linarith [hp.2]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show (vectorSize (factor p • vectorCoords p.2.2) - 1) /
      (vectorSize (factor p • vectorCoords p.2.2) + 1) = _
    rw [vectorSize_factor hp]
    field_simp
    ring
  · show direction (vectorCoords.symm (factor p • vectorCoords p.2.2)) = _
    rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
    exact Manifold.SphereCone.radial_smul _ (factor_pos hp) p.2.2

end

variable {q : ℝ × Circle × ℂ} (hq : (q.1, q.2.2) ≠ 0)
include hq

private theorem polarInv_fst_mem : (polarInv q).1 ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := vectorSize_pos hq
  rw [polarInv, mem_Ioo, lt_div_iff₀ (by linarith), div_lt_one (by linarith)]
  constructor <;> linarith

private theorem contMDiffAt_polarInv : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
    (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ polarInv q := by
  have h0 := vectorSize_pos hq
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × Circle × ℂ => (q.1, q.2.2)) q :=
    contMDiffAt_fst.prodMk_space (contMDiffAt_snd.comp q contMDiffAt_snd)
  have h2 := contDiffAt_vectorSize hq
  have h3 : ContDiffAt ℝ ∞ (fun v => (vectorSize v - 1) / (vectorSize v + 1)) (q.1, q.2.2) :=
    (h2.sub contDiffAt_const).div (h2.add contDiffAt_const) (by positivity)
  have h4 := (contMDiffAt_direction ((map_ne_zero_iff _ vectorCoords.symm.injective).2 hq)).comp q
    (vectorCoords.symm.contDiff.contMDiff.contMDiffAt.comp q h1)
  exact (h3.contMDiffAt.comp q h1).prodMk
    ((Remodel.diffeomorph productChange _).symm.contMDiff.contMDiffAt.comp q
      ((contMDiffAt_fst.comp q contMDiffAt_snd).prodMk h4))

private theorem polarFun_polarInv : polarFun (polarInv q) = q := by
  set v := (q.1, q.2.2)
  have h0 := vectorSize_pos hq
  have h1 := polarInv_fst_mem hq
  have h2 : vectorCoords.symm v ≠ 0 := (map_ne_zero_iff _ vectorCoords.symm.injective).2 hq
  have h3 : factor (polarInv q) • vectorCoords (polarInv q).2.2 =
      (factor (polarInv q) * ‖vectorCoords.symm v‖⁻¹) • v := by
    show _ • vectorCoords (direction (vectorCoords.symm v)) = _
    rw [coe_direction h2, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
  have h4 : 0 < factor (polarInv q) * ‖vectorCoords.symm v‖⁻¹ :=
    mul_pos (factor_pos h1) (inv_pos.2 (norm_pos_iff.2 h2))
  have h5 : vectorSize (factor (polarInv q) • vectorCoords (polarInv q).2.2) = vectorSize v := by
    rw [vectorSize_factor h1]
    show (1 + (vectorSize v - 1) / (vectorSize v + 1)) /
      (1 - (vectorSize v - 1) / (vectorSize v + 1)) = _
    field_simp
    ring
  rw [h3, vectorSize_smul h4.ne', mul_eq_right₀ h0.ne',
    pow_eq_one_iff_of_nonneg h4.le two_ne_zero] at h5
  rw [h5, one_smul] at h3
  exact Prod.ext (congrArg Prod.fst h3 :) (Prod.ext rfl (congrArg Prod.snd h3 :))

end Collar

/-- Polar coordinates of the vectors round the circle. -/
private def polar : OpenPartialHomeomorph (ℝ × CircleSphere) (ℝ × Circle × ℂ) where
  toFun := polarFun
  invFun := polarInv
  source := Ioo (-1) 1 ×ˢ univ
  target := {q | (q.1, q.2.2) ≠ 0}
  map_source' p hp := smul_ne_zero (factor_pos hp.1).ne' (vectorCoords_ne_zero p.2.2)
  map_target' q hq := ⟨polarInv_fst_mem hq, mem_univ _⟩
  left_inv' p hp := polarInv_polarFun hp.1
  right_inv' q hq := polarFun_polarInv hq
  open_source := isOpen_Ioo.prod isOpen_univ
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun p hp := (contMDiffAt_polarFun hp.1).continuousAt.continuousWithinAt
  continuousOn_invFun q hq := (contMDiffAt_polarInv hq).continuousAt.continuousWithinAt

/-- The collar of the boundary of the tube. -/
private def neck (b : Bool) : OpenPartialHomeomorph (ℝ × CircleSphere) (ℝ × ThreeSphere) :=
  polar.trans (tubeMap b)

section Neck

variable (b : Bool)

private theorem neck_source : (neck b).source = Ioo (-1) 1 ×ˢ univ :=
  inter_eq_left.2 fun _ _ => mem_univ _

private theorem neck_target : (neck b).target = {p | |tubeHeight b p| < 1} := by
  ext p
  refine Iff.trans ?_ abs_tubeHeight_lt_one_iff.symm
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(tubeMap b).symm p, h2, (tubeMap b).right_inv h1⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(tubeMap b).map_source (mem_univ q), ?_⟩
    rw [mem_preimage, tubeMap_symm_tubeMap]
    exact hq

private theorem contMDiffOn_neck : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
    (neck b) (neck b).source := fun p hp =>
  (((isLocalDiffeomorph_tubeMap b).contMDiff _).comp p
    (contMDiffAt_polarFun ((neck_source b).le hp).1)).contMDiffWithinAt

private theorem contMDiffOn_neck_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3))
    (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (neck b).symm (neck b).target := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := abs_tubeHeight_lt_one_iff.1 ((neck_target b).le hp)
  exact (contMDiffAt_comp_tubeMap_symm b (contMDiffAt_polarInv hq)).contMDiffWithinAt

private theorem tubeHeight_neck {p : ℝ × CircleSphere} (hp : p.1 ∈ Ioo (-1 : ℝ) 1) :
    tubeHeight b (neck b p) = -p.1 := by
  have h1 : 0 < 1 - p.1 := by linarith [hp.2]
  refine (tubeHeight_tubeMap b (polarFun p)).trans ?_
  show (1 - vectorSize (factor p • vectorCoords p.2.2)) /
    (1 + vectorSize (factor p • vectorCoords p.2.2)) = _
  rw [vectorSize_factor hp]
  field_simp
  ring

/-- The collar is positive for one of the orientations of the slice. -/
private theorem exists_orientation : ∃ o : Manifold.Orientation (𝓡 3) CircleSphere,
    ∀ p ∈ (neck b).source, (Manifold3.realLine.prod o).PreservesAt
      (Manifold3.realLine.prod (Manifold.sphereOrientation 3)) (neck b) p := by
  have h1 (p) (hp : p ∈ (neck b).source) := Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn _
    (contMDiffOn_neck b) (contMDiffOn_neck_symm b) hp
  have h2 : IsPreconnected (neck b).source :=
    neck_source b ▸ isPreconnected_Ioo.prod isPreconnected_univ
  have h3 : ((0, 1, direction 0) : ℝ × CircleSphere) ∈ (neck b).source :=
    (neck_source b).ge ⟨by simp, mem_univ _⟩
  rcases (Manifold3.realLine.prod torusOrientation).preservesAt_or_neg
    (Manifold3.realLine.prod (Manifold.sphereOrientation 3))
    ((h1 _ h3).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨torusOrientation, fun p hp =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) h2 h1 h3 hp⟩
  · refine ⟨-torusOrientation, fun p hp => ?_⟩
    rw [Manifold.Orientation.prod_neg]
    have h4 := h.neg_neg
    rw [Manifold.Orientation.neg_neg] at h4
    exact h4.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) h2 h1 h3 hp

/-- The positive factors of the coordinates of the sphere. -/
private def multiple (v : ℝ × ℂ) : ℝ × ℝ :=
  let k := (√(1 + ‖v.1 • v.2‖ ^ 2))⁻¹
  bif b then (k * v.1, k) else (k, k * v.1)

private theorem multiple_pos {v : ℝ × ℂ} (hv : 0 < v.1) :
    0 < (multiple b v).1 ∧ 0 < (multiple b v).2 := by
  cases b <;> constructor <;> simp only [multiple, cond] <;> positivity

private theorem contDiff_multiple : ContDiff ℝ ∞ (multiple b) := by
  have h1 : ContDiff ℝ ∞ fun v : ℝ × ℂ => (√(1 + ‖v.1 • v.2‖ ^ 2))⁻¹ :=
    ((contDiff_const.add ((contDiff_fst.smul contDiff_snd).norm_sq ℝ)).sqrt
      fun v => by positivity).inv fun v => by positivity
  cases b
  exacts [h1.prodMk (h1.mul contDiff_fst), (h1.mul contDiff_fst).prodMk h1]

private theorem sphereMap_neck (p : ℝ × CircleSphere) : sphereMap (neck b p).2 =
    ((multiple b (factor p, (vectorCoords p.2.2).2)).1 • (tubeFunctions b p.2).1,
      (multiple b (factor p, (vectorCoords p.2.2).2)).2 • (tubeFunctions b p.2).2) := by
  have h1 := orderedMap_hopfTube b (polarFun p).2
  have h2 (k : ℝ) : k • factor p • (vectorCoords p.2.2).2 =
    (k * factor p) • (vectorCoords p.2.2).2 := smul_smul _ _ _
  cases b
  · exact h1.trans (Prod.ext rfl (h2 _))
  · exact Prod.swap_injective (h1.trans (Prod.ext rfl (h2 _)))

end Neck

/-- **The boundary of the tube** about a circle of the Hopf link at the time zero is a slice with
one generator, and the complement of the two circles is a collar of it. -/
theorem _root_.FurtherProofs.TightWeb.IsHopfSphere.exists_tubeNeck
    [OrbifoldSpace (𝓡 3) ThreeSphere] {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
    {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsHopfSphere F₀ U₀)
    (b : Bool) : ∃ (K : ModTwoSlice)
      (w : OpenPartialHomeomorph (ℝ × K.datum.Slice) (ℝ × ThreeSphere))
      (n : K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), Nat.card K.Generator = 1 ∧
      w.source = Ioo (-1) 1 ×ˢ univ ∧ w.target = {p | |tubeHeight b p| < 1} ∧
      (∀ p ∈ w.source, tubeHeight b (w p) = -p.1) ∧ IsMark F₀.cylinder K w fun p => n p.2 := by
  obtain ⟨o, ho⟩ := exists_orientation b
  obtain ⟨_, _, T, F, U, S, h1, h2, hF⟩ := exists_tubeSlice b o
  have h3 : F.cylinder.IsHopfOver (Manifold3.realLine.prod o) (fun p => tubeFunctions b p.2)
      fun p => U p.2 :=
    ⟨hF.toIsHopfBy.cylinder, hF.isHopfMap.cylinder, hF.isHopfSpace.cylinder, hF.isOver.cylinder⟩
  have h4 : F₀.cylinder.IsHopfOver (Manifold3.realLine.prod (Manifold.sphereOrientation 3))
      (fun p => sphereMap p.2) fun p => U₀ p.2 :=
    ⟨h₀.isHopfOver.toIsHopfBy.cylinder, h₀.isHopfOver.isHopfMap.cylinder,
      h₀.isHopfOver.isHopfSpace.cylinder, h₀.isHopfOver.isOver.cylinder⟩
  have h5 (p) (hp : p ∈ (neck b).source) : p.1 ∈ Ioo (-1 : ℝ) 1 := ((neck_source b).le hp).1
  obtain ⟨h6, h7⟩ := h3.isCovered_of_smul h4 (contMDiffOn_neck b) (contMDiffOn_neck_symm b)
    (c := fun p => multiple b (factor p, (vectorCoords p.2.2).2))
    (fun p hp => ((contDiff_multiple b).contMDiff.contMDiffAt.comp p
      ((contMDiffAt_factor (h5 p hp)).prodMk_space (contDiff_snd.contMDiff.contMDiffAt.comp p
        (contMDiff_vectorCoords p)))).contMDiffWithinAt)
    (fun p hp => multiple_pos b (factor_pos (h5 p hp))) (fun p _ => sphereMap_neck b p)
    fun p hp _ _ => ho p hp
  have h8 (z) (u v : ℍ[ℝ]) : (U z).symm (u * v) = (U z).symm u * (U z).symm v :=
    (U z).injective (by simp [hF.map_mul])
  refine ⟨h1.slice, neck b, fun z => (U z).symm.trans (U₀ (hopfTube b (z.1, (vectorCoords z.2).2))),
    h2, neck_source b, neck_target b, fun p hp => tubeHeight_neck b (h5 p hp), h6,
    fun p u v => (congrArg _ (h8 p.2 u v)).trans (h₀.isHopfOver.map_mul _ _ _),
    .of_forall fun p hp => ⟨_, ?_, _, hp, .rfl, h7⟩⟩
  filter_upwards [(neck b).open_source.mem_nhds hp] with p hp
  exact congrArg _ (h₀.apply_hopfTube_smul b _ _ (factor_pos (h5 p hp)))

end FurtherProofs.WebHomology
