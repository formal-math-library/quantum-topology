/-
The hemisphere disk of the unknot of the 3-sphere, whose link with an arc is the Hopf link of two
great circles with a quarter circle between them.
-/
import Canon.InstantonFloer.Meridian
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.InstantonFloer.HopfFn
import Canon.Lemmas.InstantonFloer.HopfModel.Exists
import Canon.Lemmas.Knot.SphereRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A meridian disk of the unknot of the 3-sphere

The unknot of the 3-sphere is the great circle `(cos t, sin t, 0, 0)`.  At its point
`(1, 0, 0, 0)` the map `w ↦ ((1 - |w|²) / (1 + |w|²), 0, 2 w / (1 + |w|²))` is a meridian disk:
it parametrizes a hemisphere of the great 2-sphere `x₁ = 0`, its boundary is the great circle
`(0, 0, cos θ, sin θ)` and its radius along the real axis runs over the quarter circle of
`SingularInstanton.greatHopf`.

## Main results

* `SingularInstanton.greatDisk`: the disk.
* `SingularInstanton.greatDisk_singularSet`: its link with an arc has the singular set of
  `greatHopf`.
* `SingularInstanton.isSingularModel_greatDisk_iff`,
  `SingularInstanton.isDefiningFunction_greatDisk`: it has the model connections and the defining
  function of `greatHopf`.
-/

open scoped Manifold ContDiff Quaternion
open Metric

noncomputable section

namespace SingularInstanton

/-- The linear map `w ↦ (Re w, Im w, 0)` of the plane into `ℝ³`. -/
def diskPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[w.re, w.im, 0]
      map_add' := fun w w' => by ext k; fin_cases k <;> simp
      map_smul' := fun c w => by ext k; fin_cases k <;> simp }

/-- The plane map in coordinates. -/
theorem diskPlane_apply (w : ℂ) : diskPlane w = !₂[w.re, w.im, 0] := rfl

/-- The plane map is injective. -/
theorem diskPlane_injective : Function.Injective diskPlane := fun _ _ h =>
  Complex.ext (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
    (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h)

/-- The isometry `(y₀, y₁, y₂, y₃) ↦ (-y₃, y₂, y₀, y₁)` of `ℝ⁴`. -/
def diskTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun y := !₂[-y 3, y 2, y 0, y 1]
  map_add' y z := by ext k; fin_cases k <;> simp [add_comm]
  map_smul' c y := by ext k; fin_cases k <;> simp
  invFun y := !₂[y 2, y 3, y 1, -y 0]
  left_inv y := by ext k; fin_cases k <;> simp
  right_inv y := by ext k; fin_cases k <;> simp
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Knot.norm_sq_eq_sum_four,
      Knot.norm_sq_eq_sum_four]
    simp
    ring

/-- The isometry in coordinates. -/
theorem diskTurn_apply (y : EuclideanSpace ℝ (Fin 4)) :
    diskTurn y = !₂[-y 3, y 2, y 0, y 1] := rfl

/-- The map of the hemisphere: the stereographic image of the plane, turned. -/
def greatDiskMap (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv diskTurn (Knot.stereoInv (diskPlane w))

/-- The points of the hemisphere. -/
theorem coe_greatDiskMap (w : ℂ) :
    (greatDiskMap w : EuclideanSpace ℝ (Fin 4)) =
      !₂[(1 - ‖w‖ ^ 2) / (‖w‖ ^ 2 + 1), 0, 2 * w.re / (‖w‖ ^ 2 + 1),
        2 * w.im / (‖w‖ ^ 2 + 1)] := by
  have hn : ‖diskPlane w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three, Complex.sq_norm, Complex.normSq_apply, diskPlane_apply]
    simp
    ring
  show diskTurn (Knot.stereoInv (diskPlane w) : EuclideanSpace ℝ (Fin 4)) = _
  rw [diskTurn_apply, Knot.stereoInv_apply, hn, diskPlane_apply]
  ext k
  fin_cases k <;> simp [neg_div', neg_sub]

/-- The hemisphere map is smooth. -/
theorem contMDiff_greatDiskMap : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ greatDiskMap := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ((Manifold.contMDiff_sphereEquiv diskTurn).of_le le_top).comp
    (Knot.contMDiff_stereoInv.comp diskPlane.contDiff.contMDiff)

/-- The hemisphere map is injective. -/
theorem greatDiskMap_injective : Function.Injective greatDiskMap := by
  intro w w' h
  have h1 := Knot.stereoInv_injective ((Manifold.sphereEquiv diskTurn).injective h)
  exact diskPlane_injective h1

/-- The hemisphere map is an immersion. -/
theorem mfderiv_greatDiskMap_injective (w : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) greatDiskMap w) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv diskTurn) :=
    (Manifold.contMDiff_sphereEquiv diskTurn).of_le le_top
  have hp : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun w => Knot.stereoInv (diskPlane w)) w :=
    ((Knot.contMDiff_stereoInv.comp diskPlane.contDiff.contMDiff).mdifferentiable (by simp)) w
  have e1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) greatDiskMap w =
      (mfderiv (𝓡 3) (𝓡 3) (Manifold.sphereEquiv diskTurn) (Knot.stereoInv (diskPlane w))).comp
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => Knot.stereoInv (diskPlane w)) w) :=
    mfderiv_comp w ((hf.mdifferentiable (by simp)) _) hp
  have e2 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => Knot.stereoInv (diskPlane w)) w =
      (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (diskPlane w)).comp
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) diskPlane w) :=
    mfderiv_comp w ((Knot.contMDiff_stereoInv.mdifferentiable (by simp)) _)
      diskPlane.differentiableAt.mdifferentiableAt
  rw [e1, e2]
  refine (Knot.Link.injective_mfderiv_sphereEquiv diskTurn _).comp
    ((Knot.mfderiv_stereoInv_injective _).comp ?_)
  intro a b h
  rw [mfderiv_eq_fderiv, diskPlane.fderiv] at h
  exact diskPlane_injective h

/-- The unknot of the 3-sphere is the first great circle. -/
theorem coe_unknot_toSphere (j : Fin 1) (t : ℝ) :
    (Knot.unknot.toSphere j t : EuclideanSpace ℝ (Fin 4)) = greatCircle 0 t := by
  fin_cases j
  have hn : ‖Knot.unknotCurve t‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_three]
    simp [Knot.unknotCurve]
  show (Knot.stereoInv (Knot.unknotCurve t) : EuclideanSpace ℝ (Fin 4)) = _
  rw [Knot.stereoInv_of_norm_eq_one hn, greatCircle_zero]
  simp [Knot.unknotCurve]

/-- The hemisphere meets the unknot only at its centre. -/
theorem eq_zero_of_greatDiskMap_eq {w : ℂ} (_hw : ‖w‖ ≤ 1) {j : Fin 1} {s : ℝ}
    (h : greatDiskMap w = Knot.unknot.toSphere j s) : w = 0 := by
  have e := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (p : EuclideanSpace ℝ (Fin 4))) h
  simp only [coe_greatDiskMap, coe_unknot_toSphere, greatCircle_zero] at e
  have hp : (0 : ℝ) < ‖w‖ ^ 2 + 1 := by positivity
  have h2 : 2 * w.re / (‖w‖ ^ 2 + 1) = 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) e
  have h3 : 2 * w.im / (‖w‖ ^ 2 + 1) = 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 3) e
  simp only [div_eq_zero_iff, hp.ne', or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2 h3
  exact Complex.ext h2 h3

/-- The velocity of the hemisphere map along a line through the origin, in `ℝ⁴`: it has no
component along `(0, 1, 0, 0)`. -/
theorem deriv_greatDiskMap_line (w : ℂ) :
    (deriv (fun s : ℝ => (greatDiskMap (s • w) : EuclideanSpace ℝ (Fin 4))) 0) 1 = 0 := by
  have hd : DifferentiableAt ℝ (fun s : ℝ => (greatDiskMap (s • w) : EuclideanSpace ℝ (Fin 4))) 0 := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
        (fun s : ℝ => (greatDiskMap (s • w) : EuclideanSpace ℝ (Fin 4))) :=
      contMDiff_coe_sphere.comp (contMDiff_greatDiskMap.comp
        (contDiff_id.smul contDiff_const).contMDiff)
    exact (contMDiff_iff_contDiff.1 h1).differentiable (by simp) 0
  have h2 := ((Knot.hasDerivAt_euclidean_iff).1 hd.hasDerivAt) 1
  have h3 : (fun s : ℝ => (greatDiskMap (s • w) : EuclideanSpace ℝ (Fin 4)) 1) = fun _ => 0 :=
    funext fun s => by rw [coe_greatDiskMap]; rfl
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const _ _)

/-- The normal vector of the hemisphere at `(1, 0, 0, 0)`. -/
def greatDiskNormal : TangentSpace (𝓡 3) (Knot.unknot.toSphere 0 0) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 3) greatDiskMap 0 (1 : ℂ)

/-- The hemisphere as a meridian disk of the unknot of the 3-sphere. -/
def greatDisk : MeridianDisk Knot.unknot.toSphere 0 0 greatDiskNormal where
  toFun := greatDiskMap
  contMDiff' := contMDiff_greatDiskMap
  mfderiv_injective' w _ := mfderiv_greatDiskMap_injective w
  injOn' := greatDiskMap_injective.injOn
  apply_zero' := by
    refine Subtype.ext ?_
    rw [coe_greatDiskMap, coe_unknot_toSphere, greatCircle_zero]
    simp
  eq_zero_of_apply_eq' _ hw _ _ h := eq_zero_of_greatDiskMap_eq hw h
  mfderiv_ne' w h := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hc : HasDerivAt (fun s : ℝ => s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => greatDiskMap (s • w) :=
      contMDiff_greatDiskMap.comp (contDiff_id.smul contDiff_const).contMDiff
    have h0 : greatDiskMap ((0 : ℝ) • w) = Knot.unknot.toSphere 0 0 := by
      refine Subtype.ext ?_
      rw [coe_greatDiskMap, coe_unknot_toSphere, greatCircle_zero]
      simp
    have hm : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) greatDiskMap ((0 : ℝ) • w) :=
      (contMDiff_greatDiskMap.mdifferentiable (by simp)) _
    have h1 := Knot.Link.mfderiv_comp_curve_apply_one (c := fun s : ℝ => s • w) hm hc
    have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => greatDiskMap (s • w)) 0 :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
        (1 : ℝ) • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.unknot.toSphere 0) 0 :
          ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
      refine (h1.trans ?_).trans (one_smul ℝ _).symm
      show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) greatDiskMap ((0 : ℝ) • w) w = _
      rw [zero_smul]
      exact h
    have h3 := ArcLink.deriv_coe_eq_smul_of_mfderiv_eq_smul hg
      (Knot.unknot.toSphere.contMDiff 0) h0 h2
    have h4 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h3
    simp only [deriv_greatDiskMap_line, one_smul] at h4
    rw [show (fun u => (Knot.unknot.toSphere 0 u : EuclideanSpace ℝ (Fin 4))) = greatCircle 0 from
      funext fun u => coe_unknot_toSphere 0 u, (hasDerivAt_greatCircle_zero 0).deriv] at h4
    simp at h4
  mfderiv_one' := rfl

/-- The points of the meridian disk. -/
theorem greatDisk_apply (w : ℂ) : greatDisk w = greatDiskMap w := rfl

/-- The link of the hemisphere is the Hopf link of the two great circles. -/
theorem greatDisk_arcLink_link : greatDisk.arcLink.link = greatHopf.link := by
  refine Knot.Link.ext fun j θ => Subtype.ext ?_
  rw [greatHopf_link_apply]
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [MeridianDisk.arcLink_link_last, MeridianDisk.circle_apply, greatDisk_apply,
      coe_greatDiskMap, show (Fin.last 1 : Fin 2) = 1 from rfl, greatCircle_one,
      Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num
  · rw [MeridianDisk.arcLink_link_castSucc, coe_unknot_toSphere]
    fin_cases j'
    rfl

/-- The change of parameter between the radius of the hemisphere and the quarter circle. -/
def radiusParam (s : ℝ) : ℝ := 4 / Real.pi * Real.arctan s

/-- The derivative of the change of parameter. -/
theorem hasDerivAt_radiusParam (s : ℝ) :
    HasDerivAt radiusParam (4 / Real.pi * (1 / (1 + s ^ 2))) s :=
  (Real.hasDerivAt_arctan s).const_mul _

/-- The radius of the hemisphere runs over the quarter circle. -/
theorem greatDisk_arcCoe (s : ℝ) :
    greatDisk.arcLink.arcCoe s = greatHopf.arcCoe (radiusParam s) := by
  show (greatDiskMap (s : ℂ) : EuclideanSpace ℝ (Fin 4)) = _
  rw [coe_greatDiskMap, greatHopf_arcCoe, greatArc, radiusParam,
    show Real.pi / 2 * (4 / Real.pi * Real.arctan s) = 2 * Real.arctan s by field_simp; ring,
    Real.cos_two_mul, Real.sin_two_mul, Real.cos_sq_arctan, Real.sin_arctan, Real.cos_arctan,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re, Complex.ofReal_im]
  have h : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hq : Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) = 1 + s ^ 2 := Real.mul_self_sqrt h.le
  ext k
  fin_cases k <;> simp
  · field_simp
    ring
  · rw [show (2 : ℝ) * (s / √(1 + s ^ 2)) * (√(1 + s ^ 2))⁻¹ =
      2 * s / (√(1 + s ^ 2) * √(1 + s ^ 2)) by field_simp, hq, add_comm]

/-- The change of parameter maps `[0, 1]` onto itself and `(0, 1)` into itself. -/
theorem radiusParam_image :
    radiusParam '' Set.Icc 0 1 = Set.Icc 0 1 ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, radiusParam s ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpi := Real.pi_pos
  have h0 : radiusParam 0 = 0 := by simp [radiusParam]
  have h1 : radiusParam 1 = 1 := by rw [radiusParam, Real.arctan_one]; field_simp
  have hm : StrictMono radiusParam := fun a b hab =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono hab) (by positivity)
  refine ⟨Set.Subset.antisymm ?_ ?_, fun s hs => ⟨h0 ▸ hm hs.1, h1 ▸ hm hs.2⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨h0 ▸ hm.monotone hs.1, h1 ▸ hm.monotone hs.2⟩
  · have hc : Continuous radiusParam := continuous_const.mul Real.continuous_arctan
    simpa [h0, h1] using intermediate_value_Icc zero_le_one hc.continuousOn

/-- The hemisphere's link with an arc has the singular set of the Hopf link with its arc. -/
theorem greatDisk_singularSet : greatDisk.arcLink.singularSet = greatHopf.singularSet := by
  ext q
  simp only [ArcLink.singularSet, Set.mem_ofPred_eq, greatDisk_arcLink_link, greatDisk_arcCoe]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨radiusParam s, radiusParam_image.1 ▸ ⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    rw [← radiusParam_image.1] at hs
    obtain ⟨u, hu, rfl⟩ := hs
    exact ⟨u, hu, rfl⟩

/-- The complements agree. -/
theorem greatDisk_complement : greatDisk.arcLink.complement = greatHopf.complement := by
  simp only [ArcLink.complement, greatDisk_singularSet]

/-- The velocity of the radius is a positive multiple of that of the quarter circle. -/
theorem deriv_greatDisk_arcCoe (s : ℝ) :
    deriv greatDisk.arcLink.arcCoe s =
      (4 / Real.pi * (1 / (1 + s ^ 2))) • deriv greatHopf.arcCoe (radiusParam s) := by
  rw [show greatDisk.arcLink.arcCoe = greatHopf.arcCoe ∘ radiusParam from funext greatDisk_arcCoe]
  exact deriv.scomp s (greatHopf.contDiff_arcCoe.differentiable (by simp) _)
    (hasDerivAt_radiusParam s).differentiableAt |>.trans
      (by rw [(hasDerivAt_radiusParam s).deriv])

/-- The function `z₁ z₂` is a defining function of the link of the hemisphere. -/
theorem isDefiningFunction_greatDisk : IsDefiningFunction greatDisk.arcLink hopfFn := by
  have h := isDefiningFunction_hopfFn
  rw [IsDefiningFunction] at h ⊢
  rwa [greatDisk_arcLink_link]

/-- A quaternion valued linear independence is kept when the last vector is multiplied by a
non-zero number. -/
theorem linearIndependent_smul_last {u v w : ℍ[ℝ]} {c : ℝ} (hc : c ≠ 0)
    (h : LinearIndependent ℝ ![u, v, w]) : LinearIndependent ℝ ![u, v, c • w] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  have h5 := h ![g 0, g 1, g 2 * c] (by
    refine Eq.trans ?_ hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_smul])
  intro k
  fin_cases k
  · exact h5 0
  · exact h5 1
  · exact (mul_eq_zero.1 (h5 2)).resolve_right hc

/-- The link with an arc of the hemisphere, which is `K♮` of the unknot, has the same model
singular connections as the Hopf link of two great circles with its quarter circle. -/
theorem isSingularModel_greatDisk_iff {A : Form} :
    IsSingularModel greatDisk.arcLink A ↔ IsSingularModel greatHopf A := by
  have hsm : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)),
      toQuaternion (c • v) = c • toQuaternion v := fun c v => by
    ext
    · rw [Quaternion.re_smul]; rfl
    · rw [Quaternion.imI_smul]; rfl
    · rw [Quaternion.imJ_smul]; rfl
    · rw [Quaternion.imK_smul]; rfl
  have hc : ∀ s : ℝ, 4 / Real.pi * (1 / (1 + s ^ 2)) ≠ 0 := fun s => by positivity
  constructor <;> rintro ⟨h1, h2, ε, hε, h3, h4⟩
  · rw [greatDisk_complement, greatDisk_singularSet] at *
    rw [greatDisk_arcLink_link] at h4
    refine ⟨h1, h2, ε, hε, h3, fun δ hδ hb => ⟨(h4 δ hδ hb).1, fun u hu h0 hind => ?_⟩⟩
    obtain ⟨s, hs, rfl⟩ := radiusParam_image.1.symm ▸ Set.Ioo_subset_Icc_self hu
    have hne : ∀ r, radiusParam s ≠ radiusParam r → s ≠ r := fun r hr e => hr (e ▸ rfl)
    have hs0 : s ≠ 0 := hne 0 (by simpa [radiusParam] using hu.1.ne')
    have hs1 : s ≠ 1 := hne 1 (by
      rw [show radiusParam 1 = 1 by rw [radiusParam, Real.arctan_one]; field_simp]
      exact hu.2.ne)
    refine (h4 δ hδ hb).2 s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
      (by rw [h0, greatDisk_arcCoe]) ?_
    rw [deriv_greatDisk_arcCoe, hsm]
    exact linearIndependent_smul_last (hc s) hind
  · rw [IsSingularModel, greatDisk_complement, greatDisk_singularSet, greatDisk_arcLink_link]
    refine ⟨h1, h2, ε, hε, h3, fun δ hδ hb => ⟨(h4 δ hδ hb).1, fun s hs h0 hind => ?_⟩⟩
    refine (h4 δ hδ hb).2 (radiusParam s) (radiusParam_image.2 s hs)
      (by rw [h0, greatDisk_arcCoe]) ?_
    rw [deriv_greatDisk_arcCoe, hsm] at hind
    have h5 := linearIndependent_smul_last (inv_ne_zero (hc s)) hind
    rwa [smul_smul, inv_mul_cancel₀ (hc s), one_smul] at h5

end SingularInstanton
