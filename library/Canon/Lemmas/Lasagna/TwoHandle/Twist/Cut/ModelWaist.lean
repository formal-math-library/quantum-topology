/-
The waist of the tube of the model is the model surface of a fold, scaled.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.ModelTube

/-!
# The waist of the model

In the ball of radius `1/4` the cap function of the model is linear, so the tube is there the
surface of revolution of the model of a fold scaled by `1/4`, with the same positive bases.

## Main results

* `Lasagna.TwistModel.modelSheet_inter_waistBall`: the points.
* `Lasagna.TwistModel.modelFrames_inter_waistBall`: the positive bases.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet FoldProfile

/-- The point of the slice under the scaled image of a point of the model of a fold. -/
def waistSlice (x : FoldModel.Space) : Slice := ((⟨x 1 / 4, x 2 / 4⟩ : ℂ), x 0 / 4)

theorem modelCoord_waistSlice {x : FoldModel.Space} (h : x 3 = 0) :
    modelCoord (lift (waistSlice x)) = (1 / 4 : ℝ) • x := by
  ext i
  fin_cases i <;> simp [modelCoord, waistSlice, lift_apply, h] <;> ring

theorem sq_norm_modelCoord_lift (q : Slice) :
    ‖modelCoord (lift q)‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
  rw [norm_sq_modelCoord, lift_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Near the origin the cap is linear. -/
theorem modelFn_tube_of_le {q : Slice} (h : ‖q.1‖ ^ 2 ≤ 1 / 10) :
    modelFn tubeProfile 1 q = 4 * ‖q.1‖ ^ 2 - radius (4 * q.2) ^ 2 / 4 := by
  rw [modelFn, capFun, rise_eq_one (by norm_num) (by linarith), tubeProfile]
  ring

/-- On the scaled surface in the ball of radius `1/4` the height is at most `1/5`. -/
theorem abs_height_le {q : Slice} (h : ‖modelCoord (lift q)‖ ≤ 1 / 4)
    (hm : (4 : ℝ) • modelCoord (lift q) ∈ FoldModel.surface) : |4 * q.2| ≤ 4 / 5 := by
  have h1 := (FoldModel.norm_le_one_iff hm).1 (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith)
  rwa [PiLp.smul_apply, (modelCoord_apply _).1, lift_apply, Complex.ofReal_re, smul_eq_mul] at h1

/-- The tube in the ball of radius `1/4` is the scaled model surface. -/
theorem modelFn_eq_zero_iff_mem_surface {q : Slice} (h : ‖modelCoord (lift q)‖ ≤ 1 / 4) :
    modelFn tubeProfile 1 q = 0 ↔ (4 : ℝ) • modelCoord (lift q) ∈ FoldModel.surface := by
  have hs := sq_norm_modelCoord_lift q
  have h2 : ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg (modelCoord (lift q))]
  rw [modelFn_tube_of_le (by nlinarith [sq_nonneg q.2]),
    show (4 : ℝ) • modelCoord (lift q) ∈ FoldModel.surface ↔
        16 * ‖q.1‖ ^ 2 = radiusSq (4 * q.2) by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [FoldModel.surface, modelCoord, lift_apply]
      ring_nf]
  constructor <;> intro e
  · have hX : |4 * q.2| ≤ 43 / 50 := by
      by_contra hc
      push Not at hc
      have hr := radius_straight (x := 4 * q.2) (by linarith)
      have hr2 : (18 / 25 : ℝ) ^ 2 ≤ radius (4 * q.2) ^ 2 := by
        rw [hr]
        gcongr
        linarith
      have hX2 : (43 / 50 : ℝ) ^ 2 ≤ (4 * q.2) ^ 2 := by
        rw [← sq_abs (4 * q.2)]
        gcongr
      linarith
    rw [radiusSq_of_le hX]
    linarith
  · have hX : |4 * q.2| ≤ 43 / 50 := by
      have hm : (4 : ℝ) • modelCoord (lift q) ∈ FoldModel.surface := by
        rw [Complex.sq_norm, Complex.normSq_apply] at e
        simp [FoldModel.surface, modelCoord, lift_apply]
        linear_combination e
      linarith [abs_height_le h hm]
    rw [radiusSq_of_le hX] at e
    linarith

theorem modelSheet_inter_waistBall :
    modelSheet tubeProfile 1 ∩ closedBall 0 (1 / 4) =
      (fun x : FoldModel.Space => (1 / 4 : ℝ) • x) '' {x | x ∈ FoldModel.surface ∧ ‖x‖ ≤ 1} := by
  ext p
  constructor
  · rintro ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hp⟩
    rw [mem_closedBall_zero_iff] at hp
    refine ⟨(4 : ℝ) • modelCoord (lift q),
      ⟨(modelFn_eq_zero_iff_mem_surface hp).1 hq.1, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · simp only [smul_smul]
      norm_num
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    have hp : ‖modelCoord (lift (waistSlice x))‖ ≤ 1 / 4 := by
      rw [modelCoord_waistSlice hx.1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    refine ⟨⟨_, mem_image_of_mem lift ⟨?_, hp.trans (by norm_num)⟩,
      modelCoord_waistSlice hx.1⟩, mem_closedBall_zero_iff.2 ?_⟩
    · refine (modelFn_eq_zero_iff_mem_surface hp).2 ?_
      rw [modelCoord_waistSlice hx.1, smul_smul]
      norm_num
      exact hx
    · show ‖(1 / 4 : ℝ) • x‖ ≤ 1 / 4
      rwa [← modelCoord_waistSlice hx.1]

/-- The differential of the function of the model on the waist. -/
theorem fderiv_modelFn_tube {q : Slice} (hu : ‖q.1‖ ^ 2 < 1 / 10)
    (hX : |4 * q.2| < 43 / 50) (b : Slice) :
    fderiv ℝ (modelFn tubeProfile 1) q b =
      8 * (q.1.re * b.1.re + q.1.im * b.1.im) - deriv radiusSq (4 * q.2) * b.2 := by
  have he : modelFn tubeProfile 1 =ᶠ[𝓝 q]
      fun p : Slice => 4 * ‖p.1‖ ^ 2 - radiusSq (4 * p.2) / 4 := by
    filter_upwards [(continuous_fst.norm.pow 2).continuousAt.preimage_mem_nhds (Iio_mem_nhds hu),
      (continuous_const.mul continuous_snd).abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hX)]
      with p hp hp'
    rw [modelFn_tube_of_le (le_of_lt hp), radiusSq_of_le (x := 4 * p.2) (le_of_lt hp')]
  have hd : HasFDerivAt (fun p : Slice => 4 * ‖p.1‖ ^ 2 - radiusSq (4 * p.2) / 4) _ q :=
    (hasFDerivAt_fst.norm_sq.const_mul 4).sub (((contDiff_radiusSq.differentiable (by simp)
      (4 * q.2)).hasDerivAt.comp_hasFDerivAt q
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul 4)).mul_const (1 / 4)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
            simp [div_eq_mul_inv]))
  rw [he.fderiv_eq, hd.fderiv]
  simp [Complex.inner]
  ring

/-- The differential of the radius of the model in terms of the stretch. -/
theorem deriv_radiusSq (z : ℝ) :
    deriv radiusSq z =
      2 * stretch z * deriv stretch z * ((13 / 5 - z) / 5) - stretch z ^ 2 / 5 := by
  refine (((contDiff_stretch.differentiable (by simp) z).hasDerivAt.pow 2).mul
    (((hasDerivAt_id z).const_sub (13 / 5)).div_const 5)).deriv.trans ?_
  simp
  ring

/-- The differential of the parametrisation of the model surface on a vector of the plane. -/
theorem fderiv_discMap_plane (y a : EuclideanSpace ℝ (Fin 2)) {z D : ℝ}
    (hz : z = 13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2)) (hD : D = -10 * (y 0 * a 0 + y 1 * a 1)) :
    fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane a) =
      !₂[D, deriv stretch z * D * y 0 + stretch z * a 0,
        deriv stretch z * D * y 1 + stretch z * a 1, 0] := by
  have hd : HasFDerivAt FoldModel.discMap (fderiv ℝ FoldModel.discMap (FlatDisc.plane y))
      (FlatDisc.plane y) :=
    ((contMDiff_iff_contDiff.1 FoldModel.discMap.contMDiff).differentiable (by simp) _).hasFDerivAt
  have hl : ∀ j, HasDerivAt (fun t : ℝ => y j + t * a j) (a j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a j)).const_add (y j)
  have h1 : HasDerivAt (fun t : ℝ => FoldModel.discMap (FlatDisc.plane (y + t • a)))
      (fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane a)) 0 := by
    refine hd.comp_hasDerivAt_of_eq (0 : ℝ) (FlatDisc.plane.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (show HasDerivAt (fun t : ℝ => y + t • a) a 0 by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add y)) (by simp)
  have h0 : HasDerivAt
      (fun t : ℝ => 13 / 5 - 5 * ((y 0 + t * a 0) ^ 2 + (y 1 + t * a 1) ^ 2)) D 0 :=
    (((((hl 0).pow 2).add ((hl 1).pow 2)).const_mul 5).const_sub (13 / 5)).congr_deriv (by
      rw [hD]; simp; ring)
  have hσ : HasDerivAt
      (fun t : ℝ => stretch (13 / 5 - 5 * ((y 0 + t * a 0) ^ 2 + (y 1 + t * a 1) ^ 2)))
      (deriv stretch z * D) 0 := by
    have h2 : HasDerivAt stretch (deriv stretch z) z :=
      (contDiff_stretch.differentiable (by simp) z).hasDerivAt
    exact h2.comp_of_eq (0 : ℝ) h0 (by simp [hz])
  have hc : ∀ j, HasDerivAt (fun t : ℝ => FoldModel.discMap (FlatDisc.plane (y + t • a)) j)
      (fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane a) j) 0 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  ext j
  fin_cases j
  · refine (hc 0).unique (h0.congr_of_eventuallyEq (.of_forall fun t => ?_)) |>.trans ?_
    · simp [FoldModel.discMap_plane, -map_add, -map_smul]
    · simp
  · refine (hc 1).unique ((hσ.mul (hl 0)).congr_of_eventuallyEq (.of_forall fun t => ?_))
      |>.trans ?_
    · simp [FoldModel.discMap_plane, -map_add, -map_smul]
    · simp [← hz]
  · refine (hc 2).unique ((hσ.mul (hl 1)).congr_of_eventuallyEq (.of_forall fun t => ?_))
      |>.trans ?_
    · simp [FoldModel.discMap_plane, -map_add, -map_smul]
    · simp [← hz]
  · refine (hc 3).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun t => ?_)) |>.trans ?_
    · simp [FoldModel.discMap_plane, -map_add, -map_smul]
    · simp

/-- A point of the waist in the coordinates of the plane of the disc. -/
theorem waist_coords {q : Slice} (hp : ‖modelCoord (lift q)‖ ≤ 1 / 4)
    (hm : (4 : ℝ) • modelCoord (lift q) ∈ FoldModel.surface) {y : EuclideanSpace ℝ (Fin 2)}
    (e : FoldModel.discMap (FlatDisc.plane y) = (4 : ℝ) • modelCoord (lift q)) :
    4 * q.2 = 13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2) ∧
      4 * q.1.re = stretch (4 * q.2) * y 0 ∧ 4 * q.1.im = stretch (4 * q.2) * y 1 ∧
      0 < y 0 ^ 2 + y 1 ^ 2 ∧
      ∀ b : Slice, fderiv ℝ (modelFn tubeProfile 1) q b =
        2 * stretch (4 * q.2) * (y 0 * b.1.re + y 1 * b.1.im) -
          deriv radiusSq (4 * q.2) * b.2 := by
  rw [FoldModel.discMap_plane] at e
  have e0 := congrArg (fun x : FoldModel.Space => x 0) e
  have e1 := congrArg (fun x : FoldModel.Space => x 1) e
  have e2 := congrArg (fun x : FoldModel.Space => x 2) e
  simp [modelCoord, lift_apply] at e0 e1 e2
  have hz : 4 * q.2 = 13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2) := e0.symm
  rw [← hz] at e1 e2
  have h45 := abs_height_le hp hm
  refine ⟨hz, e1.symm, e2.symm, by linarith [le_abs_self (4 * q.2)], fun b => ?_⟩
  rw [fderiv_modelFn_tube (by
    nlinarith [sq_norm_modelCoord_lift q, sq_nonneg q.2, norm_nonneg (modelCoord (lift q))])
    (by linarith)]
  linear_combination (2 * b.1.re) * e1.symm + (2 * b.1.im) * e2.symm

/-- The image of a vector of the plane, in the coordinates of the slice. -/
theorem fderiv_discMap_plane_eq_iff {q b : Slice} {y a : EuclideanSpace ℝ (Fin 2)}
    (hz : 4 * q.2 = 13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2)) :
    fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane a) =
        (4 : ℝ) • modelCoord (lift b) ↔
      -10 * (y 0 * a 0 + y 1 * a 1) = 4 * b.2 ∧
        deriv stretch (4 * q.2) * (4 * b.2) * y 0 + stretch (4 * q.2) * a 0 = 4 * b.1.re ∧
        deriv stretch (4 * q.2) * (4 * b.2) * y 1 + stretch (4 * q.2) * a 1 = 4 * b.1.im := by
  rw [fderiv_discMap_plane y a hz rfl]
  constructor
  · intro h
    have e0 := congrArg (fun x : FoldModel.Space => x 0) h
    have e1 := congrArg (fun x : FoldModel.Space => x 1) h
    have e2 := congrArg (fun x : FoldModel.Space => x 2) h
    simp [modelCoord, lift_apply] at e0 e1 e2
    have e0' : -10 * (y 0 * a 0 + y 1 * a 1) = 4 * b.2 := by linarith
    refine ⟨e0', ?_, ?_⟩ <;> rw [← e0'] <;> linarith
  · rintro ⟨e0, e1, e2⟩
    rw [e0, e1, e2]
    ext j
    fin_cases j <;> simp [modelCoord, lift_apply]

/-- The images of vectors of the plane span the planes tangent to the tube. -/
theorem exists_vector_plane {q b : Slice} {y : EuclideanSpace ℝ (Fin 2)}
    (hz : 4 * q.2 = 13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2))
    (hb : 2 * stretch (4 * q.2) * (y 0 * b.1.re + y 1 * b.1.im) -
      deriv radiusSq (4 * q.2) * b.2 = 0) :
    ∃ a : EuclideanSpace ℝ (Fin 2), fderiv ℝ FoldModel.discMap (FlatDisc.plane y)
      (FlatDisc.plane a) = (4 : ℝ) • modelCoord (lift b) := by
  set σ := stretch (4 * q.2) with hσ
  have hσ0 : σ ≠ 0 := (stretch_pos _).ne'
  rw [deriv_radiusSq, ← hσ,
    show (13 / 5 - 4 * q.2) / 5 = y 0 ^ 2 + y 1 ^ 2 by rw [hz]; ring] at hb
  have k : 2 * (y 0 * b.1.re + y 1 * b.1.im) -
      (2 * deriv stretch (4 * q.2) * (y 0 ^ 2 + y 1 ^ 2) - σ / 5) * b.2 = 0 :=
    mul_left_cancel₀ hσ0 (by linear_combination hb)
  refine ⟨!₂[(4 * b.1.re - deriv stretch (4 * q.2) * (4 * b.2) * y 0) / σ,
    (4 * b.1.im - deriv stretch (4 * q.2) * (4 * b.2) * y 1) / σ],
    (fderiv_discMap_plane_eq_iff hz).2 ⟨?_, ?_, ?_⟩⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination (-5) * k
  · simp [← hσ, mul_div_cancel₀ _ hσ0]
  · simp [← hσ, mul_div_cancel₀ _ hσ0]

/-- The images of vectors of the plane are tangent to the tube. -/
theorem fderiv_modelFn_vector_plane {q b : Slice} {y a : EuclideanSpace ℝ (Fin 2)}
    (hz : 4 * q.2 = 13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2))
    (h : fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane a) =
      (4 : ℝ) • modelCoord (lift b)) :
    2 * stretch (4 * q.2) * (y 0 * b.1.re + y 1 * b.1.im) -
      deriv radiusSq (4 * q.2) * b.2 = 0 := by
  obtain ⟨e0, e1, e2⟩ := (fderiv_discMap_plane_eq_iff hz).1 h
  rw [deriv_radiusSq, show (13 / 5 - 4 * q.2) / 5 = y 0 ^ 2 + y 1 ^ 2 by rw [hz]; ring]
  linear_combination -(stretch (4 * q.2) / 2 * y 0) * e1 - (stretch (4 * q.2) / 2 * y 1) * e2 -
    stretch (4 * q.2) ^ 2 / 20 * e0

/-- The radius grows the function of the model. -/
theorem waist_normal_pos {q : Slice} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < y 0 ^ 2 + y 1 ^ 2) (h1 : 4 * q.1.re = stretch (4 * q.2) * y 0)
    (h2 : 4 * q.1.im = stretch (4 * q.2) * y 1) :
    0 < 2 * stretch (4 * q.2) * (y 0 * q.1.re + y 1 * q.1.im) := by
  have e : 4 * (y 0 * q.1.re + y 1 * q.1.im) = stretch (4 * q.2) * (y 0 ^ 2 + y 1 ^ 2) := by
    linear_combination y 0 * h1 + y 1 * h2
  exact mul_pos (mul_pos two_pos (stretch_pos _))
    (by linarith [mul_pos (stretch_pos (4 * q.2)) hy])

/-- The map of the plane to the slice is positive. -/
theorem sliceDet_vector_plane {q u v : Slice} {y a c : EuclideanSpace ℝ (Fin 2)}
    (hz : 4 * q.2 = 13 / 5 - 5 * (y 0 ^ 2 + y 1 ^ 2))
    (h1 : 4 * q.1.re = stretch (4 * q.2) * y 0) (h2 : 4 * q.1.im = stretch (4 * q.2) * y 1)
    (hu : fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane a) =
      (4 : ℝ) • modelCoord (lift u))
    (hv : fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane c) =
      (4 : ℝ) • modelCoord (lift v)) :
    64 * sliceDet (q.1, 0) u v =
      10 * stretch (4 * q.2) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) * (a 0 * c 1 - a 1 * c 0) := by
  obtain ⟨a0, a1, a2⟩ := (fderiv_discMap_plane_eq_iff hz).1 hu
  obtain ⟨c0, c1, c2⟩ := (fderiv_discMap_plane_eq_iff hz).1 hv
  rw [sliceDet_apply]
  simp only
  linear_combination 16 * (u.1.im * v.2 - u.2 * v.1.im) * h1 -
    16 * (u.1.re * v.2 - u.2 * v.1.re) * h2 +
    stretch (4 * q.2) * y 0 * (4 * v.2 * a2.symm - 4 * u.2 * c2.symm) -
    stretch (4 * q.2) * y 1 * (4 * v.2 * a1.symm - 4 * u.2 * c1.symm) +
    stretch (4 * q.2) ^ 2 * (y 0 * a 1 - y 1 * a 0) * c0.symm -
    stretch (4 * q.2) ^ 2 * (y 0 * c 1 - y 1 * c 0) * a0.symm

/-- The map of the model surface to the waist, on a vector of the disc. -/
theorem tangentMap_waist (y a : EuclideanSpace ℝ (Fin 2)) :
    tangentMap (𝓡 4) (𝓡 4) (fun x : FoldModel.Space => (1 / 4 : ℝ) • x)
        (tangentMap (𝓡 4) (𝓡 4) FoldModel.discMap ⟨FlatDisc.plane y, FlatDisc.plane a⟩) =
      ⟨(1 / 4 : ℝ) • FoldModel.discMap (FlatDisc.plane y),
        (1 / 4 : ℝ) • fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane a)⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 4) (𝓡 4) (fun x : FoldModel.Space => (1 / 4 : ℝ) • x)
    (FoldModel.discMap (FlatDisc.plane y))
    (mfderiv (𝓡 4) (𝓡 4) FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane a)) = _
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  exact congrFun (congrArg DFunLike.coe
    ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ FoldModel.Space).fderiv) _

/-- The image of a positive basis of the disc is positive on the model surface. -/
theorem mem_orientedFrames_of_plane {y a c : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1)
    (h : 0 < a 0 * c 1 - a 1 * c 0) :
    (tangentMap (𝓡 4) (𝓡 4) FoldModel.discMap ⟨FlatDisc.plane y, FlatDisc.plane a⟩,
      tangentMap (𝓡 4) (𝓡 4) FoldModel.discMap ⟨FlatDisc.plane y, FlatDisc.plane c⟩) ∈
        FoldModel.orientedFrames :=
  ⟨(⟨FlatDisc.plane y, FlatDisc.plane a⟩, ⟨FlatDisc.plane y, FlatDisc.plane c⟩),
    ⟨y, a, c, hy, h, rfl⟩, rfl⟩

theorem modelFrames_inter_waistBall :
    {p | p ∈ modelFrames tubeProfile 1 ∧ p.1.proj ∈ closedBall 0 (1 / 4)} =
      Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : FoldModel.Space => (1 / 4 : ℝ) • x)
        (tangentMap (𝓡 4) (𝓡 4) fun x : FoldModel.Space => (1 / 4 : ℝ) • x) ''
        {q | q ∈ FoldModel.orientedFrames ∧ q.1.proj ∈ closedBall (0 : FoldModel.Space) 1} := by
  have hquarter : ∀ x : FoldModel.Space, (1 / 4 : ℝ) • ((4 : ℝ) • x) = x := fun x => by
    rw [smul_smul]
    norm_num
  ext p
  constructor
  · rintro ⟨⟨_, ⟨q, u, v, -, hq, hu0, hv0, hpos, rfl⟩, rfl⟩, hp⟩
    simp only [Prod.map, liftVec, tangentMap_proj, mem_closedBall_zero_iff] at hp
    have hm := (modelFn_eq_zero_iff_mem_surface hp).1 hq
    have h45 := abs_height_le hp hm
    obtain ⟨_, ⟨y, hy1, rfl⟩, hxy⟩ := FoldModel.discMap_image.superset
      (show (4 : ℝ) • modelCoord (lift q) ∈ {x | x ∈ FoldModel.surface ∧ -12 / 5 ≤ x 0} from
        ⟨hm, by
          rw [PiLp.smul_apply, (modelCoord_apply _).1, lift_apply, Complex.ofReal_re, smul_eq_mul]
          linarith [neg_abs_le (4 * q.2)]⟩)
    obtain ⟨hz, h1, h2, hy0, hb⟩ := waist_coords hp hm hxy
    obtain ⟨a, ha⟩ := exists_vector_plane hz ((hb u).symm.trans hu0)
    obtain ⟨c, hc⟩ := exists_vector_plane hz ((hb v).symm.trans hv0)
    have hdet : 0 < a 0 * c 1 - a 1 * c 0 := by
      have h := hpos (q.1, 0) (by
        simpa [hb] using waist_normal_pos hy0 h1 h2)
      by_contra hc'
      push Not at hc'
      linarith [sliceDet_vector_plane hz h1 h2 ha hc, mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 10 * stretch (4 * q.2) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) by positivity) hc']
    refine ⟨(tangentMap (𝓡 4) (𝓡 4) FoldModel.discMap ⟨FlatDisc.plane y, FlatDisc.plane a⟩,
      tangentMap (𝓡 4) (𝓡 4) FoldModel.discMap ⟨FlatDisc.plane y, FlatDisc.plane c⟩),
      ⟨mem_orientedFrames_of_plane (mem_closedBall_zero_iff.1 hy1) hdet, ?_⟩, ?_⟩
    · simp only [tangentMap_proj, mem_closedBall_zero_iff, hxy]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · simp only [Prod.map, tangentMap_waist, liftVec, tangentMap_modelCoord, ha, hc, hquarter]
      refine Prod.ext ?_ ?_ <;>
        exact Bundle.TotalSpace.ext (by show _ = modelCoord (lift q); rw [hxy, hquarter]) HEq.rfl
  · rintro ⟨_, ⟨⟨_, ⟨y, a, c, hy1, hdet, rfl⟩, rfl⟩, hn1⟩, rfl⟩
    simp only [Prod.map, tangentMap_waist, mem_ofPred_eq, mem_closedBall_zero_iff,
      tangentMap_proj] at hn1 ⊢
    set x := FoldModel.discMap (FlatDisc.plane y) with hx
    have hxs : x ∈ FoldModel.surface :=
      (FoldModel.discMap_image.subset (mem_image_of_mem _ (mem_image_of_mem _
        (mem_closedBall_zero_iff.2 hy1)))).1
    have hq := modelCoord_waistSlice hxs.1
    set q := waistSlice x
    have hp : ‖modelCoord (lift q)‖ ≤ 1 / 4 := by
      rw [hq, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hq4 : (4 : ℝ) • modelCoord (lift q) = x := by
      rw [hq, smul_smul]
      norm_num
    have hG : modelFn tubeProfile 1 q = 0 :=
      (modelFn_eq_zero_iff_mem_surface hp).2 (by rwa [hq4])
    obtain ⟨hz, h1, h2, hy0, hb⟩ := waist_coords hp (by rwa [hq4]) hq4.symm
    have hlift : ∀ d : EuclideanSpace ℝ (Fin 2), ∃ b : Slice,
        fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane d) =
          (4 : ℝ) • modelCoord (lift b) := fun d => by
      refine ⟨waistSlice (fderiv ℝ FoldModel.discMap (FlatDisc.plane y) (FlatDisc.plane d)), ?_⟩
      rw [modelCoord_waistSlice (by rw [fderiv_discMap_plane y d hz rfl]; simp), smul_smul]
      norm_num
    obtain ⟨u, hu⟩ := hlift a
    obtain ⟨v, hv⟩ := hlift c
    have hu0 := (hb u).trans (fderiv_modelFn_vector_plane hz hu)
    have hv0 := (hb v).trans (fderiv_modelFn_vector_plane hz hv)
    have hn : 0 < fderiv ℝ (modelFn tubeProfile 1) q (q.1, 0) := by
      simpa [hb] using waist_normal_pos hy0 h1 h2
    have hpos : 0 < sliceDet (q.1, 0) u v := by
      linarith [sliceDet_vector_plane hz h1 h2 hu hv, mul_pos (mul_pos (mul_pos
        (show (0 : ℝ) < 10 by norm_num) (pow_pos (stretch_pos (4 * q.2)) 2)) hy0) hdet]
    refine ⟨⟨(liftVec q u, liftVec q v), ⟨q, u, v, ⟨hG, hp.trans (by norm_num)⟩, hG, hu0, hv0,
      (sliceDet_pos_iff hn hu0 hv0).2 hpos, rfl⟩, ?_⟩, ?_⟩
    · simp only [Prod.map, liftVec, tangentMap_modelCoord, hu, hv, hquarter]
      exact Prod.ext (Bundle.TotalSpace.ext hq HEq.rfl) (Bundle.TotalSpace.ext hq HEq.rfl)
    · rwa [← hq]

end Lasagna.TwistModel

end
