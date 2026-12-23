/-
Framings of the product of the 2-sphere and the circle which slant along one fibre.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Code
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.Radial
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Framings which slant along one fibre

The radial combing of the product of the 2-sphere and the circle is completed to a frame. Near the
fibre over `(0, -1, 0)` the other two vectors of the frame are moved along the fibre: this is the
change of a frame under a diffeomorphism which moves the points along the fibres, by an amount
which depends on the first coordinate of the sphere.

## Main definitions

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.frameOf X`: the frame with the directions `X` in
  the coordinates of punctured space.
* `FurtherProofs.KuperbergFramed.ProjectiveSpace.direct f`: the directions of the frame which
  slants by the function `f` of the first coordinate.

## Main results

* `isFraming_frameOf`: a continuous family of directions of positive determinant gives a framing.
* `direct_single_zero`, `direct_of_ge`: the first vector, and the frame far from the fibre.
-/

open scoped Manifold ContDiff Topology
open Set Kuperberg Kuperberg.SphereCircle Module

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-! ### Frames from directions -/

/-- The frame of the product of the 2-sphere and the circle whose vectors have, in the coordinates
of punctured space, the directions `X`. -/
def frameOf (X : Space → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (p : Space) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace model p :=
  ((X p).trans (turn p).symm).trans (frame p)

variable {X : Space → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {u : EuclideanSpace ℝ (Fin 3)}

/-- The frame in the coordinates of punctured space. -/
theorem frameOf_proj (hu : u ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    frameOf X (proj u) v =
      (mfderiv (𝓡 3) model proj u (‖u‖ • X (proj u) v) : EuclideanSpace ℝ (Fin 3)) := by
  exact (frame_proj hu _).trans (congrArg
    (fun w : EuclideanSpace ℝ (Fin 3) => mfderiv (𝓡 3) model proj u (‖u‖ • w))
    ((turn (proj u)).apply_symm_apply (X (proj u) v)))

/-- A vector in the frame, in the coordinates of punctured space. -/
theorem frameOf_symm_mfderiv (hu : u ≠ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    (frameOf X (proj u)).symm (mfderiv (𝓡 3) model proj u w) =
      (X (proj u)).symm (‖u‖⁻¹ • w) := by
  rw [LinearEquiv.symm_apply_eq, frameOf_proj hu, LinearEquiv.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]

/-- Where the directions are those of the first framing the frames agree. -/
theorem frameOf_eq {p : Space} (h : X p = turn p) : frameOf X p = frame p := by
  rw [frameOf, h, LinearEquiv.self_trans_symm]
  rfl

/-- A continuous family of directions of positive determinant gives a framing. -/
theorem isFraming_frameOf
    (hX : Continuous fun q : Space × EuclideanSpace ℝ (Fin 3) => X q.1 q.2)
    (hdet : ∀ p,
      0 < LinearMap.det (X p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) :
    Manifold.IsFraming orientation (frameOf X) := by
  refine ⟨isFraming_frame.1.comp (continuous_fst.prodMk
    (continuous_turn_symm.comp (continuous_fst.prodMk hX))), fun p => ?_⟩
  have h1 : 0 < LinearMap.det ((turn p).symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
    have h2 : LinearMap.det ((turn p) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 := by
      change LinearMap.det (turnLin (combing p)) = 1
      rw [turnLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
        det_turnMatrix (norm_combing p) (combing_one_lt p)]
    have h3 := LinearEquiv.det_symm_mul_det (turn p)
    rw [h2, mul_one] at h3
    rw [h3]
    exact one_pos
  have h2 : Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      ((X p).trans (turn p).symm) ((Manifold.Orientation.euclidean 3).toFun 0) =
      (Manifold.Orientation.euclidean 3).toFun 0 := by
    refine (Orientation.map_eq_iff_det_pos _ _ (by simp)).2 ?_
    rw [LinearEquiv.coe_trans, LinearMap.det_comp]
    exact mul_pos h1 (hdet p)
  exact (Manifold.Orientation.map_trans_apply _ (frame p) _).trans
    ((congrArg (Orientation.map _ (frame p)) h2).trans (isFraming_frame.2 p))

/-- The differential of the height at a point of the surface in the frame. -/
theorem frameGradient_frameOf (hu : u ≠ 0) (hz : u 2 = 0) (i : Fin 3) :
    frameGradient (frameOf X) height (proj u) i = X (proj u) (EuclideanSpace.single i 1) 2 := by
  rw [frameGradient, frameOf_proj hu]
  refine (mfderiv_height hu hz _).trans ?_
  rw [PiLp.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu), one_mul]

/-! ### The rotation which starts a frame with a given vector -/

/-- The rotation which takes the first basis vector to the unit vector `n`, other than
`(0, 1, 0)`. -/
def turnTo (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (h1 : n 1 < 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap (turnLin n) (Matrix.toLpLin 2 2 (turnMatrix n).transpose)
    (by
      rw [turnLin, Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul,
        mul_eq_one_comm.1 (turnMatrix_transpose_mul hn h1), Matrix.toLin_one])
    (by
      rw [turnLin, Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, turnMatrix_transpose_mul hn h1,
        Matrix.toLin_one])

variable {n : EuclideanSpace ℝ (Fin 3)} {hn : ‖n‖ = 1} {h1 : n 1 < 1}

theorem turnTo_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    turnTo n hn h1 v i = ∑ k, turnMatrix n i k * v k :=
  turnLin_apply n v i

theorem turnTo_symm_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (turnTo n hn h1).symm v i = ∑ k, turnMatrix n k i * v k := by
  show Matrix.toLpLin 2 2 (turnMatrix n).transpose v i = _
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem turnTo_single_zero : turnTo n hn h1 (EuclideanSpace.single 0 1) = n := by
  ext i
  rw [turnTo_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [turnMatrixOf]

theorem det_turnTo :
    LinearMap.det (turnTo n hn h1 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      1 := by
  change LinearMap.det (turnLin n) = 1
  rw [turnLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, det_turnMatrix hn h1]

/-- The rotation keeps scalar products, read backwards. -/
theorem inner_turnTo_symm (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ ((turnTo n hn h1).symm a) ((turnTo n hn h1).symm b) = inner ℝ a b := by
  have h := mul_eq_one_comm.1 (turnMatrix_transpose_mul hn h1)
  have e : ∀ i j, ∑ k, turnMatrix n i k * turnMatrix n j k =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    rw [← h]
    simp [Matrix.mul_apply]
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e11 := e 1 1
  have e12 := e 1 2
  have e22 := e 2 2
  simp only [Fin.sum_univ_three, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 3) ≠ 1 by decide),
    Matrix.one_apply_ne (show (0 : Fin 3) ≠ 2 by decide),
    Matrix.one_apply_ne (show (1 : Fin 3) ≠ 2 by decide)] at e00 e01 e02 e11 e12 e22
  simp only [PiLp.inner_apply, turnTo_symm_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  linear_combination (a 0 * b 0) * e00 + (a 0 * b 1 + a 1 * b 0) * e01 +
    (a 0 * b 2 + a 2 * b 0) * e02 + (a 1 * b 1) * e11 + (a 1 * b 2 + a 2 * b 1) * e12 +
    (a 2 * b 2) * e22

/-- The entries of the rotation depend continuously on the vector. -/
theorem continuous_turnMatrix {P : Type*} [TopologicalSpace P] {n : P → EuclideanSpace ℝ (Fin 3)}
    (hn : Continuous n) (h1 : ∀ p, n p 1 < 1) (i k : Fin 3) :
    Continuous fun p => turnMatrix (n p) i k := by
  have h : ∀ i, Continuous fun p => n p i := fun i =>
    (EuclideanSpace.proj i).continuous.comp hn
  have hd : ∀ {f : P → ℝ}, Continuous f → Continuous fun p => f p / (1 - n p 1) :=
    fun hf => hf.div (continuous_const.sub (h 1)) fun p => by linarith [h1 p]
  fin_cases i <;> fin_cases k
  exacts [h 0, continuous_const.sub (hd ((h 0).pow 2)), hd ((h 0).mul (h 2)).neg, h 1, h 0, h 2,
    h 2, hd ((h 0).mul (h 2)).neg, continuous_const.sub (hd ((h 2).pow 2))]

/-! ### Slanted directions -/

/-- The differential at the unit vector `s` of the first coordinate of the direction of a vector. -/
def slopeForm (s : EuclideanSpace ℝ (Fin 3)) : Dual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) - s 0 • innerSL ℝ s).toLinearMap

theorem slopeForm_apply (s v : EuclideanSpace ℝ (Fin 3)) :
    slopeForm s v = v 0 - s 0 * inner ℝ s v := rfl

theorem slopeForm_self (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    slopeForm s (s : EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [slopeForm_apply, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 s.2]
  ring

/-- The shear which moves the directions at the point `s` of the sphere along the fibre. -/
def slant (c : ℝ) (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.transvection (f := slopeForm s) (v := c • (s : EuclideanSpace ℝ (Fin 3)))
    (by rw [map_smul, slopeForm_self, smul_zero])

theorem slant_apply (c : ℝ) (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    slant c s v = v + (slopeForm s v * c) • (s : EuclideanSpace ℝ (Fin 3)) := by
  rw [← smul_smul]
  rfl

theorem slant_slant (a b : ℝ) (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) : slant a s (slant b s v) = slant (a + b) s v := by
  rw [slant_apply, slant_apply, slant_apply, map_add, map_smul, slopeForm_self, smul_zero, add_zero,
    add_assoc, ← add_smul]
  congr 2
  ring

theorem slant_symm_apply (c : ℝ) (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) : (slant c s).symm v = slant (-c) s v := by
  rw [LinearEquiv.symm_apply_eq, slant_slant, add_neg_cancel, slant_apply, mul_zero, zero_smul,
    add_zero]

/-- The amount by which the frame slants at a point: it vanishes away from the fibre. -/
def amount (f : ℝ → ℝ) (p : Space) : ℝ :=
  cap (24 / 25) (97 / 100) ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) *
    f ((p.1 : EuclideanSpace ℝ (Fin 3)) 0)

theorem amount_of_ge (f : ℝ → ℝ) {p : Space}
    (hp : -(24 / 25) ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 1) : amount f p = 0 := by
  rw [amount, cap_of_ge (by norm_num) hp, zero_mul]

/-- The directions of the frame which slants by the function `f` of the first coordinate. -/
def direct (f : ℝ → ℝ) (p : Space) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (turnTo (radial p) (norm_radial p) (radial_one_lt p)).trans (slant (amount f p) p.1)

variable {f : ℝ → ℝ} {p : Space}

/-- The first vector of the frame is the radial combing. -/
theorem direct_single_zero : direct f p (EuclideanSpace.single 0 1) = radial p := by
  rw [direct, LinearEquiv.trans_apply, turnTo_single_zero, slant_apply]
  rcases le_total (-(24 / 25)) ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) with h | h
  · rw [amount_of_ge f h, mul_zero, zero_smul, add_zero]
  · rw [radial_of_le h, slopeForm_self, zero_mul, zero_smul, add_zero]

/-- Far from the fibre the directions are those of the first framing. -/
theorem direct_of_ge (hp : -(19 / 20) ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 1) :
    direct f p = turn p := by
  refine LinearEquiv.ext fun v => ?_
  rw [direct, LinearEquiv.trans_apply, slant_apply, amount_of_ge f (by linarith), mul_zero,
    zero_smul, add_zero]
  ext i
  rw [turnTo_apply, radial_of_ge hp]
  exact (turnLin_apply _ _ _).symm

theorem det_direct :
    LinearMap.det (direct f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  have h : LinearMap.det (slant (amount f p) p.1 :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
    rw [slant, LinearEquiv.transvection.coe_toLinearMap, LinearMap.transvection.det, map_smul,
      slopeForm_self, smul_zero, add_zero]
  rw [direct, LinearEquiv.coe_trans, LinearMap.det_comp, det_turnTo, mul_one, h]

theorem continuous_amount (hf : Continuous f) : Continuous (amount f) := by
  have h1 : Continuous fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_cap _ _).comp ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp h1)).mul
    (hf.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp h1))

theorem continuous_slant {P : Type*} [TopologicalSpace P] {c : P → ℝ} {q : P → Space}
    {v : P → EuclideanSpace ℝ (Fin 3)} (hc : Continuous c) (hq : Continuous q) (hv : Continuous v) :
    Continuous fun x => slant (c x) (q x).1 (v x) := by
  have h1 : Continuous fun x => ((q x).1 : EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val.comp (continuous_fst.comp hq)
  have h2 : ∀ {w : P → EuclideanSpace ℝ (Fin 3)}, Continuous w → Continuous fun x => w x 0 :=
    fun hw => (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hw
  simp only [slant_apply, slopeForm_apply]
  exact hv.add ((((h2 hv).sub ((h2 h1).mul (h1.inner hv))).mul hc).smul h1)

/-- The directions depend continuously on the point. -/
theorem continuous_direct (hf : Continuous f) :
    Continuous fun q : Space × EuclideanSpace ℝ (Fin 3) => direct f q.1 q.2 := by
  refine continuous_slant ((continuous_amount hf).comp continuous_fst) continuous_fst ?_
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  refine (continuous_finsetSum Finset.univ fun k _ =>
    ((continuous_turnMatrix continuous_radial radial_one_lt i k).comp continuous_fst).mul
      ((EuclideanSpace.proj k).continuous.comp continuous_snd)).congr fun q => ?_
  exact (turnTo_apply (hn := norm_radial q.1) (h1 := radial_one_lt q.1) q.2 i).symm

/-- The inverse directions depend continuously on the point. -/
theorem continuous_direct_symm (hf : Continuous f) :
    Continuous fun q : Space × EuclideanSpace ℝ (Fin 3) => (direct f q.1).symm q.2 := by
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  have h1 := continuous_slant ((continuous_amount hf).comp continuous_fst).neg continuous_fst
    (continuous_snd (X := Space) (Y := EuclideanSpace ℝ (Fin 3)))
  refine (continuous_finsetSum Finset.univ fun k _ =>
    ((continuous_turnMatrix continuous_radial radial_one_lt k i).comp continuous_fst).mul
      ((EuclideanSpace.proj k).continuous.comp h1)).congr fun q => ?_
  refine Eq.trans ?_ (turnTo_symm_apply (hn := norm_radial q.1) (h1 := radial_one_lt q.1)
    ((slant (amount f q.1) q.1.1).symm q.2) i).symm
  rw [slant_symm_apply]
  rfl

/-- The slanted frame is a framing. -/
theorem isFraming_direct (hf : Continuous f) :
    Manifold.IsFraming orientation (frameOf (direct f)) :=
  isFraming_frameOf (continuous_direct hf) fun p => by rw [det_direct]; exact one_pos

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
