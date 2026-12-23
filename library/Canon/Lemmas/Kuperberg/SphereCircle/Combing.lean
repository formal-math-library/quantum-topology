/-
A framing of the product of the 2-sphere and the circle, and the lines of two fans.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.FanAlgebra
import Canon.Lemmas.Kuperberg.SphereCircle.Profile
import Canon.Lemmas.Kuperberg.SphereCircle.Space
import Canon.Manifold.Framing
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# A framing of the product of the 2-sphere and the circle

The combing with the coefficients of `Canon.Lemmas.Kuperberg.SphereCircle.Profile` is a unit
vector field in the coordinates of punctured space. It never points along `(0, 1, 0)`, so the
rotation which takes `(0, -1, 0)` to it the short way completes it to a frame.

## Main results

* `Kuperberg.SphereCircle.combing_proj`: the combing in the coordinates of punctured space.
* `Kuperberg.SphereCircle.isFraming_frame`: the frame is a framing.
* `Kuperberg.SphereCircle.combing_ne_upper`, `combing_ne_lower`: in each closed half shell the
  combing does not point back along the lines of the fan, away from the centre of the fan and
  the base points.
* `Kuperberg.SphereCircle.combing_one_lt`: it does not take the value `(0, 1, 0)`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Module

namespace Kuperberg.SphereCircle

/-- The combing before normalisation, at the radius `R` in the direction `s`. -/
noncomputable def combVec (R : ℝ) (s : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[profilePhi R (s 0) (s 1) * s 0 + s 2,
    profilePhi R (s 0) (s 1) * s 1 + profileG R (s 1),
    profilePhi R (s 0) (s 1) * s 2 - s 0]

/-- The squared coordinates of a unit vector add up to one. -/
theorem sum_sq_of_norm {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) :
    s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hs
  simpa only [Real.norm_eq_abs, sq_abs] using hs

/-- The combing does not vanish and is no positive multiple of `(0, 1, 0)`. -/
theorem combVec_south {R : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hR : R ∈ Icc (1 / 8 : ℝ) 8)
    (hs : ‖s‖ = 1) {t : ℝ} (ht : 0 ≤ t) : combVec R s ≠ EuclideanSpace.single 1 t := by
  intro h
  have h0 : profilePhi R (s 0) (s 1) * s 0 + s 2 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa [combVec] using this
  have h1 : profilePhi R (s 0) (s 1) * s 1 + profileG R (s 1) = t := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simpa [combVec] using this
  have h2 : profilePhi R (s 0) (s 1) * s 2 - s 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simpa [combVec] using this
  have h3 : s 2 * (1 + profilePhi R (s 0) (s 1) ^ 2) = 0 := by
    linear_combination h0 + profilePhi R (s 0) (s 1) * h2
  have hz : s 2 = 0 := (mul_eq_zero.1 h3).resolve_right (by positivity)
  have hx : s 0 = 0 := by rw [hz] at h2; linarith
  have hy : s 1 ^ 2 = 1 := by
    have := sum_sq_of_norm hs
    rw [hx, hz] at this
    linarith
  have := profile_south hR.1 hR.2 hy
  rw [hx] at h1
  linarith

/-- The combing does not vanish. -/
theorem combVec_ne_zero {R : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hR : R ∈ Icc (1 / 8 : ℝ) 8)
    (hs : ‖s‖ = 1) : combVec R s ≠ 0 := by
  intro h
  refine combVec_south hR hs le_rfl (h.trans ?_)
  ext i
  simp

/-- The two ends of the range carry the same combing. -/
theorem combVec_eight (s : EuclideanSpace ℝ (Fin 3)) : combVec 8 s = combVec (1 / 8) s := by
  simp only [combVec, profilePhi_eight, profileG_eight]

/-- The combing depends continuously on the radius and the direction. -/
theorem continuous_combVec :
    Continuous fun a : ℝ × EuclideanSpace ℝ (Fin 3) => combVec a.1 a.2 := by
  have hc : ∀ i, Continuous fun a : ℝ × EuclideanSpace ℝ (Fin 3) => a.2 i := fun i => by fun_prop
  have hφ : Continuous fun a : ℝ × EuclideanSpace ℝ (Fin 3) => profilePhi a.1 (a.2 0) (a.2 1) :=
    continuous_profilePhi.comp (continuous_fst.prodMk ((hc 0).prodMk (hc 1)))
  have hG : Continuous fun a : ℝ × EuclideanSpace ℝ (Fin 3) => profileG a.1 (a.2 1) :=
    continuous_profileG.comp (continuous_fst.prodMk (hc 1))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (hφ.mul (hc 0)).add (hc 2)
  · exact (hφ.mul (hc 1)).add hG
  · exact (hφ.mul (hc 2)).sub (hc 0)

/-- The combing as a unit vector, in the coordinates of the section. -/
noncomputable def combing (p : Space) : EuclideanSpace ℝ (Fin 3) :=
  ‖combVec (radius p) (p.1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
    combVec (radius p) (p.1 : EuclideanSpace ℝ (Fin 3))

/-- A point given by its radius in `[1/8, 8]` and its direction. -/
theorem radius_proj {R : ℝ} (hR : R ∈ Icc (1 / 8 : ℝ) 8) {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ‖s‖ = 1) :
    ((proj (R • s)).1 : EuclideanSpace ℝ (Fin 3)) = s ∧
      (radius (proj (R • s)) = R ∨ R = 1 / 8 ∧ radius (proj (R • s)) = 8) := by
  have hR0 : 0 < R := by linarith [hR.1]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hu : R • s ≠ 0 := smul_ne_zero hR0.ne' hs0
  have hn : ‖R • s‖ = R := by rw [norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
  refine ⟨?_, ?_⟩
  · rw [proj, coe_direction hu, hn, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul]
  · have hm := radius_mem (proj (R • s))
    rcases lt_or_eq_of_le (hm.2) with h8 | h8
    · refine Or.inl ?_
      have e := eq_of_proj_eq (lift_ne_zero _) hu (proj_lift (proj (R • s)))
        (by rw [norm_lift, hn]; linarith [hR.2, hm.1])
        (by rw [norm_lift, hn]; linarith [hR.1, hm.2])
      rw [← norm_lift, e, hn]
    · rcases eq_or_lt_of_le hR.1 with h | h
      · exact Or.inr ⟨h.symm, h8⟩
      · refine Or.inl ?_
        have e := eq_of_proj_eq (lift_ne_zero _) hu (proj_lift (proj (R • s)))
          (by rw [norm_lift, hn]; linarith [hR.2])
          (by rw [norm_lift, hn]; linarith)
        rw [← norm_lift, e, hn]

/-- The combing at a point with radius in `[1/8, 8]`. -/
theorem combing_proj {R : ℝ} (hR : R ∈ Icc (1 / 8 : ℝ) 8) {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ‖s‖ = 1) : combing (proj (R • s)) = ‖combVec R s‖⁻¹ • combVec R s := by
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := radius_proj hR hs
  · rw [combing, h1, h2]
  · rw [combing, h1, h3, h2, combVec_eight]

/-- The combing at a point with radius in `[1/512, 1/8]`. -/
theorem combing_proj_inner {R : ℝ} (hR : 64 * R ∈ Icc (1 / 8 : ℝ) 8)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) :
    combing (proj (R • s)) = ‖combVec (64 * R) s‖⁻¹ • combVec (64 * R) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hR0 : 0 < R := by linarith [hR.1]
  rw [← combing_proj hR hs, mul_smul]
  congr 1
  simpa using (proj_zpow_smul (smul_ne_zero hR0.ne' hs0) 1).symm

/-- The combing is a unit vector. -/
theorem norm_combing (p : Space) : ‖combing p‖ = 1 :=
  norm_smul_inv_norm (combVec_ne_zero ⟨(radius_mem p).1.le, (radius_mem p).2⟩
    (mem_sphere_zero_iff_norm.1 p.1.2))

/-- The combing does not take the value `(0, 1, 0)`. -/
theorem combing_one_lt (p : Space) : combing p 1 < 1 := by
  set v := combVec (radius p) (p.1 : EuclideanSpace ℝ (Fin 3)) with hv
  have hR : radius p ∈ Icc (1 / 8 : ℝ) 8 := ⟨(radius_mem p).1.le, (radius_mem p).2⟩
  have hs := mem_sphere_zero_iff_norm.1 p.1.2
  have h := sum_sq_of_norm (norm_combing p)
  rcases lt_or_eq_of_le (show combing p 1 ≤ 1 by nlinarith) with h1 | h1
  · exact h1
  exfalso
  have h0 : combing p 0 = 0 := by nlinarith
  have h2 : combing p 2 = 0 := by nlinarith
  refine combVec_south hR hs (norm_nonneg v) ?_
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (combVec_ne_zero hR hs)
  have e : v = ‖v‖ • combing p := by
    rw [combing, ← hv, smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [← hv]
  ext i
  conv_lhs => rw [e]
  fin_cases i <;> simp [h0, h1, h2]

/-- The combing is continuous. -/
theorem continuous_combing : Continuous combing := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := norm ⁻¹' Icc (1 / 8 : ℝ) 8
  have hne : ∀ u ∈ K, u ≠ 0 := by
    intro u hu h
    rw [h] at hu
    norm_num [K] at hu
  have hcl : IsClosed K := (isClosed_Icc (a := (1 / 8 : ℝ)) (b := 8)).preimage continuous_norm
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 8).of_isClosed_subset hcl fun u hu =>
      mem_closedBall_zero_iff.2 hu.2
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hq : Continuous fun u : K => proj u :=
    continuous_iff_continuousAt.2 fun u =>
      (contMDiffAt_proj (hne _ u.2)).continuousAt.comp continuous_subtype_val.continuousAt
  have hsurj : Function.Surjective fun u : K => proj u := fun p =>
    ⟨⟨lift p, by
      show ‖lift p‖ ∈ Icc (1 / 8 : ℝ) 8
      rw [norm_lift]
      exact ⟨(radius_mem p).1.le, (radius_mem p).2⟩⟩, proj_lift p⟩
  refine (hq.isClosedMap.isQuotientMap hq hsurj).continuous_iff.2 ?_
  have hd : Continuous fun u : K => ‖(u : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
      (u : EuclideanSpace ℝ (Fin 3)) :=
    ((continuous_norm.comp continuous_subtype_val).inv₀ fun u =>
      norm_ne_zero_iff.2 (hne _ u.2)).smul continuous_subtype_val
  have hcv : Continuous fun u : K => combVec ‖(u : EuclideanSpace ℝ (Fin 3))‖
      (‖(u : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (u : EuclideanSpace ℝ (Fin 3))) :=
    continuous_combVec.comp ((continuous_norm.comp continuous_subtype_val).prodMk hd)
  have hs : ∀ u : K, ‖‖(u : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (u : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    fun u => norm_smul_inv_norm (hne _ u.2)
  refine ((hcv.norm.inv₀ fun u => norm_ne_zero_iff.2
    (combVec_ne_zero u.2 (hs u))).smul hcv).congr fun u => ?_
  have hu := smul_inv_smul₀ (norm_ne_zero_iff.2 (hne _ u.2)) (u : EuclideanSpace ℝ (Fin 3))
  have h := combing_proj u.2 (hs u)
  rw [hu] at h
  exact h.symm

/-! ### The frame -/

/-- The matrix of the rotation which takes `(0, -1, 0)` the short way to `(a, b, c)`, after the
rotation which takes the first basis vector to `(0, -1, 0)` and fixes the third. -/
noncomputable def turnMatrixOf (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, 1 - a ^ 2 / (1 - b), -(a * c) / (1 - b);
    b, a, c;
    c, -(a * c) / (1 - b), 1 - c ^ 2 / (1 - b)]

/-- The rotation matrix is orthogonal. -/
theorem turnMatrixOf_transpose_mul {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (h1 : b < 1) :
    (turnMatrixOf a b c).transpose * turnMatrixOf a b c = 1 := by
  have hD : 1 - b ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnMatrixOf, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> grind

/-- The rotation matrix has determinant one. -/
theorem det_turnMatrixOf {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) (h1 : b < 1) :
    (turnMatrixOf a b c).det = 1 := by
  have hD : 1 - b ≠ 0 := by linarith
  simp [turnMatrixOf, Matrix.det_fin_three]
  field_simp
  grind

/-- The rotation matrix of a vector. -/
noncomputable abbrev turnMatrix (n : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  turnMatrixOf (n 0) (n 1) (n 2)

/-- The rotation matrix of a unit vector other than `(0, 1, 0)` is orthogonal. -/
theorem turnMatrix_transpose_mul {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (h1 : n 1 < 1) :
    (turnMatrix n).transpose * turnMatrix n = 1 :=
  turnMatrixOf_transpose_mul (sum_sq_of_norm hn) h1

/-- The rotation matrix of a unit vector other than `(0, 1, 0)` has determinant one. -/
theorem det_turnMatrix {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (h1 : n 1 < 1) :
    (turnMatrix n).det = 1 :=
  det_turnMatrixOf (sum_sq_of_norm hn) h1

/-- The rotation as a linear map. -/
noncomputable def turnLin (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLpLin 2 2 (turnMatrix n)

/-- The coordinates of a rotated vector. -/
theorem turnLin_apply (n a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    turnLin n a i = ∑ k, turnMatrix n i k * a k := by
  simp [turnLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The rotation at a point of the product of the 2-sphere and the circle. -/
noncomputable def turn (p : Space) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap (turnLin (combing p))
    (Matrix.toLpLin 2 2 (turnMatrix (combing p)).transpose)
    (by
      rw [turnLin, Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul,
        mul_eq_one_comm.1 (turnMatrix_transpose_mul (norm_combing p) (combing_one_lt p)),
        Matrix.toLin_one])
    (by
      rw [turnLin, Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul,
        turnMatrix_transpose_mul (norm_combing p) (combing_one_lt p), Matrix.toLin_one])

/-- The first vector of the rotated basis is the combing. -/
theorem turn_single_zero (p : Space) : turn p (EuclideanSpace.single 0 1) = combing p := by
  ext i
  show turnLin (combing p) (EuclideanSpace.single 0 1) i = _
  rw [turnLin_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [turnMatrixOf]

/-- The rotation keeps scalar products. -/
theorem inner_turn (p : Space) (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (turn p a) (turn p b) = inner ℝ a b := by
  have h := turnMatrix_transpose_mul (norm_combing p) (combing_one_lt p)
  show inner ℝ (turnLin (combing p) a) (turnLin (combing p) b) = _
  have e : ∀ i j, ∑ k, turnMatrix (combing p) k i * turnMatrix (combing p) k j =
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
  simp only [PiLp.inner_apply, turnLin_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  linear_combination (a 0 * b 0) * e00 + (a 0 * b 1 + a 1 * b 0) * e01 +
    (a 0 * b 2 + a 2 * b 0) * e02 + (a 1 * b 1) * e11 + (a 1 * b 2 + a 2 * b 1) * e12 +
    (a 2 * b 2) * e22

/-- The rotation keeps lengths, read backwards. -/
theorem norm_turn_symm (p : Space) (a : EuclideanSpace ℝ (Fin 3)) : ‖(turn p).symm a‖ = ‖a‖ := by
  conv_rhs => rw [← (turn p).apply_symm_apply a]
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_turn]

/-- The first coordinate of a vector in the rotated basis is its product with the combing. -/
theorem turn_symm_apply_zero (p : Space) (a : EuclideanSpace ℝ (Fin 3)) :
    (turn p).symm a 0 = inner ℝ (combing p) a := by
  conv_rhs => rw [← turn_single_zero p, ← (turn p).apply_symm_apply a, inner_turn]
  simp [EuclideanSpace.inner_single_left]

/-- The dilation by the radius of a non-zero vector. -/
noncomputable def dilate (u : EuclideanSpace ℝ (Fin 3)) (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.smulOfNeZero ℝ _ ‖u‖ (norm_ne_zero_iff.2 hu)

/-- The frame of the product of the 2-sphere and the circle: its first vector field is the
combing, scaled to the radius. -/
noncomputable def frame (p : Space) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace model p :=
  ((turn p).trans (dilate (lift p) (lift_ne_zero p))).trans (projTangent (lift p) (lift_ne_zero p))

/-- The frame in the coordinates of punctured space. -/
theorem frame_proj {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    frame (proj u) v =
      (mfderiv (𝓡 3) model proj u (‖u‖ • turn (proj u) v) : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨m, hm⟩ := (proj_eq_proj_iff (lift_ne_zero (proj u)) hu).1 (proj_lift (proj u))
  have h := mfderiv_proj_smul (lift_ne_zero (proj u)) m (‖lift (proj u)‖ • turn (proj u) v)
  rw [← hm, smul_smul] at h
  have e : (64 : ℝ) ^ m * ‖lift (proj u)‖ = ‖u‖ := by
    conv_rhs => rw [hm]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) m)]
  rw [e] at h
  exact h.symm

/-- A vector in the frame, in the coordinates of punctured space. -/
theorem frame_symm_mfderiv {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (w : EuclideanSpace ℝ (Fin 3)) :
    (frame (proj u)).symm (mfderiv (𝓡 3) model proj u w) = (turn (proj u)).symm (‖u‖⁻¹ • w) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [frame_proj hu, LinearEquiv.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]

/-- The rotation depends continuously on the point and the vector. -/
theorem continuous_turn :
    Continuous fun a : Space × EuclideanSpace ℝ (Fin 3) => turn a.1 a.2 := by
  have hn : ∀ i, Continuous fun a : Space × EuclideanSpace ℝ (Fin 3) => combing a.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_combing.comp continuous_fst)
  have hv : ∀ i, Continuous fun a : Space × EuclideanSpace ℝ (Fin 3) => a.2 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  have hD : ∀ a : Space × EuclideanSpace ℝ (Fin 3), 1 - combing a.1 1 ≠ 0 := fun a => by
    linarith [combing_one_lt a.1]
  have hd : ∀ {f : Space × EuclideanSpace ℝ (Fin 3) → ℝ}, Continuous f →
      Continuous fun a : Space × EuclideanSpace ℝ (Fin 3) => f a / (1 - combing a.1 1) :=
    fun hf => hf.div (continuous_const.sub (hn 1)) hD
  have hm : ∀ i k, Continuous fun a : Space × EuclideanSpace ℝ (Fin 3) =>
      turnMatrix (combing a.1) i k := by
    intro i k
    fin_cases i <;> fin_cases k
    exacts [hn 0, continuous_const.sub (hd ((hn 0).pow 2)), hd ((hn 0).mul (hn 2)).neg,
      hn 1, hn 0, hn 2, hn 2, hd ((hn 0).mul (hn 2)).neg, continuous_const.sub (hd ((hn 2).pow 2))]
  have e : (fun a : Space × EuclideanSpace ℝ (Fin 3) => turn a.1 a.2) = fun a =>
      WithLp.toLp 2 fun i => ∑ k, turnMatrix (combing a.1) i k * a.2 k := by
    funext a
    ext i
    exact turnLin_apply _ _ i
  rw [e]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_finsetSum _ fun k _ => (hm i k).mul (hv k))

/-- The frame is continuous. -/
theorem continuous_frame : Continuous fun q : Space × EuclideanSpace ℝ (Fin 3) =>
    (⟨q.1, frame q.1 q.2⟩ : TangentBundle model Space) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨u₀, hu₀, he⟩ : ∃ u₀, u₀ ≠ 0 ∧ proj u₀ = q₀.1 :=
    ⟨lift q₀.1, lift_ne_zero _, proj_lift _⟩
  have h0 : branch u₀ q₀.1 = u₀ := by rw [← he]; exact (eventually_branch_proj hu₀).self_of_nhds
  have hb : ContinuousAt (fun q : Space × EuclideanSpace ℝ (Fin 3) => branch u₀ q.1) q₀ :=
    ContinuousAt.comp (g := branch u₀) (by rw [← he]; exact contMDiffAt_branch.continuousAt)
      continuous_fst.continuousAt
  let V : Set (EuclideanSpace ℝ (Fin 3)) := {0}ᶜ
  have hT : ContinuousOn (tangentMapWithin (𝓡 3) model proj V)
      (Bundle.TotalSpace.proj ⁻¹' V) :=
    ContMDiffOn.continuousOn_tangentMapWithin (n := ∞)
      (fun v hv => (contMDiffAt_proj hv).contMDiffWithinAt) (by simp)
      isOpen_compl_singleton.uniqueMDiffOn
  have hw : ContinuousAt (fun q : Space × EuclideanSpace ℝ (Fin 3) =>
      ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm
        (branch u₀ q.1, ‖branch u₀ q.1‖ • turn q.1 q.2) :
          TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) q₀ :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.continuousAt.comp
      (hb.prodMk (hb.norm.smul continuous_turn.continuousAt))
  have hmem : ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm
      (branch u₀ q₀.1, ‖branch u₀ q₀.1‖ • turn q₀.1 q₀.2) :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∈ Bundle.TotalSpace.proj ⁻¹' V := by
    show branch u₀ q₀.1 ∈ V
    rw [h0]
    exact hu₀
  have hTat := hT.continuousAt ((isOpen_compl_singleton.preimage
    (FiberBundle.continuous_proj _ _)).mem_nhds hmem)
  refine (ContinuousAt.comp (g := tangentMapWithin (𝓡 3) model proj V)
    (f := fun q : Space × EuclideanSpace ℝ (Fin 3) => (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm
      (branch u₀ q.1, ‖branch u₀ q.1‖ • turn q.1 q.2)) hTat hw).congr ?_
  filter_upwards [hb.eventually (isOpen_compl_singleton.mem_nhds
    (show branch u₀ q₀.1 ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) by rw [h0]; exact hu₀))]
    with q hq
  have hv := frame_proj (u := branch u₀ q.1) hq q.2
  have hp : proj (branch u₀ q.1) = q.1 := proj_branch hu₀ q.1
  show (⟨proj (branch u₀ q.1), mfderivWithin (𝓡 3) model proj V (branch u₀ q.1)
    (‖branch u₀ q.1‖ • turn q.1 q.2)⟩ : TangentBundle model Space) = ⟨q.1, frame q.1 q.2⟩
  rw [mfderivWithin_of_isOpen isOpen_compl_singleton hq]
  rw [hp] at hv
  refine Bundle.TotalSpace.ext hp ?_
  exact heq_of_eq hv.symm

/-- The frame is a framing for the orientation of the covering map. -/
theorem isFraming_frame : Manifold.IsFraming orientation frame := by
  refine ⟨continuous_frame, fun p => ?_⟩
  have hs : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      ((turn p).trans (dilate (lift p) (lift_ne_zero p)))
      ((Manifold.Orientation.euclidean 3).toFun 0) =
      (Manifold.Orientation.euclidean 3).toFun 0 := by
    refine (_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)).2 ?_
    have e : (((turn p).trans (dilate (lift p) (lift_ne_zero p))) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        ‖lift p‖ • turnLin (combing p) := by
      ext v : 1
      simp [dilate, turn]
    rw [e, LinearMap.det_smul, turnLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
      det_turnMatrix (norm_combing p) (combing_one_lt p), mul_one]
    exact pow_pos (norm_pos_iff.2 (lift_ne_zero p)) _
  unfold frame
  refine (Manifold.Orientation.map_trans_apply _ _ _).trans ?_
  rw [hs]
  refine (map_projTangent (lift_ne_zero p)).trans ?_
  rw [proj_lift]
  rfl

/-! ### The lines of the fans -/

/-- The centre of the fan of the handlebody with the sign `σ`. -/
noncomputable def centre (σ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-σ * fanQ, fanH, 0]

/-- The direction of the lines of a fan which leaves the point `c`, oriented away from the
boundary plane: the pullback of the vertical vector by the inversion about `c`. -/
noncomputable def fanLine (c u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖u - c‖ ^ 2 • EuclideanSpace.single 2 1 - (2 * (u - c) 2) • (u - c)

/-- The centres have length one. -/
theorem norm_centre {σ : ℝ} (hσ : σ ^ 2 = 1) : ‖centre σ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [centre, mul_pow, hσ]
  linarith [fanH_sq_add_fanQ_sq]

/-- The three equations which say that the combing is a multiple of the fan line plus a multiple of
the radial vector, with the distance squared. -/
theorem fan_radial_equations {σ R R' lam c : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hσ : σ ^ 2 = 1)
    (hs : ‖s‖ = 1)
    (h : combVec R' s = lam • (σ • fanLine (centre σ) (R • s)) + c • s) :
    profilePhi R' (s 0) (s 1) * (-(σ * s 0)) - σ * s 2 =
        lam * (2 * R * (σ * s 2) * (fanQ - R * (-(σ * s 0)))) + c * (-(σ * s 0)) ∧
      profilePhi R' (s 0) (s 1) * s 1 + profileG R' (s 1) =
        lam * (2 * R * (σ * s 2) * (fanH - R * s 1)) + c * s 1 ∧
      profilePhi R' (s 0) (s 1) * (σ * s 2) + -(σ * s 0) =
        lam * (‖R • s - centre σ‖ ^ 2 - 2 * R ^ 2 * (σ * s 2) ^ 2) + c * (σ * s 2) ∧
      ‖R • s - centre σ‖ ^ 2 = R ^ 2 + 1 - 2 * R * (fanQ * (-(σ * s 0)) + fanH * s 1) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [combVec, fanLine, centre] at h0 h1 h2
  have hD : ‖R • s - centre σ‖ ^ 2 =
      R ^ 2 + 1 - 2 * R * (fanQ * (-(σ * s 0)) + fanH * s 1) := by
    have := sum_sq_of_norm hs
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [centre, mul_pow, sq_abs]
    linear_combination R ^ 2 * this + fanQ ^ 2 * hσ + fanH_sq_add_fanQ_sq
  refine ⟨?_, ?_, ?_, hD⟩
  · linear_combination (-σ) * h0 + (2 * lam * R * σ * s 2 * fanQ) * hσ
  · linear_combination h1
  · simp only [centre, neg_mul] at hD ⊢
    linear_combination σ * h2 + (lam * ‖R • s - !₂[-(σ * fanQ), fanH, 0]‖ ^ 2) * hσ

/-- The three equations which say that the combing is a multiple of the fan line, with the
distance squared. -/
theorem fan_equations {σ R R' lam : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hσ : σ ^ 2 = 1)
    (hs : ‖s‖ = 1)
    (h : combVec R' s = lam • (σ • fanLine (centre σ) (R • s))) :
    profilePhi R' (s 0) (s 1) * (-(σ * s 0)) - σ * s 2 =
        lam * (2 * R * (σ * s 2) * (fanQ - R * (-(σ * s 0)))) ∧
      profilePhi R' (s 0) (s 1) * s 1 + profileG R' (s 1) =
        lam * (2 * R * (σ * s 2) * (fanH - R * s 1)) ∧
      profilePhi R' (s 0) (s 1) * (σ * s 2) + -(σ * s 0) =
        lam * (‖R • s - centre σ‖ ^ 2 - 2 * R ^ 2 * (σ * s 2) ^ 2) ∧
      ‖R • s - centre σ‖ ^ 2 = R ^ 2 + 1 - 2 * R * (fanQ * (-(σ * s 0)) + fanH * s 1) := by
  simpa only [zero_mul, add_zero] using
    fan_radial_equations (c := 0) hσ hs (by rw [h, zero_smul, add_zero])

/-- On the plane `z = 0` the combing is vertical with the sign of the side of the disc only at
the centre of the fan and at the base point. -/
theorem combVec_plane {σ R lam : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hσ : σ = 1 ∨ σ = -1)
    (hR : R ∈ Icc (1 / 8 : ℝ) 8) (hs : ‖s‖ = 1) (hz : s 2 = 0) (hlam : 0 < lam)
    (h : combVec R s = lam • EuclideanSpace.single 2 σ) :
    (R = 1 ∧ s = centre σ) ∨
      (σ = 1 ∧ (R = 1 / 8 ∨ R = 8) ∧ s = !₂[-1, 0, 0]) ∨ (σ = -1 ∧ R = 7 ∧ s = !₂[1, 0, 0]) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [combVec, hz] at h0 h1 h2
  have hsum := sum_sq_of_norm hs
  rw [hz] at hsum
  have hx : s 0 = -(lam * σ) := by linarith
  have hx0 : s 0 ≠ 0 := by
    rw [hx]
    rcases hσ with rfl | rfl <;> linarith [hlam]
  have hφ : profilePhi R (s 0) (s 1) = 0 := h0.resolve_right hx0
  rw [hφ, zero_mul, zero_add] at h1
  have hsext : ∀ a b : ℝ, s 0 = a → s 1 = b → s = !₂[a, b, 0] := by
    intro a b ha hb
    ext i
    fin_cases i <;> simp [ha, hb, hz]
  rcases profile_eq_zero hR.1 hR.2 (by linarith) hφ h1 with ⟨hR8, hx1, hy⟩ | ⟨hR7, hx1, hy⟩ |
    ⟨hR1, hy⟩
  · refine Or.inr (Or.inl ⟨?_, hR8, hsext _ _ hx1 hy⟩)
    rcases hσ with rfl | rfl
    · rfl
    · linarith
  · refine Or.inr (Or.inr ⟨?_, hR7, hsext _ _ hx1 hy⟩)
    rcases hσ with rfl | rfl
    · linarith
    · rfl
  · refine Or.inl ⟨hR1, ?_⟩
    have hq : s 0 ^ 2 = fanQ ^ 2 := by
      rw [hy] at hsum
      linarith [fanH_sq_add_fanQ_sq]
    have hq0 : 0 < fanQ := by norm_num [fanQ]
    rw [centre]
    refine hsext _ _ ?_ hy
    rcases hσ with rfl | rfl <;> rcases sq_eq_sq_iff_eq_or_eq_neg.1 hq with e | e <;> linarith

/-- In the closed upper half shell the combing is no positive multiple of the fan line, except at
the centre of the fan and at the two copies of the base point. -/
theorem combing_ne_upper {R : ℝ} (hR : R ∈ Icc (1 / 8 : ℝ) 8) {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ‖s‖ = 1) (hz : 0 ≤ s 2) (hc : R • s ≠ centre 1)
    (hb : ¬((R = 1 / 8 ∨ R = 8) ∧ s = !₂[-1, 0, 0])) {lam : ℝ} (hlam : 0 < lam) :
    combing (proj (R • s)) ≠ lam • fanLine (centre 1) (R • s) := by
  intro h
  rw [combing_proj hR hs] at h
  have hn : 0 < ‖combVec R s‖ := norm_pos_iff.2 (combVec_ne_zero hR hs)
  have h' : combVec R s = (‖combVec R s‖ * lam) • fanLine (centre 1) (R • s) := by
    rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  set l := ‖combVec R s‖ * lam
  have hl : 0 < l := mul_pos hn hlam
  rcases hz.eq_or_lt with hz0 | hzp
  · have e : fanLine (centre 1) (R • s) = ‖R • s - centre 1‖ ^ 2 • EuclideanSpace.single 2 1 := by
      simp [fanLine, centre, ← hz0]
    have hd : 0 < ‖R • s - centre 1‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hc)) 2
    rw [e, smul_smul] at h'
    rcases combVec_plane (Or.inl rfl) hR hs hz0.symm (mul_pos hl hd) h' with
      ⟨rfl, rfl⟩ | ⟨-, hb'⟩ | ⟨hσ, -⟩
    · exact hc (one_smul _ _)
    · exact hb hb'
    · norm_num at hσ
  · obtain ⟨E₁, E₂, E₃, hD⟩ := fan_equations (σ := 1) (lam := l) (by norm_num) hs
      (by rw [one_smul]; exact h')
    simp only [one_mul] at E₁ E₂ E₃ hD
    have hR0 : 0 < R := by linarith [hR.1]
    have hs' : (-(s 0)) ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 := by rw [neg_sq]; exact sum_sq_of_norm hs
    have hp := fan_pos (by norm_num [fanQ]) hR0 hzp hl (by positivity) E₁ E₃
    have hu := profile_upper hR.1 hR.2 hs' hz hp
    rw [neg_neg] at hu
    rcases hu with ⟨h5, -, hφ, hG⟩ | ⟨h5, hcr⟩ | ⟨h5, hcr⟩
    · rw [hφ] at E₁ E₂ E₃
      rw [hG] at E₂
      exact fan_model fanH_sq_add_fanQ_sq (by norm_num [fanQ]) hs' hR0 hzp hl hD
        (by rw [modelPhi]; norm_num [fanQ]; ring) (modelG_eq h5) E₁ E₂ E₃
    · exact fan_left hs' hR0 (by norm_num [fanQ]; linarith) (by norm_num [fanQ, fanH]) hzp hl
        E₁ E₂ hcr
    · exact fan_right hs' (by norm_num [fanQ]; linarith) hzp hl hD E₁ E₂ E₃ hcr

/-- In the closed lower half shell the combing is no positive multiple of the fan line reversed,
except at the centre of the fan and at the two copies of the base point. -/
theorem combing_ne_lower {R : ℝ} (hR : R ∈ Icc (7 / 64 : ℝ) 7) {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ‖s‖ = 1) (hz : s 2 ≤ 0) (hc : R • s ≠ centre (-1))
    (hb : ¬((R = 7 / 64 ∨ R = 7) ∧ s = !₂[1, 0, 0])) {lam : ℝ} (hlam : 0 < lam) :
    combing (proj (R • s)) ≠ lam • -fanLine (centre (-1)) (R • s) := by
  intro h
  have hR0 : 0 < R := by linarith [hR.1]
  obtain ⟨R', hR', hcomb, hcase⟩ : ∃ R', R' ∈ Icc (1 / 8 : ℝ) 8 ∧
      combing (proj (R • s)) = ‖combVec R' s‖⁻¹ • combVec R' s ∧
      (R' = R ∧ R' ≤ 7 ∨ R' = 64 * R ∧ 7 ≤ R' ∧ R ≤ 1 / 8) := by
    rcases le_total (1 / 8) R with h8 | h8
    · exact ⟨R, ⟨h8, by linarith [hR.2]⟩, combing_proj ⟨h8, by linarith [hR.2]⟩ hs,
        Or.inl ⟨rfl, hR.2⟩⟩
    · have hm : 64 * R ∈ Icc (1 / 8 : ℝ) 8 := ⟨by linarith [hR.1], by linarith⟩
      exact ⟨64 * R, hm, combing_proj_inner hm hs, Or.inr ⟨rfl, by linarith [hR.1], h8⟩⟩
  rw [hcomb] at h
  have hn : 0 < ‖combVec R' s‖ := norm_pos_iff.2 (combVec_ne_zero hR' hs)
  have h' : combVec R' s = (‖combVec R' s‖ * lam) • ((-1 : ℝ) • fanLine (centre (-1)) (R • s)) := by
    rw [mul_smul, neg_one_smul, ← h, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  set l := ‖combVec R' s‖ * lam
  have hl : 0 < l := mul_pos hn hlam
  rcases hz.eq_or_lt with hz0 | hzp
  · have e : (-1 : ℝ) • fanLine (centre (-1)) (R • s) =
        ‖R • s - centre (-1)‖ ^ 2 • EuclideanSpace.single 2 (-1) := by
      simp [fanLine, centre, hz0]
      ext i
      fin_cases i <;> simp
    have hd : 0 < ‖R • s - centre (-1)‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hc)) 2
    rw [e, smul_smul] at h'
    rcases combVec_plane (Or.inr rfl) hR' hs hz0 (mul_pos hl hd) h' with
      ⟨h1, hsc⟩ | ⟨hσ, -⟩ | ⟨-, h7, hsb⟩
    · rcases hcase with ⟨e', -⟩ | ⟨-, h7, -⟩
      · exact hc (by rw [← e', h1, hsc, one_smul])
      · linarith
    · norm_num at hσ
    · refine hb ⟨?_, hsb⟩
      rcases hcase with ⟨e', -⟩ | ⟨e', -, -⟩
      · exact Or.inr (e' ▸ h7)
      · exact Or.inl (by linarith)
  · obtain ⟨E₁, E₂, E₃, hD⟩ := fan_equations (σ := -1) (lam := l) (by norm_num) hs h'
    simp only [neg_one_mul, neg_neg] at E₁ E₂ E₃ hD
    have hw : 0 < -(s 2) := by linarith
    have hs' : s 0 ^ 2 + s 1 ^ 2 + (-(s 2)) ^ 2 = 1 := by rw [neg_sq]; exact sum_sq_of_norm hs
    have hp := fan_pos (by norm_num [fanQ]) hR0 hw hl (by positivity) E₁ E₃
    rcases hcase with ⟨rfl, h7⟩ | ⟨-, h7, h8⟩
    · rcases profile_lower hR'.1 h7 hs' hw.le hp with ⟨h5, -, hφ, hG⟩ | ⟨h5, hcr⟩ | ⟨h5, hcr⟩
      · rw [hφ] at E₁ E₂ E₃
        rw [hG] at E₂
        exact fan_model fanH_sq_add_fanQ_sq (by norm_num [fanQ]) hs' hR0 hw hl hD
          (by rw [modelPhi]; norm_num [fanQ]; ring) (modelG_eq h5) E₁ E₂ E₃
      · exact fan_left hs' hR0 (by norm_num [fanQ]; linarith) (by norm_num [fanQ, fanH]) hw hl
          E₁ E₂ hcr
      · exact fan_right hs' (by norm_num [fanQ]; linarith) hw hl hD E₁ E₂ E₃ hcr
    · exact fan_left hs' hR0 (by norm_num [fanQ]; linarith) (by norm_num [fanQ, fanH]) hw hl
        E₁ E₂ (Or.inl (profile_outer h7 hR'.2 hs' hw.le hp))

end Kuperberg.SphereCircle
