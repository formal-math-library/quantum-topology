/-
Rotation and twist of the slanted framings along the two circles.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.FrameChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.SlantFrame

/-!
# Rotation and twist of the slanted framings

The circles of the diagram of genus one of the product of the 2-sphere and the circle keep their
total rotations in the slanted framings. Near the fibre over `(0, -1, 0)` the rotation is read from
the slant, and the twist is a quarter of a turn.

## Main results

* `frameVelocity_frameOf`, `rotationPair_of_eq`, `twistingPair_of_eq`: the coordinates of the
  velocity of a circle and of the normal of the surface in a slanted frame.
* `exists_isCircleRotation_lower`, `exists_isCircleRotation_upper`: the rotation and the twist along
  the two circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Kuperberg Kuperberg.SphereCircle

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- The direction of the velocity of a circle at the angle `τ`. -/
def circleTangent (ρ τ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-(ρ * Real.sin τ), ρ * Real.cos τ, 0]

variable {f : ℝ → ℝ} {R ρ a : ℝ} {n : EuclideanSpace ℝ (Fin 3)} {hn : ‖n‖ = 1} {h1 : n 1 < 1}
  {X : Space → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}

theorem smul_circleDir_ne_zero (hR : 0 < R) (hρ : ρ ^ 2 = 1) (τ : ℝ) : R • circleDir ρ τ ≠ 0 :=
  smul_ne_zero hR.ne' (norm_pos_iff.1 (by rw [norm_circleDir hρ]; exact one_pos))

/-- The point of the sphere below the point of a circle at the angle `τ`. -/
theorem circleAt_fst (hR : 0 < R) (hρ : ρ ^ 2 = 1) (τ : ℝ) :
    ((circleAt R ρ (Circle.exp τ)).1 : EuclideanSpace ℝ (Fin 3)) = circleDir ρ τ := by
  rw [circleAt_exp, proj, coe_direction (smul_circleDir_ne_zero hR hρ τ), norm_smul,
    norm_circleDir hρ, mul_one, Real.norm_eq_abs, abs_of_pos hR, smul_smul, inv_mul_cancel₀ hR.ne',
    one_smul]

theorem height_circleAt (hR : 0 < R) (hρ : ρ ^ 2 = 1) (τ : ℝ) :
    height (circleAt R ρ (Circle.exp τ)) = 0 := by
  rw [height, circleAt_fst hR hρ]
  rfl

/-- The velocity of a circle in the frame with the directions `X`. -/
theorem frameVelocity_frameOf (hR : 0 < R) (hρ : ρ ^ 2 = 1) (τ : ℝ) :
    frameVelocity (frameOf X) (circleAt R ρ) τ =
      (X (circleAt R ρ (Circle.exp τ))).symm (circleTangent ρ τ) := by
  have hcurve : HasDerivAt (fun s => R • circleDir ρ s) (R • circleTangent ρ τ) τ := by
    have h1 : HasDerivAt (fun s => ![ρ * Real.cos s, ρ * Real.sin s, 0])
        ![-(ρ * Real.sin τ), ρ * Real.cos τ, 0] τ := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa using (Real.hasDerivAt_cos τ).const_mul ρ
      · simpa using (Real.hasDerivAt_sin τ).const_mul ρ
      · simpa using hasDerivAt_const τ (0 : ℝ)
    exact ((PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt τ h1).const_smul R
  have hne := smul_circleDir_ne_zero hR hρ τ
  have e : (fun s : ℝ => circleAt R ρ (Circle.exp s)) = proj ∘ fun s => R • circleDir ρ s :=
    funext fun s => circleAt_exp R ρ s
  rw [frameVelocity, e, circleAt_exp]
  have hd : mfderiv 𝓘(ℝ, ℝ) model (proj ∘ fun s => R • circleDir ρ s) τ = _ :=
    mfderiv_comp τ (mdifferentiableAt_proj hne) hcurve.differentiableAt.mdifferentiableAt
  rw [hd, mfderiv_eq_fderiv]
  refine (congrArg (frameOf X (proj (R • circleDir ρ τ))).symm (congrArg
    (mfderiv (𝓡 3) model proj (R • circleDir ρ τ))
    (show fderiv ℝ (fun s => R • circleDir ρ s) τ 1 = R • circleTangent ρ τ
      by rw [hcurve.hasFDerivAt.fderiv]; simp))).trans ?_
  refine (frameOf_symm_mfderiv hne _).trans ?_
  rw [norm_smul, norm_circleDir hρ, mul_one, Real.norm_eq_abs, abs_of_pos hR, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul]

/-- The normal of the surface in a frame which starts with the vector `n` and slants by `a`. -/
theorem frameGradient_of_eq {p : Space} (hp : height p = 0) (hX : X p = (turnTo n hn h1).trans
    (slant a p.1)) (i : Fin 3) : frameGradient (frameOf X) height p i = turnMatrix n 2 i := by
  have hl : lift p 2 = 0 := by
    show radius p * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0
    rw [show (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hp, mul_zero]
  have h := frameGradient_frameOf (X := X) (lift_ne_zero p) hl i
  rw [proj_lift] at h
  rw [h, hX, LinearEquiv.trans_apply, slant_apply, PiLp.add_apply, PiLp.smul_apply,
    show (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hp, smul_zero, add_zero, turnTo_apply,
    Fin.sum_univ_three]
  fin_cases i <;> simp

/-- The twist along a circle of a frame which starts with the vector `n` and slants by `a`. -/
theorem twistingPair_of_eq (hR : 0 < R) (hρ : ρ ^ 2 = 1) (τ : ℝ)
    (hX : X (circleAt R ρ (Circle.exp τ)) = (turnTo n hn h1).trans
      (slant a (circleAt R ρ (Circle.exp τ)).1)) :
    twistingPair (frameOf X) height (circleAt R ρ) τ = ⟨turnMatrix n 2 1, turnMatrix n 2 2⟩ := by
  rw [twistingPair, frameGradient_of_eq (height_circleAt hR hρ τ) hX,
    frameGradient_of_eq (height_circleAt hR hρ τ) hX]

/-- The rotation along a circle of a frame which starts with the vector `n` and slants by `a`. -/
theorem rotationPair_of_eq (hR : 0 < R) (hρ : ρ ^ 2 = 1) (τ : ℝ)
    (hX : X (circleAt R ρ (Circle.exp τ)) = (turnTo n hn h1).trans
      (slant a (circleAt R ρ (Circle.exp τ)).1)) (hna : a = 0 ∨ n = circleDir ρ τ) :
    rotationPair (frameOf X) height (circleAt R ρ) τ =
      ⟨inner ℝ n (circleTangent ρ τ) + a * (ρ * Real.sin τ), inner ℝ n (circleDir ρ τ)⟩ := by
  have hs := circleAt_fst hR hρ τ
  have hh := height_circleAt hR hρ τ
  set p := circleAt R ρ (Circle.exp τ) with hp
  have hsum := sum_sq_of_norm hn
  have hsc := Real.sin_sq_add_cos_sq τ
  have hslope : slopeForm p.1 (circleTangent ρ τ) = -(ρ * Real.sin τ) := by
    rw [slopeForm_apply, hs]
    simp [circleDir, circleTangent, PiLp.inner_apply, Fin.sum_univ_three]
    right
    ring
  have hsq : ∑ i, frameGradient (frameOf X) height p i ^ 2 = 1 := by
    simp only [frameGradient_of_eq hh hX, Fin.sum_univ_three]
    exact turnMatrixOf_row hsum h1
  have hinv : (X p).symm (circleTangent ρ τ) = (turnTo n hn h1).symm
      (circleTangent ρ τ + (a * (ρ * Real.sin τ)) • (p.1 : EuclideanSpace ℝ (Fin 3))) := by
    rw [hX, LinearEquiv.trans_symm, LinearEquiv.trans_apply, slant_symm_apply, slant_apply, hslope]
    congr 3
    ring
  rw [rotationPair, ← hp, hsq, Real.sqrt_one, mul_one, frameVelocity_frameOf hR hρ, ← hp, hinv, hs,
    frameGradient_of_eq hh hX, frameGradient_of_eq hh hX, turnTo_symm_apply, turnTo_symm_apply,
    turnTo_symm_apply]
  have hrot := turnMatrixOf_rotation hsum h1
  refine Complex.ext ?_ ?_
  · rcases hna with h0 | h0
    · simp [h0, circleTangent, turnMatrixOf, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    · simp [h0, circleTangent, circleDir, turnMatrixOf, PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (a * ρ * Real.sin τ) * (hρ + ρ ^ 2 * hsc)
  · have h2 := hrot (ρ * Real.cos τ) (ρ * Real.sin τ)
    have h3 := hrot (ρ * Real.sin τ) (-(ρ * Real.cos τ))
    have h4 : a * (n 0 * (ρ * Real.sin τ) - n 1 * (ρ * Real.cos τ)) = 0 := by
      rcases hna with h0 | h0
      · rw [h0, zero_mul]
      · rw [h0]
        simp [circleDir]
        ring_nf
        simp
    simp only [circleTangent, circleDir, PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply,
      PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, turnMatrix] at h2 h3 h4 ⊢
    simp
    linear_combination h2 + (a * ρ * Real.sin τ) * h3 + (ρ * Real.sin τ) * h4

/-! ### The change of the angles -/

/-- An angle of a pair in the upper half plane is in the first half of a turn. -/
theorem _root_.Kuperberg.IsAngle.mem_Ioo {x y a : ℝ} {k : ℤ} (h : IsAngle x y a) (hy : 0 < y)
    (h1 : k - 1 / 2 ≤ a) (h2 : a ≤ k + 1) : a ∈ Ioo (k : ℝ) (k + 1 / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨e, e'⟩ := h
  have hs : 0 < Real.sin (2 * π * a) := by
    have h1 := mul_pos hy e'
    have h2 : y * (x * Real.cos (2 * π * a) + y * Real.sin (2 * π * a)) =
        (x ^ 2 + y ^ 2) * Real.sin (2 * π * a) := by linear_combination -x * e
    rw [h2] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 (by positivity)
  have hs' : Real.sin (2 * π * (a - k)) = Real.sin (2 * π * a) := by
    rw [show 2 * π * (a - k) = 2 * π * a - k * (2 * π) by ring, Real.sin_sub_int_mul_two_pi]
  rw [← hs'] at hs
  constructor
  · by_contra hc
    exact absurd hs (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith)
      (by nlinarith)))
  · by_contra hc
    rw [← Real.sin_sub_two_pi] at hs
    exact absurd hs (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith)
      (by nlinarith)))

/-- A unit vector with a negative second coordinate starts a frame whose third vector points
upwards. -/
theorem turnMatrix_two_two_pos {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (h : n 1 < 0) :
    0 < turnMatrix n 2 2 := by
  have h1 := sum_sq_of_norm hn
  have h2 : turnMatrix n 2 2 = 1 - n 2 ^ 2 / (1 - n 1) := rfl
  rw [h2, sub_pos, div_lt_one (by linarith)]
  nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]

/-- Near the fibre over `(0, -1, 0)` the combing points outwards along the circles. -/
theorem inner_combing_pos (h : (R = 7 ∧ ρ = 1) ∨ (R = 8 ∧ ρ = -1)) {τ : ℝ}
    (hτ : ρ * Real.sin τ ≤ -(19 / 20)) :
    0 < inner ℝ (combing (circleAt R ρ (Circle.exp τ))) (circleDir ρ τ) := by
  have hρ : ρ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hR : R ∈ Icc (1 / 8 : ℝ) 8 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hsc := Real.sin_sq_add_cos_sq τ
  have hc := Real.cos_le_one τ
  rw [circleAt_exp, combing_proj hR (norm_circleDir hρ τ), inner_smul_left]
  refine mul_pos (inv_pos.2 (norm_pos_iff.2 (combVec_ne_zero hR (norm_circleDir hρ τ)))) ?_
  have h1 : inner ℝ (combVec R (circleDir ρ τ)) (circleDir ρ τ) =
      ρ * ((1 - Real.cos τ) / 4) - ρ * Real.sin τ ^ 3 / 2 := by
    rw [combVec_circle h]
    simp [circleDir, PiLp.inner_apply, Fin.sum_univ_three, circSecond, circPhi, discPhi]
    linear_combination (ρ * ((1 - Real.cos τ) / 4) - ρ ^ 3 * Real.sin τ ^ 3 / 2 -
      ρ ^ 2 * Real.sin τ ^ 2) * (ρ ^ 2 * hsc + hρ) - ρ * Real.sin τ ^ 3 / 2 * hρ
  rw [h1]
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · have h2 : Real.sin τ ^ 3 ≤ 0 := by nlinarith [sq_nonneg (Real.sin τ)]
    nlinarith
  · have h2 : -(1 / 3) ≤ Real.cos τ := by nlinarith
    have h3 : (19 / 20) ^ 3 ≤ Real.sin τ ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith

/-- The rotation of a circle after the change of the framing. -/
theorem exists_isCircleRotation_direct (hf : Continuous f)
    (h : (R = 7 ∧ ρ = 1) ∨ (R = 8 ∧ ρ = -1)) {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (H : IsCircleRotation frame height (circleAt R ρ) (-ρ) ϑ ψ θ ψ₀) :
    ∃ ϑ' ψ' : ℝ → ℝ,
      IsCircleRotation (frameOf (direct f)) height (circleAt R ρ) (-ρ) ϑ' ψ' θ ψ₀ ∧
        ∀ τ ∈ Ioo 0 (2 * π), |ϑ' τ - ϑ τ| < 1 / 2 ∧ |ψ' τ - ψ τ| < 1 / 2 := by
  have hρ : ρ ^ 2 = 1 := by rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hR : 0 < R := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hone : ∀ τ, ((circleAt R ρ (Circle.exp τ)).1 : EuclideanSpace ℝ (Fin 3)) 1 =
      ρ * Real.sin τ := fun τ => by
    rw [circleAt_fst hR hρ]
    rfl
  have hbase : frameOf turn = frame := funext fun p => frameOf_eq rfl
  refine exists_isCircleRotation_of_eq_or_pos isFraming_frame (isFraming_direct hf) contMDiff_height
    H ?_ fun τ => ?_
  · have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), -(19 / 20) < ρ * Real.sin τ :=
      (continuous_const.mul Real.continuous_sin).continuousAt.eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [h1] with τ hτ
    exact frameOf_eq (direct_of_ge (by rw [hone]; exact hτ.le))
  · rcases le_total (-(19 / 20)) (ρ * Real.sin τ) with h1 | h1
    · exact .inl (frameOf_eq (direct_of_ge (by rwa [hone])))
    · refine .inr ?_
      have hc := inner_combing_pos h h1
      have h0 : turn (circleAt R ρ (Circle.exp τ)) = (turnTo (combing _) (norm_combing _)
          (combing_one_lt _)).trans (slant 0 (circleAt R ρ (Circle.exp τ)).1) :=
        LinearEquiv.ext fun v => by
          rw [LinearEquiv.trans_apply, slant_apply, mul_zero, zero_smul, add_zero]
          rfl
      have hna : amount f (circleAt R ρ (Circle.exp τ)) = 0 ∨
          radial (circleAt R ρ (Circle.exp τ)) = circleDir ρ τ := by
        rcases le_total (-(24 / 25)) (ρ * Real.sin τ) with h | h
        · exact .inl (amount_of_ge f (by rwa [hone]))
        · exact .inr ((radial_of_le (by rwa [hone])).trans (circleAt_fst hR hρ τ))
      have h2 : direct f (circleAt R ρ (Circle.exp τ)) = (turnTo (radial _) (norm_radial _)
          (radial_one_lt _)).trans (slant (amount f _) (circleAt R ρ (Circle.exp τ)).1) := rfl
      rw [← hbase, rotationPair_of_eq hR hρ τ h0 (.inl rfl), twistingPair_of_eq hR hρ τ h0,
        rotationPair_of_eq hR hρ τ h2 hna, twistingPair_of_eq hR hρ τ h2]
      refine ⟨⟨hc, ?_⟩, turnMatrix_two_two_pos (norm_combing _) (combing_one_neg (by rwa [hone])),
        turnMatrix_two_two_pos (norm_radial _) (radial_one_neg (by rwa [hone]))⟩
      show 0 < inner ℝ (radial _) (circleDir ρ τ)
      rw [radial, inner_smul_left]
      refine mul_pos (inv_pos.2 (norm_pos_iff.2 (radialVec_ne_zero _))) ?_
      rw [radialVec, inner_add_left, inner_smul_left, inner_smul_left, circleAt_fst hR hρ,
        real_inner_self_eq_norm_sq, norm_circleDir hρ]
      obtain ⟨h3, h4⟩ := cap_mem_Icc (19 / 20) (24 / 25) (circleDir ρ τ 1)
      simp only [conj_trivial, one_pow, mul_one]
      rcases h4.eq_or_lt with h5 | h5
      · rw [h5]
        simp
      · nlinarith [mul_pos (sub_pos.2 h5) hc]

/-! ### The two circles -/

/-- The rotation and the twist of a slanted framing at a point near the fibre over `(0, -1, 0)`. -/
theorem isAngle_of_le (hR : 0 < R) (hρ : ρ ^ 2 = 1) {τ : ℝ} (hτ : ρ * Real.sin τ ≤ -(97 / 100))
    {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}
    (H : IsCircleRotation (frameOf (direct f)) height (circleAt R ρ) σ ϑ ψ θ ψ₀)
    (h0 : τ ∈ Ioo 0 (2 * π)) :
    IsAngle (f (ρ * Real.cos τ) * (ρ * Real.sin τ)) 1 (ϑ τ) ∧ IsAngle 0 1 (ψ τ) := by
  have hs := circleAt_fst hR hρ τ
  have h1 : ((circleAt R ρ (Circle.exp τ)).1 : EuclideanSpace ℝ (Fin 3)) 1 = ρ * Real.sin τ := by
    rw [hs]
    rfl
  have h2 : radial (circleAt R ρ (Circle.exp τ)) = circleDir ρ τ :=
    (radial_of_le (by rw [h1]; linarith)).trans hs
  have h3 : direct f (circleAt R ρ (Circle.exp τ)) = (turnTo (radial _) (norm_radial _)
      (radial_one_lt _)).trans (slant (amount f _) (circleAt R ρ (Circle.exp τ)).1) := rfl
  have h4 := rotationPair_of_eq hR hρ τ h3 (.inr h2)
  have h5 := twistingPair_of_eq hR hρ τ h3
  have h6 : amount f (circleAt R ρ (Circle.exp τ)) = f (ρ * Real.cos τ) := by
    rw [amount, cap_of_le (by norm_num) (by rw [h1]; exact hτ), one_mul, hs]
    rfl
  rw [h2, h6, real_inner_self_eq_norm_sq, norm_circleDir hρ, one_pow] at h4
  rw [h2] at h5
  obtain ⟨h7, h8⟩ := H.2.2.2.1 τ h0
  constructor
  · have h9 : inner ℝ (circleDir ρ τ) (circleTangent ρ τ) = 0 := by
      simp [circleDir, circleTangent, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    rw [h9, zero_add] at h4
    have := congrArg Complex.re h4
    have := congrArg Complex.im h4
    simp_all [rotationPair]
  · have := congrArg Complex.re h5
    have := congrArg Complex.im h5
    simp_all [twistingPair, circleDir, turnMatrixOf]

/-- A number between `0` and `1` is not an integer. -/
theorem ne_intCast {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (z : ℤ) : x ≠ z := fun e => by
  rw [e] at h0 h1
  have h2 : 0 < z := by exact_mod_cast h0
  have h3 : z < 1 := by exact_mod_cast h1
  omega

/-- **The lower circle in a slanted framing.** Near the fibre over `(0, -1, 0)` its rotation is
between minus one and minus one half, and its twist is one turn and a quarter. -/
theorem exists_isCircleRotation_lower (hf : Continuous f) : ∃ ϑ ψ : ℝ → ℝ,
    IsCircleRotation (frameOf (direct f)) height (circleAt 7 1) (-1) ϑ ψ (-(1 / 2)) (3 / 4) ∧
      ∀ τ ∈ Ioo 0 (2 * π), Real.sin τ ≤ -(97 / 100) →
        ϑ τ ∈ Ioo (-1 : ℝ) (-(1 / 2)) ∧ IsAngle (f (Real.cos τ) * Real.sin τ) 1 (ϑ τ) ∧
          ψ τ = 5 / 4 := by
  have hπ := Real.pi_pos
  obtain ⟨r1, r2, r3, r4⟩ := rotAngle_spec
  obtain ⟨l1, l2, l3, l4⟩ := lowerTwist_spec
  obtain ⟨ϑ, ψ, H, h⟩ := exists_isCircleRotation_direct hf (.inl ⟨rfl, rfl⟩)
    (isCircleRotation_circle (ϑ := fun τ => -rotAngle τ) (θ := -(1 / 2)) (ψ₀ := 3 / 4)
      (.inl ⟨rfl, rfl⟩) r1.neg l1 (fun τ hτ => by simpa [rotPair] using (r2 τ hτ).mirror) l2
      (by simpa using r3.neg) r4.neg l3
      (by rw [show (3 / 4 : ℝ) - 1 * -(1 / 2) = 5 / 4 by norm_num]; exact l4)
      (ne_intCast (by norm_num) (by norm_num)))
  refine ⟨ϑ, ψ, H, fun τ hτ hs => ?_⟩
  obtain ⟨h1, h2⟩ := isAngle_of_le (by norm_num) (by norm_num) (by rwa [one_mul]) H hτ
  rw [one_mul, one_mul] at h1
  have hτπ : ¬τ ≤ π := fun h => by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hτ.1.le h]
  obtain ⟨h3, h4⟩ := h τ hτ
  rw [rotAngle, if_neg hτπ, abs_lt] at h3
  rw [lowerTwist, if_neg hτπ, abs_lt] at h4
  have h5 := arg_turns_range (Complex.I * rotPair (-1) τ)
  have h6 := arg_turns_range (-Complex.I * twistPair 1 τ)
  have h7 := abs_lt.1 (h5.2.2.1 (by
    have h8 : Real.sin τ ^ 3 < 0 := by nlinarith [sq_nonneg (Real.sin τ)]
    simp [rotPair]
    linarith [Real.cos_le_one τ]))
  refine ⟨?_, h1, h2.unique (b := 5 / 4) ?_ (by linarith) (by linarith)⟩
  · have h8 := h1.mem_Ioo (k := -1) one_pos (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h8
    norm_num at h8 ⊢
    exact h8
  · have h8 : 2 * π * (5 / 4) = π / 2 + 2 * π := by ring
    rw [IsAngle, h8, Real.sin_add_two_pi, Real.cos_add_two_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    norm_num

/-- **The upper circle in a slanted framing.** Near the fibre over `(0, -1, 0)` its rotation is
between zero and one half, and its twist is a quarter of a turn. -/
theorem exists_isCircleRotation_upper (hf : Continuous f) : ∃ ϑ ψ : ℝ → ℝ,
    IsCircleRotation (frameOf (direct f)) height (circleAt 8 (-1)) 1 ϑ ψ (1 / 2) (1 / 4) ∧
      ∀ τ ∈ Ioo 0 (2 * π), 97 / 100 ≤ Real.sin τ →
        ϑ τ ∈ Ioo (0 : ℝ) (1 / 2) ∧ IsAngle (f (-Real.cos τ) * -Real.sin τ) 1 (ϑ τ) ∧
          ψ τ = 1 / 4 := by
  have hπ := Real.pi_pos
  obtain ⟨r1, r2, r3, r4⟩ := rotAngle_spec
  obtain ⟨u1, u2, u3, u4⟩ := upperTwist_spec
  obtain ⟨ϑ, ψ, H, h⟩ := exists_isCircleRotation_direct hf (.inr ⟨rfl, rfl⟩)
    (isCircleRotation_circle (θ := 1 / 2) (ψ₀ := 1 / 4) (.inr ⟨rfl, rfl⟩) r1 u1 r2 u2 r3 r4 u3
      (by rw [show (1 / 4 : ℝ) - (-1) * (1 / 2) = 3 / 4 by norm_num]; exact u4)
      (ne_intCast (by norm_num) (by norm_num)))
  refine ⟨ϑ, ψ, by rwa [neg_neg] at H, fun τ hτ hs => ?_⟩
  obtain ⟨h1, h2⟩ := isAngle_of_le (by norm_num) (by norm_num) (by linarith) H hτ
  rw [neg_one_mul, neg_one_mul] at h1
  have hτπ : τ ≤ π := not_lt.1 fun h => by linarith [(sin_sign hτ.1 hτ.2).2 h]
  obtain ⟨h3, h4⟩ := h τ hτ
  have hsc := Real.sin_sq_add_cos_sq τ
  have hc : -(1 / 3) ≤ Real.cos τ := by nlinarith
  have hs3 : (97 / 100) ^ 3 ≤ Real.sin τ ^ 3 := pow_le_pow_left₀ (by norm_num) hs 3
  have him : 0 < (rotPair (-1) τ).im := by
    simp [rotPair]
    linarith
  have h5 : rotAngle τ ∈ Icc (0 : ℝ) (1 / 2) := by
    rw [rotAngle, if_pos hτπ]
    split_ifs
    · have h6 := arg_turns_range (rotPair (-1) τ)
      exact ⟨(h6.2.2.2.2 him).le, h6.2.1⟩
    · have h6 := arg_turns_range (-rotPair (-1) τ)
      have h7 := h6.2.2.2.1 (by rw [Complex.neg_im]; linarith)
      exact ⟨by linarith, by linarith⟩
  have h6 : upperTwist τ ∈ Icc (0 : ℝ) (1 / 2) := by
    have h7 := arg_turns_range (-twistPair (-1) τ)
    have h8 : circSecond (-1) τ < 0 := by
      have h9 : 0 < circPhi (-1) τ + 1 := by
        simp [circPhi, discPhi]
        nlinarith [Real.sin_le_one τ]
      rw [circSecond]
      nlinarith
    have h9 := h7.2.2.2.1 (by
      have h10 : 0 ≤ circLength (-1) τ := Real.sqrt_nonneg _
      simp [twistPair]
      nlinarith [sq_nonneg (circPhi (-1) τ * Real.cos τ)])
    exact ⟨by rw [upperTwist]; linarith, by rw [upperTwist]; linarith⟩
  rw [abs_lt] at h3 h4
  refine ⟨?_, h1, h2.unique (b := 1 / 4) ?_ (by linarith [h6.2]) (by linarith [h6.1])⟩
  · have h8 := h1.mem_Ioo (k := 0) one_pos (by push_cast; linarith [h5.1])
      (by push_cast; linarith [h5.2])
    push_cast at h8
    rwa [zero_add] at h8
  · have h8 : 2 * π * (1 / 4) = π / 2 := by ring
    rw [IsAngle, h8, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

/-- The rotations of two circles at a perpendicular crossing. -/
theorem sub_eq_of_perpendicular {x y a b : ℝ} (hx : 0 < x) (hxy : x * y = -1) (ha : IsAngle x 1 a)
    (hb : IsAngle y 1 b) (ha' : a ∈ Ioo (-1 : ℝ) (-(1 / 2))) (hb' : b ∈ Ioo (0 : ℝ) (1 / 2)) :
    a - b = -(5 / 4) := by
  have h1 := (ha.quarter.smul (inv_pos.2 hx)).quarter.quarter.quarter.quarter
  have hy : x⁻¹ * -1 = y := by
    field_simp
    linarith
  rw [inv_mul_cancel₀ hx.ne', hy, neg_neg, neg_neg] at h1
  linarith [h1.unique hb (by linarith [ha'.1, ha'.2, hb'.1, hb'.2])
    (by linarith [ha'.1, ha'.2, hb'.1, hb'.2])]

/-- The rotations of two circles at a perpendicular crossing in the other direction. -/
theorem sub_eq_of_perpendicular_of_neg {x y a b : ℝ} (hx : x < 0) (hxy : x * y = -1)
    (ha : IsAngle x 1 a) (hb : IsAngle y 1 b) (ha' : a ∈ Ioo (-1 : ℝ) (-(1 / 2)))
    (hb' : b ∈ Ioo (0 : ℝ) (1 / 2)) : a - b = -(3 / 4) := by
  have h1 := ha.quarter.quarter.quarter.smul (inv_pos.2 (neg_pos.2 hx))
  have hy : (-x)⁻¹ = y := inv_eq_of_mul_eq_one_right (by linarith)
  rw [inv_mul_cancel₀ (neg_pos.2 hx).ne', hy, neg_neg, mul_one] at h1
  linarith [h1.unique hb (by linarith [ha'.1, ha'.2, hb'.1, hb'.2])
    (by linarith [ha'.1, ha'.2, hb'.1, hb'.2])]

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
