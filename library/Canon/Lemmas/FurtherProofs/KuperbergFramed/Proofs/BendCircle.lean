/-
The rotation and the twist of the framing of a bend along the first of its two ovals.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendBase
import Canon.Lemmas.Skein.SmoothTransitionHalf

/-!
# The lower circle of a bend

A bend of a Heegaard surface adds two circles to the diagram, which are ovals in the chart of the
bend. In the framing of the bend the rotation and the twist along the first oval are read from two
plane vectors which are never opposite to the first axis.

## Main definitions

* `ovalTurn`, `ovalTwist`: these vectors.

## Main results

* `isCircleRotation_bendOval`: the rotation and the twist along the oval.
* `exists_isLowerCircle_bendOval`: the oval is a lower circle, with its numbers at the crossing with
  the second oval.
-/

open Set Filter Metric Kuperberg Manifold
open Canon.BirthModel (Space height)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {d τ : ℝ}

/-- The oval of a bend at an angle, in the coordinates at the saddle. -/
theorem bendOval_exp (d τ : ℝ) :
    bendOval d (Circle.exp τ) = bendMorse.symm !₂[d * Real.sin τ, -Real.cos τ, 0] := by
  rw [bendOval, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]

/-- The circle from which the oval is obtained lies in the image of the coordinates. -/
theorem mem_bendMorse_target (hd : d = 1 ∨ d = -1) (τ : ℝ) :
    (!₂[d * Real.sin τ, -Real.cos τ, 0] : Space) ∈ bendMorse.target := by
  rw [bendMorse_target]
  show -√2 < d * Real.sin τ
  have h1 := Real.neg_one_le_sin τ
  have h2 := Real.sin_le_one τ
  have h3 : 1 < √2 := Real.one_lt_sqrt_two
  rcases hd with rfl | rfl <;> linarith

/-- The coordinates of the points of the oval. -/
theorem bendOval_coord (hd : d = 1 ∨ d = -1) (τ : ℝ) :
    -1 < bendOval d (Circle.exp τ) 0 ∧ bendLine (bendOval d (Circle.exp τ) 0) = d * Real.sin τ ∧
      √(3 / 2) * bendOval d (Circle.exp τ) 1 = -Real.cos τ ∧
        bendOval d (Circle.exp τ) 2 = 0 := by
  have h := mem_bendMorse_target hd τ
  have h1 := bendMorse.map_target h
  rw [← bendOval_exp, bendMorse_source] at h1
  have h2 := bendMorse.right_inv h
  rw [← bendOval_exp, bendMorse_apply] at h2
  have h3 := fun i => congrArg (fun v : Space => v i) h2
  have h32 : √(3 / 2) ≠ (0 : ℝ) := (Real.sqrt_pos.2 (by norm_num)).ne'
  exact ⟨h1, h3 0, h3 1, (mul_eq_zero.1 (h3 2)).resolve_left h32⟩

/-- The oval is a smooth curve. -/
theorem contDiff_bendOval (hd : d = 1 ∨ d = -1) :
    ContDiff ℝ ∞ fun τ : ℝ => bendOval d (Circle.exp τ) := by
  refine contDiff_iff_contDiffAt.2 fun τ => ?_
  have h := (contDiffOn_bendMorse_symm.contDiffAt
    (bendMorse.open_target.mem_nhds (mem_bendMorse_target hd τ)))
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => (!₂[d * Real.sin τ, -Real.cos τ, 0] : Space) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul Real.contDiff_sin
    · exact Real.contDiff_cos.neg
    · exact contDiff_const
  exact (h.comp τ h1.contDiffAt).congr_of_eventuallyEq
    (.of_forall fun s => bendOval_exp d s)

/-- The velocity of the oval, and the slope of the surface of the bend along it. -/
theorem exists_velocity_bendOval (hd : d = 1 ∨ d = -1) (τ : ℝ) : ∃ (L : ℝ) (v : Space), 0 < L ∧
    HasDerivAt (fun s : ℝ => bendOval d (Circle.exp s)) v τ ∧ L * v 0 = d * Real.cos τ ∧
      √(3 / 2) * v 1 = Real.sin τ ∧ v 2 = 0 ∧
        bendOval d (Circle.exp τ) 0 ^ 2 - 1 = 4 / 3 * L * (d * Real.sin τ) := by
  have hv := ((contDiff_bendOval hd).differentiable (by simp) τ).hasDerivAt
  obtain ⟨h1, h2, -, -⟩ := bendOval_coord hd τ
  have hc : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => bendOval d (Circle.exp s) i) _ τ := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ hv
  refine ⟨_, _, bendLine_slope_pos h1, hv, ?_, ?_, ?_, ?_⟩
  · refine (((hasDerivAt_bendLine (by linarith)).comp τ (hc 0)).congr_of_eventuallyEq
      (.of_forall fun s => (bendOval_coord hd s).2.1.symm)).unique
        ((Real.hasDerivAt_sin τ).const_mul d)
  · refine (((hc 1).const_mul √(3 / 2)).congr_of_eventuallyEq
      (.of_forall fun s => (bendOval_coord hd s).2.2.1.symm)).unique
        ((Real.hasDerivAt_cos τ).neg.congr_deriv (neg_neg _))
  · exact ((hc 2).congr_of_eventuallyEq
      (.of_forall fun s => (bendOval_coord hd s).2.2.2.symm)).unique (hasDerivAt_const τ (0 : ℝ))
  · rw [← h2, bendLine]
    have h3 : √((bendOval d (Circle.exp τ) 0 + 2) / 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    field_simp
    ring

/-- The oval lies in a small ball. -/
theorem norm_bendOval_lt (hd : d = 1 ∨ d = -1) (τ : ℝ) : ‖bendOval d (Circle.exp τ)‖ < 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := bendOval_coord hd τ
  set p := bendOval d (Circle.exp τ)
  have h4 : √(3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h5 : p 1 ^ 2 ≤ 1 := by
    have h6 : (√(3 / 2) * p 1) ^ 2 = (-Real.cos τ) ^ 2 := congrArg (· ^ 2) h2
    rw [mul_pow, h4] at h6
    nlinarith [Real.sin_sq_add_cos_sq τ, sq_nonneg (Real.sin τ)]
  have h6 : p 0 ≤ 2 := by
    by_contra! h7
    have h8 := strictMonoOn_bendLine (show (2 : ℝ) ∈ Ici (-1) by norm_num)
      (show p 0 ∈ Ici (-1) from h0.le) h7
    have h9 : bendLine 2 = √2 := by norm_num [bendLine]
    have h10 := Real.one_lt_sqrt_two
    have h11 := Real.neg_one_le_sin τ
    have h12 := Real.sin_le_one τ
    rcases hd with rfl | rfl <;> linarith
  have h7 : ‖p‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h3]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h7

/-- The oval lies in the surface of the bend. -/
theorem height_bendOval (hd : d = 1 ∨ d = -1) (τ : ℝ) :
    height 1 (-1) 0 (bendOval d (Circle.exp τ)) = 0 := by
  have h1 := neck_bendMorse (p := bendOval d (Circle.exp τ))
    (by linarith [(bendOval_coord hd τ).1])
  rw [height_eq_of_norm_le (norm_bendOval_lt hd τ).le]
  rw [bendOval_exp, bendMorse.right_inv (mem_bendMorse_target hd τ), ← bendOval_exp] at h1
  have h2 : neck (!₂[d * Real.sin τ, -Real.cos τ, 0] : Space) = 0 := by
    have := Real.sin_sq_add_cos_sq τ
    rcases hd with rfl | rfl <;> simp [neck]
  linarith

/-- The angle of the framing along the oval. -/
theorem bendAngle_bendOval (hd : d = 1 ∨ d = -1) (τ : ℝ) :
    0 ≤ Real.sin (bendAngle (bendOval d (Circle.exp τ))) ∧
      (1 / 2 < Real.cos τ → bendAngle (bendOval d (Circle.exp τ)) = 0) ∧
        (Real.cos τ = -1 → bendAngle (bendOval d (Circle.exp τ)) = π / 2) := by
  obtain ⟨-, -, h2, h3⟩ := bendOval_coord hd τ
  set p := bendOval d (Circle.exp τ)
  have h4 : √(3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h5 : 0 < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
  have h6 : √(3 / 2) < 2 := by nlinarith
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_, fun h => ?_, fun h => ?_⟩
  · exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  · have := Real.smoothTransition.le_one ((1 + 4 * (p 1 - p 2)) / 2)
    unfold bendAngle
    nlinarith [Real.pi_pos]
  · rw [bendAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [h3]
    nlinarith
  · rw [bendAngle, Real.smoothTransition.one_of_one_le, mul_one]
    rw [h3]
    nlinarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ}
  {ψ : OpenPartialHomeomorph M Space}

/-- The velocity of the oval in the framing of the bend. -/
theorem frameVelocity_bendOval (hF : ∀ y ∈ closedBall (0 : Space) 3, ∀ v : EuclideanSpace ℝ (Fin 3),
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (bendTurn (bendAngle y) v))
    (hb : IsBentSurface h h' ψ) (hd : d = 1 ∨ d = -1) {v : Space}
    (hv : HasDerivAt (fun s : ℝ => bendOval d (Circle.exp s)) v τ) :
    frameVelocity F (fun z => ψ.symm (bendOval d z)) τ =
      bendTurnInv (bendAngle (bendOval d (Circle.exp τ))) v := by
  have h1 := norm_bendOval_lt hd τ
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm (bendOval d (Circle.exp τ)) :=
    (Manifold.isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas (hb.closedBall_subset
      (mem_closedBall_zero_iff.2 (by linarith)))).mdifferentiableAt (by simp)
  rw [← frame_symm_bend hF h1.le, frameVelocity]
  congr 1
  have h3 := mfderiv_comp_apply (g := ψ.symm) (f := fun s : ℝ => bendOval d (Circle.exp s)) τ h2
    hv.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (1 : ℝ)
  refine h3.trans ?_
  rw [hv.hasFDerivAt.hasMFDerivAt.mfderiv]
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) ψ.symm (bendOval d (Circle.exp τ))) (one_smul ℝ v)

/-- The direction from which the rotation of the framing along the oval is read. -/
def ovalTurn (p : Space) : ℂ :=
  ⟨Real.sin (bendAngle p) * √((2 * p 1) ^ 2 + (p 0 ^ 2 - 1) ^ 2),
    (p 0 ^ 2 - 1) * Real.cos (bendAngle p)⟩

/-- The direction from which the twist of the framing along the oval is read. -/
def ovalTwist (p : Space) : ℂ :=
  ⟨2 * p 1 * Real.sin (bendAngle p), 1 - p 0 ^ 2⟩

/-- The angle of the framing of a bend is continuous. -/
theorem continuous_bendAngle : Continuous bendAngle := by
  unfold bendAngle
  exact continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop))

/-- The first direction depends continuously on the point. -/
theorem continuous_ovalTurn : Continuous ovalTurn := by
  have h := continuous_bendAngle
  have h1 : Continuous fun p : Space =>
      (Real.sin (bendAngle p) * √((2 * p 1) ^ 2 + (p 0 ^ 2 - 1) ^ 2),
        (p 0 ^ 2 - 1) * Real.cos (bendAngle p)) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h1

/-- The second direction depends continuously on the point. -/
theorem continuous_ovalTwist : Continuous ovalTwist := by
  have h := continuous_bendAngle
  have h1 : Continuous fun p : Space =>
      (2 * p 1 * Real.sin (bendAngle p), 1 - p 0 ^ 2) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h1

/-- Off the base point the two directions are not opposite to the first axis. -/
theorem mem_slitPlane_oval (hd : d = 1 ∨ d = -1) (hτ : τ ∈ Ioo 0 (2 * π)) :
    ovalTurn (bendOval d (Circle.exp τ)) ∈ Complex.slitPlane ∧
      ovalTwist (bendOval d (Circle.exp τ)) ∈ Complex.slitPlane := by
  obtain ⟨L, v, hL, -, -, -, -, hx⟩ := exists_velocity_bendOval hd τ
  obtain ⟨hs, -, hπ⟩ := bendAngle_bendOval hd τ
  obtain ⟨-, -, h2, h3⟩ := bendOval_coord hd τ
  have h5 : 0 < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
  have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  set p := bendOval d (Circle.exp τ)
  rw [Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff]
  show (0 < Real.sin (bendAngle p) * √((2 * p 1) ^ 2 + (p 0 ^ 2 - 1) ^ 2) ∨
    (p 0 ^ 2 - 1) * Real.cos (bendAngle p) ≠ 0) ∧
      (0 < 2 * p 1 * Real.sin (bendAngle p) ∨ 1 - p 0 ^ 2 ≠ 0)
  rcases eq_or_ne (Real.sin τ) 0 with h0 | h0
  · have hc : Real.cos τ = -1 := by
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
      have hn0 : 0 < n := by
        by_contra! h
        have : (n : ℝ) ≤ 0 := by exact_mod_cast h
        nlinarith [hτ.1, Real.pi_pos]
      have hn2 : n < 2 := by
        by_contra! h
        have : (2 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith [hτ.2, Real.pi_pos]
      obtain rfl : n = 1 := by omega
      rw [← hn]
      simp
    have hy : 0 < p 1 := by
      rw [hc] at h2
      exact pos_of_mul_pos_right (h2.trans (neg_neg 1) ▸ one_pos) h5.le
    rw [hπ hc, Real.sin_pi_div_two]
    exact ⟨.inl (by positivity), .inl (by positivity)⟩
  · have hx0 : p 0 ^ 2 - 1 ≠ 0 := by
      rw [hx]
      exact mul_ne_zero (by positivity) (mul_ne_zero hd0 h0)
    have hx1 : 1 - p 0 ^ 2 ≠ 0 := fun h => hx0 (by linarith)
    refine ⟨?_, .inr hx1⟩
    rcases hs.eq_or_lt with h | h
    · refine .inr (mul_ne_zero hx0 fun hc => ?_)
      have := Real.sin_sq_add_cos_sq (bendAngle p)
      rw [← h, hc] at this
      norm_num at this
    · exact .inl (by positivity)

/-- The angle of rotation along a curve on a surface, from that of a simpler direction. -/
theorem isAngle_turn (hd : d = 1 ∨ d = -1) {s c y e v₀ v₁ r G a : ℝ} (hr : 0 < r) (hG : 0 < G)
    (hG2 : G ^ 2 = (2 * y) ^ 2 + e ^ 2) (hD : 0 < d * (v₁ * e - 2 * y * v₀))
    (ht : e * v₀ + 2 * y * v₁ = 0) (h : IsAngle (s * G) (e * c) a) :
    IsAngle (c * v₁ * (r * G)) (-(r * s * (v₁ * e - 2 * y * v₀))) (a - d / 4) := by
  obtain ⟨h1, h2⟩ := h
  have e1 : Real.cos (2 * π * (a - d / 4)) = d * Real.sin (2 * π * a) := by
    rcases hd with rfl | rfl
    · rw [show 2 * π * (a - 1 / 4) = 2 * π * a - π / 2 by ring, Real.cos_sub_pi_div_two, one_mul]
    · rw [show 2 * π * (a - -1 / 4) = 2 * π * a + π / 2 by ring, Real.cos_add_pi_div_two,
        neg_one_mul]
  have e2 : Real.sin (2 * π * (a - d / 4)) = -(d * Real.cos (2 * π * a)) := by
    rcases hd with rfl | rfl
    · rw [show 2 * π * (a - 1 / 4) = 2 * π * a - π / 2 by ring, Real.sin_sub_pi_div_two, one_mul]
    · rw [show 2 * π * (a - -1 / 4) = 2 * π * a + π / 2 by ring, Real.sin_add_pi_div_two,
        neg_one_mul, neg_neg]
  have e3 : v₁ * G ^ 2 = e * (v₁ * e - 2 * y * v₀) := by
    rw [hG2]
    linear_combination (2 * y) * ht
  rw [IsAngle, e1, e2]
  constructor
  · refine mul_right_cancel₀ hG.ne' ?_
    linear_combination (-(c * r * d * Real.cos (2 * π * a))) * e3 +
      (r * d * (v₁ * e - 2 * y * v₀)) * h1
  · refine pos_of_mul_pos_right (a := G) ?_ hG.le
    have h3 := mul_pos (mul_pos hr hD) h2
    refine lt_of_lt_of_eq h3 ?_
    linear_combination (-(c * r * d * Real.sin (2 * π * a))) * e3

/-- Near its base point the two directions are constant up to positive factors. -/
theorem arg_oval (hd : d = 1 ∨ d = -1) (hτ : 1 / 2 < Real.cos τ) :
    (0 < Real.sin τ → (ovalTurn (bendOval d (Circle.exp τ))).arg = d * (π / 2) ∧
      (ovalTwist (bendOval d (Circle.exp τ))).arg = -(d * (π / 2))) ∧
    (Real.sin τ < 0 → (ovalTurn (bendOval d (Circle.exp τ))).arg = -(d * (π / 2)) ∧
      (ovalTwist (bendOval d (Circle.exp τ))).arg = d * (π / 2)) := by
  obtain ⟨L, v, hL, -, -, -, -, hx⟩ := exists_velocity_bendOval hd τ
  have h0 := (bendAngle_bendOval hd τ).2.1 hτ
  set p := bendOval d (Circle.exp τ)
  have h1 : ovalTurn p = ⟨0, p 0 ^ 2 - 1⟩ := by simp [ovalTurn, h0]
  have h2 : ovalTwist p = ⟨0, -(p 0 ^ 2 - 1)⟩ := by simp [ovalTwist, h0]
  have hp : ∀ t : ℝ, 0 < t → (⟨0, t⟩ : ℂ).arg = π / 2 := fun t ht =>
    Complex.arg_eq_pi_div_two_iff.2 ⟨rfl, ht⟩
  have hn : ∀ t : ℝ, t < 0 → (⟨0, t⟩ : ℂ).arg = -(π / 2) := fun t ht =>
    Complex.arg_eq_neg_pi_div_two_iff.2 ⟨rfl, ht⟩
  rw [h1, h2, hx]
  refine ⟨fun hs => ?_, fun hs => ?_⟩ <;> rcases hd with rfl | rfl
  · have h3 : 0 < 4 / 3 * L * (1 * Real.sin τ) := by positivity
    rw [hp _ h3, hn _ (neg_neg_of_pos h3)]
    simp
  · have h3 : 4 / 3 * L * (-1 * Real.sin τ) < 0 := by
      have : 0 < 4 / 3 * L * Real.sin τ := by positivity
      linarith
    rw [hn _ h3, hp _ (neg_pos.2 h3)]
    simp
  · have h3 : 4 / 3 * L * (1 * Real.sin τ) < 0 := by
      have : 0 < 4 / 3 * L * -Real.sin τ := mul_pos (by positivity) (neg_pos.2 hs)
      linarith
    rw [hn _ h3, hp _ (neg_pos.2 h3)]
    simp
  · have h3 : 0 < 4 / 3 * L * (-1 * Real.sin τ) := mul_pos (by positivity) (by linarith)
    rw [hp _ h3, hn _ (neg_neg_of_pos h3)]
    simp

/-- **The rotation and the twist of the framing of a bend along its first oval.** -/
theorem isCircleRotation_bendOval
    (hF : ∀ y ∈ closedBall (0 : Space) 3, ∀ v : EuclideanSpace ℝ (Fin 3),
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (bendTurn (bendAngle y) v))
    (hb : IsBentSurface h h' ψ) (hd : d = 1 ∨ d = -1) :
    IsCircleRotation F h' (fun z => ψ.symm (bendOval d z)) (-1)
      (fun τ => (ovalTurn (bendOval d (Circle.exp τ))).arg / (2 * π) - d / 4)
      (fun τ => (ovalTwist (bendOval d (Circle.exp τ))).arg / (2 * π) - 1 / 2) (-d / 2)
      (-d / 4 - 1 / 2) := by
  have hc := (contDiff_bendOval hd).continuous
  have hπ := Real.pi_pos
  -- the ends of the interval
  have hr : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 1 / 2 < Real.cos τ ∧ 0 < Real.sin τ := by
    filter_upwards [nhdsWithin_le_nhds (Real.continuous_cos.continuousAt.eventually
      (lt_mem_nhds (show (1 / 2 : ℝ) < Real.cos 0 by rw [Real.cos_zero]; norm_num))),
      Ioo_mem_nhdsGT hπ] with τ h1 h2
    exact ⟨h1, Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2⟩
  have hl : ∀ᶠ τ in 𝓝[<] (2 * π), 1 / 2 < Real.cos τ ∧ Real.sin τ < 0 := by
    filter_upwards [nhdsWithin_le_nhds (Real.continuous_cos.continuousAt.eventually
      (lt_mem_nhds (show (1 / 2 : ℝ) < Real.cos (2 * π) by rw [Real.cos_two_pi]; norm_num))),
      Ioo_mem_nhdsLT (show π < 2 * π by linarith)] with τ h1 h2
    have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π - τ) (by linarith [h2.2]) (by linarith [h2.1])
    rw [Real.sin_two_pi_sub] at this
    exact ⟨h1, by linarith⟩
  have lim : ∀ {l : Filter ℝ} {f : ℝ → ℝ} {a : ℝ}, (∀ᶠ τ in l, f τ = a) → Tendsto f l (𝓝 a) :=
    fun h => tendsto_const_nhds.congr' (h.mono fun _ e => e.symm)
  refine ⟨fun τ => ?_, ?_, ?_, fun τ hτ => ?_, ?_, ?_, ?_, ?_, fun z hz => ?_, ?_⟩
  · exact (Manifold.isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas (hb.closedBall_subset
      (mem_closedBall_zero_iff.2 (by linarith [norm_bendOval_lt hd τ])))).contMDiffAt.comp τ
        (contDiff_bendOval hd).contDiffAt.contMDiffAt
  · exact (isAngleOn_arg (continuous_ovalTurn.comp hc).continuousOn
      fun τ hτ => (mem_slitPlane_oval hd hτ).1).continuousOn.sub continuousOn_const
  · exact (isAngleOn_arg (continuous_ovalTwist.comp hc).continuousOn
      fun τ hτ => (mem_slitPlane_oval hd hτ).2).continuousOn.sub continuousOn_const
  · obtain ⟨L, v, hL, hv, hv0, hv1, hv2, hx⟩ := exists_velocity_bendOval hd τ
    obtain ⟨-, -, hy, hw⟩ := bendOval_coord hd τ
    obtain ⟨r, hr0, hN0, hN1, hN2⟩ := exists_frameGradient_bend hF hb (norm_bendOval_lt hd τ)
      (height_bendOval hd τ)
    obtain ⟨h1, h2⟩ := mem_slitPlane_oval hd hτ
    rw [frameVelocity_bendOval hF hb hd hv]
    set p := bendOval d (Circle.exp τ)
    have h3 := isAngle_arg_div (Complex.slitPlane_ne_zero h1)
    have h4 := isAngle_arg_div (Complex.slitPlane_ne_zero h2)
    rw [hw] at hN0 hN1
    have h32 : √(3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
    have h5 : 0 < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
    have hcs := Real.sin_sq_add_cos_sq τ
    have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
    -- the curve lies in the surface
    have ht : (p 0 ^ 2 - 1) * v 0 + 2 * p 1 * v 1 = 0 := by
      linear_combination v 0 * hx + (4 / 3 * d * Real.sin τ) * hv0 +
        (4 / 3 * Real.sin τ * Real.cos τ) * hd2 + (4 / 3 * √(3 / 2) * v 1) * hy -
          (4 / 3 * Real.cos τ) * hv1 - (4 / 3 * p 1 * v 1) * h32
    have hD : 0 < d * (v 1 * (p 0 ^ 2 - 1) - 2 * p 1 * v 0) := by
      have h6 : 0 < (L * v 1) ^ 2 * (4 / 3) + 2 * p 1 ^ 2 := by
        rcases eq_or_ne (p 1) 0 with h | h
        · have h7 : v 1 ≠ 0 := fun h7 => by
            rw [h, mul_zero] at hy
            rw [h7, mul_zero] at hv1
            rw [← hv1, neg_eq_zero.1 hy.symm] at hcs
            norm_num at hcs
          positivity
        · positivity
      refine pos_of_mul_pos_right (a := L) (lt_of_lt_of_eq (mul_pos h5 h6) ?_) hL.le
      rw [hx]
      linear_combination (4 / 3 * L ^ 2 * v 1) * hv1 + (2 * p 1) * hy + (2 * d * p 1) * hv0 +
        (2 * p 1 * Real.cos τ - 4 / 3 * L ^ 2 * v 1 * Real.sin τ) * hd2
    have hG0 : 0 < (2 * p 1) ^ 2 + (p 0 ^ 2 - 1) ^ 2 := by
      rcases eq_or_ne (p 1) 0 with h | h
      · have h7 : p 0 ^ 2 - 1 ≠ 0 := fun h7 => by
          rw [h, h7, mul_zero, mul_zero] at hD
          norm_num at hD
        positivity
      · positivity
    have hG := Real.sqrt_pos.2 hG0
    have hsum : √(∑ i, frameGradient F h' (ψ.symm p) i ^ 2) =
        r * √((2 * p 1) ^ 2 + (p 0 ^ 2 - 1) ^ 2) := by
      rw [Fin.sum_univ_three, hN0, hN1, hN2, ← Real.sqrt_sq hr0.le, ← Real.sqrt_mul (sq_nonneg r),
        Real.sqrt_sq hr0.le]
      congr 1
      linear_combination (r ^ 2 * (2 * p 1) ^ 2) * Real.sin_sq_add_cos_sq (bendAngle p)
    have h6 := isAngle_turn hd hr0 hG (Real.sq_sqrt hG0.le) hD ht h3
    constructor
    · convert h6 using 1
      · show _ * √(∑ i, frameGradient F h' (ψ.symm p) i ^ 2) = _
        rw [hsum]
        simp [bendTurnInv, hv2]
      · show _ * frameGradient F h' (ψ.symm p) 2 - _ * frameGradient F h' (ψ.symm p) 1 = _
        rw [hN1, hN2]
        simp [bendTurnInv, hv2]
        ring
    · have h7 := isAngle_complex_mul h4 (w := ((-r : ℝ) : ℂ)) (b := -(1 / 2)) (by
        rw [Complex.ofReal_re, Complex.ofReal_im, IsAngle, show 2 * π * -(1 / 2) = -π by ring]
        simpa using hr0)
      convert h7 using 1
      · show frameGradient F h' (ψ.symm p) 1 = _
        rw [hN1, ovalTwist]
        simp
        ring
      · show frameGradient F h' (ψ.symm p) 2 = _
        rw [hN2, ovalTwist]
        simp
        ring
      · exact sub_eq_add_neg _ _
  · refine lim (hr.mono fun τ h => ?_)
    rw [((arg_oval hd h.1).1 h.2).1]
    field_simp
    ring
  · refine lim (hl.mono fun τ h => ?_)
    rw [((arg_oval hd h.1).2 h.2).1]
    field_simp
    ring
  · refine lim (hr.mono fun τ h => ?_)
    rw [((arg_oval hd h.1).1 h.2).2]
    field_simp
    ring
  · refine lim (hl.mono fun τ h => ?_)
    rw [((arg_oval hd h.1).2 h.2).2]
    field_simp
    ring
  · have h1 : ((4 * z : ℤ) : ℝ) = ((-2 : ℤ) : ℝ) - d := by
      push_cast
      linarith
    rcases hd with rfl | rfl
    · have h2 : 4 * z = -2 - 1 := by exact_mod_cast h1
      omega
    · have h2 : 4 * z = -2 + 1 := by
        rw [sub_neg_eq_add] at h1
        exact_mod_cast h1
      omega
  · obtain ⟨L, v, -, -, -, -, -, hx⟩ := exists_velocity_bendOval hd 0
    obtain ⟨-, -, hy, hw⟩ := bendOval_coord hd 0
    obtain ⟨r, hr0, hN0, hN1, hN2⟩ := exists_frameGradient_bend hF hb (norm_bendOval_lt hd 0)
      (height_bendOval hd 0)
    have h0 := (bendAngle_bendOval hd 0).2.1 (by rw [Real.cos_zero]; norm_num)
    rw [Circle.exp_zero] at hx hy hw hN0 hN1 hN2 h0
    rw [h0, hw] at hN0 hN1
    rw [hx] at hN2
    have h5 : 0 < √(3 / 2) := Real.sqrt_pos.2 (by norm_num)
    have h6 : 0 < -bendOval d 1 1 := by
      refine pos_of_mul_pos_right (a := √(3 / 2)) ?_ h5.le
      rw [mul_neg, hy, Real.cos_zero]
      norm_num
    refine ⟨hN1.trans (by simp), hN2.trans (by simp), ?_⟩
    show 0 < -1 * frameGradient F h' (ψ.symm (bendOval d 1)) 0
    rw [hN0, Real.cos_zero]
    nlinarith [mul_pos hr0 h6]

/-- The oval passes through the origin. -/
theorem bendOval_crossing (hd : d = 1 ∨ d = -1) :
    bendOval d (Circle.exp (π + d * (π / 2))) = 0 := by
  have h1 : (0 : Space) ∈ bendMorse.source := by
    rw [bendMorse_source]
    show (-1 : ℝ) < 0
    norm_num
  rw [bendOval_exp, ← bendMorse.left_inv h1, bendMorse_apply]
  congr 1
  have h2 : d * Real.sin (π + d * (π / 2)) = -1 ∧ -Real.cos (π + d * (π / 2)) = 0 := by
    rcases hd with rfl | rfl
    · rw [one_mul, one_mul, add_comm, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two,
        Real.cos_pi_div_two]
      norm_num
    · rw [neg_one_mul, neg_one_mul, ← sub_eq_add_neg, Real.sin_pi_sub, Real.cos_pi_sub,
        Real.sin_pi_div_two, Real.cos_pi_div_two]
      norm_num
  rw [h2.1, h2.2]
  simp [bendLine]

/-- The base point of the oval. -/
theorem bendOval_one (d : ℝ) : bendOval d 1 = !₂[1, -√(2 / 3), 0] := by
  have h1 : (!₂[1, -√(2 / 3), 0] : Space) ∈ bendMorse.source := by
    rw [bendMorse_source]
    show (-1 : ℝ) < 1
    norm_num
  rw [bendOval, ← bendMorse.left_inv h1, bendMorse_apply]
  congr 1
  simp [bendLine]

/-- The two directions at the origin. -/
theorem arg_oval_zero : (ovalTurn 0).arg = -(π / 4) ∧ (ovalTwist 0).arg = π / 2 := by
  have h0 : bendAngle 0 = π / 4 := by
    rw [bendAngle, show (1 + 4 * ((0 : Space) 1 - (0 : Space) 2)) / 2 = 1 / 2 by simp,
      Skein.smoothTransition_half]
    ring
  constructor
  · have h1 : ovalTurn 0 = Real.cos (-(π / 4)) + Real.sin (-(π / 4)) * Complex.I := by
      apply Complex.ext <;> simp [ovalTurn, h0]
    have hπ := Real.pi_pos
    rw [h1, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
  · refine Complex.arg_eq_pi_div_two_iff.2 ⟨?_, ?_⟩ <;> simp [ovalTwist]

/-- **The first oval of a bend is a lower circle** of the bent surface with the total rotation
`-d / 2`. At the crossing with the second oval its rotation is `-d / 4 - 1 / 8` and its twist is
`-1 / 4`. -/
theorem exists_isLowerCircle_bendOval [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hF : IsFraming o F) (hb : IsBentSurface h h' ψ)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 3, ∀ v : EuclideanSpace ℝ (Fin 3),
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (bendTurn (bendAngle y) v))
    (hd : d = 1 ∨ d = -1) :
    ∃ ψ₀ ∈ Ioo (-1 : ℝ) 0, ∃ ϑ η : ℝ → ℝ,
      IsLowerCircle o F h' (fun z => ψ.symm (bendOval d z)) (-d / 2) ϑ η ψ₀ ∧
        ϑ (π + d * (π / 2)) = -d / 4 - 1 / 8 ∧ η (π + d * (π / 2)) = -1 / 4 := by
  have hπ := Real.pi_ne_zero
  refine ⟨-d / 4 - 1 / 2, ?_, _, _, ⟨isCircleRotation_bendOval hFψ hb hd, ?_, ?_⟩, ?_, ?_⟩
  · rcases hd with rfl | rfl <;> norm_num
  · rcases hd with rfl | rfl
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · obtain ⟨χ, hχ, h0⟩ := exists_isBaseChart_bend hF hFψ hb
    exact ⟨χ, hχ, h0.trans (congrArg ψ.symm (bendOval_one d).symm)⟩
  · simp only [bendOval_crossing hd, arg_oval_zero.1]
    field_simp
    ring
  · simp only [bendOval_crossing hd, arg_oval_zero.2]
    field_simp
    ring

end FurtherProofs.KuperbergFramed
