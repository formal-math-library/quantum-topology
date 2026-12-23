/-
Turns of the two coordinate planes of four-space between two radii.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Turns of a coordinate plane between two radii

The plane of the last two coordinates of `ℝ⁴` is turned `m` times as the radius grows from `r` to
`1`.  This keeps the norm, is the identity inside the radius `r` and outside the unit ball, and
turns the vectors orthogonal to the radius as the linear turn does.  The exchange of the two
coordinate planes gives the same for the plane of the first two coordinates.

## Main results

* `Lasagna.TurnedPlane.exists_turn`: the diffeomorphism.
* `Lasagna.TurnedPlane.exists_turn_both`: turns of both planes.
* `Lasagna.TurnedPlane.flatCode`: the code of a vector at a point of one of the planes in the
  other plane.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Metric Set Filter Module

noncomputable section

namespace Lasagna.TurnedPlane

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The orthogonal projection to the plane of the last two coordinates. -/
def lastPart : E4 →L[ℝ] E4 :=
  (EuclideanSpace.proj (2 : Fin 4)).smulRight (EuclideanSpace.single 2 1) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.single 3 1)

/-- The quarter turn of the plane of the last two coordinates, zero on its complement. -/
def lastQuarter : E4 →L[ℝ] E4 :=
  (EuclideanSpace.proj (2 : Fin 4)).smulRight (EuclideanSpace.single 3 1) -
    (EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.single 2 1)

/-- The exchange of the first two and the last two coordinates. -/
def swap : E4 →L[ℝ] E4 :=
  (EuclideanSpace.proj (2 : Fin 4)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.single 1 1) +
    (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single 2 1) +
    (EuclideanSpace.proj (1 : Fin 4)).smulRight (EuclideanSpace.single 3 1)

theorem swap_apply (x : E4) :
    swap x 0 = x 2 ∧ swap x 1 = x 3 ∧ swap x 2 = x 0 ∧ swap x 3 = x 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap]

theorem swap_swap (x : E4) : swap (swap x) = x := by
  obtain ⟨a0, a1, a2, a3⟩ := swap_apply x
  obtain ⟨b0, b1, b2, b3⟩ := swap_apply (swap x)
  ext i
  fin_cases i <;> simp_all

theorem inner_swap (x y : E4) : ⟪swap x, swap y⟫ = ⟪x, y⟫ := by
  obtain ⟨a0, a1, a2, a3⟩ := swap_apply x
  obtain ⟨b0, b1, b2, b3⟩ := swap_apply y
  simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial, a0, a1, a2,
    a3, b0, b1, b2, b3]
  ring

theorem norm_swap (x : E4) : ‖swap x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner x, inner_swap]

/-- The turn of the last two coordinates by the angle `a`. -/
def turn (a : ℝ) (x : E4) : E4 :=
  x + (Real.cos a - 1) • lastPart x + Real.sin a • lastQuarter x

theorem turn_apply (a : ℝ) (x : E4) : turn a x 0 = x 0 ∧ turn a x 1 = x 1 ∧
    turn a x 2 = Real.cos a * x 2 - Real.sin a * x 3 ∧
    turn a x 3 = Real.sin a * x 2 + Real.cos a * x 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [turn, lastPart, lastQuarter] <;> ring

theorem norm_turn (a : ℝ) (x : E4) : ‖turn a x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  obtain ⟨h0, h1, h2, h3⟩ := turn_apply a x
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
    Fin.sum_univ_four, h0, h1, h2, h3]
  linear_combination ((x 2) ^ 2 + (x 3) ^ 2) * Real.sin_sq_add_cos_sq a

theorem turn_turn (a b : ℝ) (x : E4) : turn a (turn b x) = turn (a + b) x := by
  obtain ⟨h0, h1, h2, h3⟩ := turn_apply b x
  obtain ⟨k0, k1, k2, k3⟩ := turn_apply a (turn b x)
  obtain ⟨l0, l1, l2, l3⟩ := turn_apply (a + b) x
  ext i
  fin_cases i
  · simpa [l0, h0] using k0
  · simpa [l1, h1] using k1
  · show turn a (turn b x) 2 = turn (a + b) x 2
    rw [k2, l2, h2, h3, Real.cos_add, Real.sin_add]
    ring
  · show turn a (turn b x) 3 = turn (a + b) x 3
    rw [k3, l3, h2, h3, Real.cos_add, Real.sin_add]
    ring

theorem turn_int (m : ℤ) (x : E4) : turn (2 * Real.pi * m) x = x := by
  rw [turn, show 2 * Real.pi * (m : ℝ) = 0 + m * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simp

theorem turn_zero (x : E4) : turn 0 x = x := by simpa using turn_int 0 x

theorem turn_of_first {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) (a : ℝ) : turn a x = x := by
  simp [turn, lastPart, lastQuarter, h2, h3]

/-- A turn keeps each of the two planes. -/
theorem turn_planes (a : ℝ) (x : E4) :
    ((turn a x 2 = 0 ∧ turn a x 3 = 0) ↔ (x 2 = 0 ∧ x 3 = 0)) ∧
      ((turn a x 0 = 0 ∧ turn a x 1 = 0) ↔ (x 0 = 0 ∧ x 1 = 0)) := by
  obtain ⟨t0, t1, -, -⟩ := turn_apply a x
  refine ⟨⟨fun h => ?_, fun h => by rw [turn_of_first h.1 h.2]; exact h⟩, by rw [t0, t1]⟩
  have e := turn_of_first h.1 h.2 (-a)
  rw [turn_turn, neg_add_cancel, turn_zero] at e
  exact e ▸ h

/-- The angle that goes from `m` full turns on the ball of radius `r` to none outside the unit
ball. -/
def angle (r : ℝ) (m : ℤ) (x : E4) : ℝ :=
  2 * Real.pi * m * Real.smoothTransition ((1 - ‖x‖) / (1 - r))

theorem angle_eq_of_norm_eq {r : ℝ} {m : ℤ} {x y : E4} (h : ‖x‖ = ‖y‖) :
    angle r m x = angle r m y := by
  rw [angle, angle, h]

theorem angle_of_le {r : ℝ} (h1 : r < 1) (m : ℤ) {x : E4} (hx : ‖x‖ ≤ r) :
    angle r m x = 2 * Real.pi * m := by
  rw [angle, Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h1)).2
      (sub_le_sub (by norm_num) hx)),
    mul_one]

theorem angle_of_one_le {r : ℝ} (h1 : r < 1) (m : ℤ) {x : E4} (hx : 1 ≤ ‖x‖) :
    angle r m x = 0 := by
  rw [angle, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 h1.le)), mul_zero]

theorem contDiff_angle {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (m : ℤ) :
    ContDiff ℝ ∞ (angle r m) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := 2 * Real.pi * (m : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E4) h0] with y hy
    exact angle_of_le h1 m (mem_ball_zero_iff.1 hy).le
  · exact contDiffAt_const.mul (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.sub (contDiffAt_norm ℝ hx)).div_const _))

/-- The angle does not change to first order orthogonally to the radius. -/
theorem fderiv_angle_of_orthogonal (r : ℝ) (m : ℤ) {x u : E4} (hx : x ≠ 0) (hu : ⟪x, u⟫ = 0) :
    fderiv ℝ (angle r m) x u = 0 := by
  have hn : HasFDerivAt (fun y : E4 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
    field_simp
  have hφ : DifferentiableAt ℝ
      (fun t => 2 * Real.pi * m * Real.smoothTransition ((1 - t) / (1 - r))) ‖x‖ :=
    (differentiableAt_const _).mul
      ((Real.smoothTransition.contDiff (n := 1).differentiable (by simp) _).comp _
        ((differentiableAt_id.const_sub 1).div_const _))
  rw [show angle r m = (fun t => 2 * Real.pi * m * Real.smoothTransition ((1 - t) / (1 - r))) ∘
    fun y => ‖y‖ from rfl, (hφ.hasFDerivAt.comp x hn).fderiv]
  simp [hu]

theorem contDiff_turn {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (m : ℤ) :
    ContDiff ℝ ∞ fun x => turn (angle r m x) x :=
  (contDiff_id.add (((Real.contDiff_cos.comp (contDiff_angle h0 h1 m)).sub contDiff_const).smul
    lastPart.contDiff)).add
      ((Real.contDiff_sin.comp (contDiff_angle h0 h1 m)).smul lastQuarter.contDiff)

/-- A diffeomorphism which is the identity near a point preserves the orientation. -/
theorem preserves_of_eventuallyEq (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) {a : E4} (he : ⇑f =ᶠ[𝓝 a] id) :
    (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f := by
  have hne : ∀ x, (fderiv ℝ f x).det ≠ 0 := fun x => by
    let A : E4 ≃ₗ[ℝ] E4 := (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
    have e : ((fderiv ℝ f x : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) = A := LinearMap.ext fun u => by
      show fderiv ℝ f x u = mfderiv (𝓡 4) (𝓡 4) f x u
      rw [mfderiv_eq_fderiv]
      rfl
    show LinearMap.det _ ≠ 0
    rw [e]
    exact (LinearEquiv.isUnit_det' A).ne_zero
  have hd0 : (fderiv ℝ f a).det = 1 := by
    rw [he.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  have hc : Continuous fun y => (fderiv ℝ f y).det :=
    ContinuousLinearMap.continuous_det.comp
      ((contMDiff_iff_contDiff.1 f.contMDiff).continuous_fderiv (by simp))
  intro x
  suffices hx : 0 < (fderiv ℝ f x).det by
    rw [Manifold.Orientation.euclidean]
    exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hx
  by_contra hx
  obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ a)
    hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [hd0]; exact zero_le_one⟩)
  exact hne y hy

/-- **The turn of the complementary plane**, `m` times between the radii `r` and `1`. -/
theorem exists_turn {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (m : ℤ) :
    ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      (∀ x, f x = turn (angle r m x) x) ∧ (∀ x, ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → f x = x) ∧
      (∀ x : E4, x 2 = 0 → x 3 = 0 → ∀ u, fderiv ℝ f x u = turn (angle r m x) u) ∧
      ∀ x u : E4, x ≠ 0 → ⟪x, u⟫ = 0 → fderiv ℝ f x u = turn (angle r m x) u := by
  let F : E4 → E4 := fun x => turn (angle r m x) x
  let G : E4 → E4 := fun x => turn (angle r (-m) x) x
  have hneg : ∀ x, angle r (-m) x = -angle r m x := fun x => by
    simp [angle]
  obtain ⟨f, hf⟩ : ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, ⇑f = F :=
    ⟨{ toFun := F
       invFun := G
       left_inv := fun x => by
         show turn (angle r (-m) (turn (angle r m x) x)) (turn (angle r m x) x) = x
         rw [angle_eq_of_norm_eq (norm_turn _ x), turn_turn, hneg, neg_add_cancel, turn_zero]
       right_inv := fun x => by
         show turn (angle r m (turn (angle r (-m) x) x)) (turn (angle r (-m) x) x) = x
         rw [angle_eq_of_norm_eq (norm_turn _ x), turn_turn, hneg, add_neg_cancel, turn_zero]
       contMDiff_toFun := (contDiff_turn h0 h1 m).contMDiff
       contMDiff_invFun := (contDiff_turn h0 h1 (-m)).contMDiff }, rfl⟩
  have hfix : ∀ x, ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → f x = x := by
    rw [hf]
    rintro x (h | h)
    · simp only [F, angle_of_le h1 m h, turn_int]
    · simp only [F, angle_of_one_le h1 m h, turn_zero]
  have hderiv : ∀ x u : E4, fderiv ℝ f x u = turn (angle r m x) u +
      fderiv ℝ (angle r m) x u •
        ((-Real.sin (angle r m x)) • lastPart x + Real.cos (angle r m x) • lastQuarter x) := by
    intro x u
    have ha := ((contDiff_angle h0 h1 m).differentiable (by simp) x).hasFDerivAt
    have hd := ((hasFDerivAt_id x).add (((ha.cos).sub_const 1).smul lastPart.hasFDerivAt)).add
      (ha.sin.smul lastQuarter.hasFDerivAt)
    rw [hf, show F = fun y => y + (Real.cos (angle r m y) - 1) • lastPart y +
      Real.sin (angle r m y) • lastQuarter y from rfl]
    refine (DFunLike.congr_fun hd.fderiv u).trans ?_
    simp [turn]
    module
  refine ⟨f, ?_, fun x => by rw [hf], hfix, fun x hx2 hx3 u => ?_, fun x u hx hu => ?_⟩
  · refine preserves_of_eventuallyEq f (a := 0) ?_
    filter_upwards [ball_mem_nhds (0 : E4) h0] with y hy
    exact hfix y (.inl (mem_ball_zero_iff.1 hy).le)
  · simp [hderiv, lastPart, lastQuarter, hx2, hx3]
  · simp [hderiv, fderiv_angle_of_orthogonal r m hx hu]

/-- **Turns of both planes between two radii.**  At the points of either plane the map only moves
them along that plane, and it turns the other plane. -/
theorem exists_turn_both {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (m k : ℤ) :
    ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      (∀ x, ‖f x‖ = ‖x‖) ∧ (∀ x, ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → f x = x) ∧
      (∀ x, ((f x 2 = 0 ∧ f x 3 = 0) ↔ (x 2 = 0 ∧ x 3 = 0)) ∧
        ((f x 0 = 0 ∧ f x 1 = 0) ↔ (x 0 = 0 ∧ x 1 = 0))) ∧
      (∀ x u : E4, x 2 = 0 → x 3 = 0 → u 0 = 0 → u 1 = 0 → x ≠ 0 →
        fderiv ℝ f x u = turn (angle r m x) u) ∧
      ∀ x u : E4, x 0 = 0 → x 1 = 0 → u 2 = 0 → u 3 = 0 → x ≠ 0 →
        fderiv ℝ f x u = swap (turn (angle r k x) (swap u)) := by
  obtain ⟨F, hFo, hF, hFfix, hFd, hFperp⟩ := exists_turn h0 h1 m
  obtain ⟨G, hGo, hG, hGfix, hGd, hGperp⟩ := exists_turn h0 h1 k
  let W : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := swap
      invFun := swap
      left_inv := swap_swap
      right_inv := swap_swap
      contMDiff_toFun := swap.contDiff.contMDiff
      contMDiff_invFun := swap.contDiff.contMDiff }
  have hdiff : ∀ (h : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) x, DifferentiableAt ℝ h x := fun h x =>
    mdifferentiableAt_iff_differentiableAt.1 (h.mdifferentiable (by simp) x)
  let H := (W.trans G).trans W
  have hHd : ∀ x u, fderiv ℝ H x u = swap (fderiv ℝ G (swap x) (swap u)) := fun x u => by
    show fderiv ℝ (⇑swap ∘ ⇑G ∘ ⇑swap) x u = _
    rw [(swap.hasFDerivAt.comp x ((hdiff G _).hasFDerivAt.comp x swap.hasFDerivAt)).fderiv]
    rfl
  have hH : ∀ x, H x = swap (turn (angle r k x) (swap x)) := fun x => by
    show swap (G (swap x)) = _
    rw [hG, angle_eq_of_norm_eq (norm_swap x)]
  have hHfix : ∀ x, ‖x‖ ≤ r ∨ 1 ≤ ‖x‖ → H x = x := fun x hx => by
    show swap (G (swap x)) = x
    rw [hGfix _ (by rwa [norm_swap]), swap_swap]
  have hHo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) H := by
    refine preserves_of_eventuallyEq H (a := 0) ?_
    filter_upwards [ball_mem_nhds (0 : E4) h0] with y hy
    exact hHfix y (.inl (mem_ball_zero_iff.1 hy).le)
  have hnH : ∀ x, ‖H x‖ = ‖x‖ := fun x => by rw [hH, norm_swap, norm_turn, norm_swap]
  have hnF : ∀ x, ‖F x‖ = ‖x‖ := fun x => by rw [hF, norm_turn]
  have hd : ∀ x u, fderiv ℝ (F.trans H) x u = fderiv ℝ H (F x) (fderiv ℝ F x u) := fun x u => by
    show fderiv ℝ (⇑H ∘ ⇑F) x u = _
    rw [((hdiff H _).hasFDerivAt.comp x (hdiff F x).hasFDerivAt).fderiv]
    rfl
  refine ⟨F.trans H, fun x => (hHo (F x)).comp (hFo x) (H.mdifferentiable (by simp) _)
      (F.mdifferentiable (by simp) _), fun x => (hnH _).trans (hnF x),
    fun x hx => by
      show H (F x) = x
      rw [hFfix x hx, hHfix x hx], fun x => ?_, fun x u h2 h3 u0 u1 hx => ?_,
    fun x u h0' h1' u2 u3 hx => ?_⟩
  · show ((H (F x) 2 = 0 ∧ H (F x) 3 = 0) ↔ _) ∧ ((H (F x) 0 = 0 ∧ H (F x) 1 = 0) ↔ _)
    rw [hH]
    obtain ⟨a0, a1, a2, a3⟩ := swap_apply (turn (angle r k (F x)) (swap (F x)))
    obtain ⟨s0, s1, s2, s3⟩ := swap_apply (F x)
    have hG' := turn_planes (angle r k (F x)) (swap (F x))
    have hF' := turn_planes (angle r m x) x
    rw [a0, a1, a2, a3, hG'.1, hG'.2, s0, s1, s2, s3, hF]
    exact hF'
  · have hFx : F x = x := by rw [hF, turn_of_first h2 h3]
    rw [hd, hFx, hFd x h2 h3 u, hHd]
    set w := turn (angle r m x) u
    obtain ⟨w0, w1, -, -⟩ := turn_apply (angle r m x) u
    obtain ⟨-, -, s2, s3⟩ := swap_apply w
    have hperp : ⟪swap x, swap w⟫ = 0 := by
      rw [inner_swap]
      simp [PiLp.inner_apply, Fin.sum_univ_four, h2, h3, w, w0, w1, u0, u1]
    have hne : swap x ≠ 0 := fun e => hx (by rw [← swap_swap x, e, map_zero])
    rw [hGperp _ _ hne hperp, turn_of_first (s2.trans (w0.trans u0)) (s3.trans (w1.trans u1)),
      swap_swap]
  · have hperp : ⟪x, u⟫ = 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_four, h0', h1', u2, u3]
    rw [hd, hFperp x u hx hperp, turn_of_first u2 u3, hHd]
    obtain ⟨y0, y1, -, -⟩ := turn_apply (angle r m x) x
    obtain ⟨-, -, s2, s3⟩ := swap_apply (F x)
    have hy : (F x) 0 = 0 ∧ (F x) 1 = 0 := by
      rw [hF]
      exact ⟨y0.trans h0', y1.trans h1'⟩
    rw [hGd _ (s2.trans hy.1) (s3.trans hy.2),
      angle_eq_of_norm_eq ((norm_swap _).trans (hnF x))]

/-- The code of a vector in the complementary plane. -/
def code (v : E4) : ℂ := ⟨v 2, v 3⟩

/-- The vector of the complementary plane with the code `z`. -/
def decode (z : ℂ) : E4 := z.re • EuclideanSpace.single 2 1 + z.im • EuclideanSpace.single 3 1

/-- The code, at a point of one of the coordinate planes, of a vector: its part in the other
plane. -/
def flatCode (x v : E4) : ℂ :=
  open scoped Classical in if x 2 = 0 ∧ x 3 = 0 then code v else code (swap v)

/-- The vector of the other plane at a point of one of the coordinate planes, with a code. -/
def flatDecode (x : E4) (z : ℂ) : E4 :=
  open scoped Classical in if x 2 = 0 ∧ x 3 = 0 then decode z else swap (decode z)

theorem code_decode (z : ℂ) : code (decode z) = z := by
  apply Complex.ext <;> simp [code, decode]

theorem code_add (v w : E4) : code (v + w) = code v + code w := by
  apply Complex.ext <;> simp [code]

theorem code_turn (a : ℝ) (v : E4) : code (turn a v) = code v * Complex.exp (a * Complex.I) := by
  obtain ⟨-, -, h2, h3⟩ := turn_apply a v
  apply Complex.ext <;>
    simp [code, h2, h3, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;> ring

theorem flatCode_flatDecode (x : E4) (z : ℂ) : flatCode x (flatDecode x z) = z := by
  by_cases h : x 2 = 0 ∧ x 3 = 0 <;> simp [flatCode, flatDecode, h, swap_swap, code_decode]

theorem flatCode_add (x v w : E4) : flatCode x (v + w) = flatCode x v + flatCode x w := by
  by_cases h : x 2 = 0 ∧ x 3 = 0 <;> simp [flatCode, h, map_add, code_add]

theorem flatCode_sub_flatDecode (x v : E4) (z : ℂ) :
    flatCode x (v - flatDecode x (flatCode x v) + flatDecode x z) = z := by
  have h := flatCode_add x (v - flatDecode x (flatCode x v)) (flatDecode x (flatCode x v))
  rw [sub_add_cancel, flatCode_flatDecode, right_eq_add] at h
  rw [flatCode_add, h, flatCode_flatDecode, zero_add]

theorem continuous_code : Continuous code := by
  have e : code = fun v => ((v 2 : ℝ) : ℂ) + ((v 3 : ℝ) : ℂ) * Complex.I :=
    funext fun v => by apply Complex.ext <;> simp [code]
  rw [e]
  fun_prop

theorem continuous_decode : Continuous decode :=
  (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)

end Lasagna.TurnedPlane

end
