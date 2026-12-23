import Canon.Bridge.Proofs.Knot.LongKnot.Closure
import Canon.Lemmas.Links3.Proofs.Knot.LinkBasic
import Canon.Lemmas.Links3.Proofs.Knot.LongKnotIsotopy
import Canon.Published3.Knot.LongKnotClosure

/-!
# Closures of long knots, and isotopy inside a ball

The proofs close a long knot `ℓ` of `ℝ³` off the origin by an inversion: the closed curve
`Canon.Tie.closureFun ℓ`, of period one, passes through the origin instead of infinity. In the
3-sphere the inversion is a half turn, which exchanges the origin and the point at infinity, so
this is the official closure `Published3.LongKnot.closure`, turned by a half turn and run through
with another parameter.

## Main results

* `isLongIsotopicWithin_iff`: isotopy of long knots inside a ball.
* `stereoInv_closureFun`: the two closed curves of a long knot, point by point.
* `exists_link_isotopicB_closure`: the closed curve of the proofs is a knot, and in the 3-sphere it
  is isotopic to the closure of the long knot.
-/

noncomputable section

open Function Knot Metric Real Set
open scoped ContDiff Manifold Topology

namespace Published3.Links.LongKnotClosure

/-- **Isotopy of long knots inside a ball.** The curves that the proofs call isotopic inside a ball
are those of long knots that are isotopic inside the ball. -/
theorem isLongIsotopicWithin_iff {R : ℝ} {l l' : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.Tie.IsLongIsotopicWithin R l l' ↔ 0 < R ∧ ∃ J J' : Knot.LongKnot,
      J.toFun = l ∧ J'.toFun = l' ∧ LongKnot.IsotopicWithin R J J' := by
  constructor
  · rintro ⟨L, hL, h, rfl, rfl⟩
    have hline (u t : ℝ) (ht : R ≤ |t|) : L u t = Knot.LongKnot.line t := by
      rw [(h u).eq_axis t ht, LongKnotIsotopy.line_eq_axis]
    let F (u : ℝ) : Knot.LongKnot :=
      ⟨L u, (h u).smooth, (h u).deriv_ne_zero, (h u).injective, R, hline u⟩
    exact ⟨(h 0).radius_pos, F 0, F 1, rfl, rfl, F, hL, hline, fun u => (h u).norm_lt, rfl, rfl⟩
  · rintro ⟨hR, J, J', rfl, rfl, F, hF, hline, hlt, rfl, rfl⟩
    exact ⟨fun u => F u, hF, fun u => ⟨(F u).contDiff', (F u).deriv_ne_zero', (F u).injective', hR,
      fun t ht => (hline u t ht).trans (congrFun LongKnotIsotopy.line_eq_axis t), hlt u⟩, rfl, rfl⟩

/-- The rotation of `ℝ⁴` in the plane of the first and the last coordinate. -/
def rotate (s : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos s * y 0 - sin s * y 3, y 1, y 2, sin s * y 0 + cos s * y 3]

/-- A rotation keeps the norm. -/
theorem norm_rotate (s : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ‖rotate s y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_four, norm_sq_eq_sum_four]
  simp only [rotate, PiLp.toLp_apply]
  simp
  linear_combination (y 0 ^ 2 + y 3 ^ 2) * sin_sq_add_cos_sq s

/-- In the 3-sphere the inversion of space is a half turn. -/
theorem stereoInv_inversion {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    (stereoInv (Canon.Tie.inversion x) : EuclideanSpace ℝ (Fin 4)) = rotate π (stereoInv x) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [stereoInv_apply, stereoInv_apply, Canon.Tie.norm_inversion, Canon.Tie.inversion, rotate]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The angle of the official closure that belongs to the time `t` of the closed curve of the
proofs. -/
def angle (t : ℝ) : ℝ :=
  2 * π * ⌊t⌋ +
    if Int.fract t = 0 then -π else 2 * arctan (invFun Canon.Tie.turn (Int.fract t))

/-- **Closed curves of a long knot.** For a long knot `J` off the origin, the closed curve of the
proofs, seen in the 3-sphere, is the closure of `J` after a half turn of the sphere. -/
theorem stereoInv_closureFun (J : Knot.LongKnot) (h0 : ∀ s, J s ≠ 0) (t : ℝ) :
    (stereoInv (Canon.Tie.closureFun J t) : EuclideanSpace ℝ (Fin 4)) =
      rotate π (LongKnot.closure J 0 (angle t)) := by
  change _ = rotate π (LongKnot.closedCurve J (angle t))
  rw [Canon.Tie.closureFun, angle, LongKnot.closedCurve]
  have e (a : ℝ) : (2 * π * ⌊t⌋ + a) / 2 = a / 2 + ⌊t⌋ * π := by ring
  by_cases ht : Int.fract t = 0
  · rw [if_pos ht, if_pos ht, e, cos_add_int_mul_pi, neg_div, cos_neg, cos_pi_div_two, mul_zero,
      if_pos rfl, stereoInv_zero]
    ext i
    fin_cases i <;> simp [rotate]
  · rw [if_neg ht, if_neg ht, e, mul_div_cancel_left₀ _ two_ne_zero, cos_add_int_mul_pi,
      if_neg (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (cos_arctan_pos _).ne'),
      tan_add_int_mul_pi, tan_arctan, stereoInv_inversion (h0 _)]

/-- A full period of the closed curve is a full turn. -/
theorem angle_add_int (t : ℝ) (k : ℤ) : angle (t + k) = angle t + k * (2 * π) := by
  rw [angle, angle, Int.fract_add_intCast, Int.floor_add_intCast]
  push_cast
  ring

/-- The angle near an integer. -/
theorem angle_eq {t : ℝ} {k : ℤ} (h : |t - k| < 1 / 4) :
    angle t = 2 * π * k - π + 2 * arctan (t - k) := by
  have hd := Canon.Tie.isTurn_turn.deriv_pos
  rcases lt_trichotomy t k with hlt | rfl | hgt
  · have hy : 0 < (k : ℝ) - t := sub_pos.2 hlt
    rw [abs_of_neg (by linarith), neg_sub] at h
    have hfl : ⌊t⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr : Int.fract t = 1 - (k - t) := by rw [← Int.self_sub_floor, hfl]; push_cast; ring
    have hx : 4 ≤ ((k : ℝ) - t)⁻¹ := (le_inv_comm₀ (by norm_num) hy).2 (by linarith)
    have hturn : Canon.Tie.turn ((k : ℝ) - t)⁻¹ = 1 - (k - t) := by
      rw [Canon.Tie.isTurn_turn.eq_right _ hx, inv_inv]
    rw [angle, hfr, if_neg (by linarith), ← hturn, MonotoneInterpolation.invFun_apply hd, hfl,
      arctan_inv_of_pos hy, ← neg_sub t (k : ℝ), arctan_neg]
    push_cast
    ring
  · simp [angle]
    ring
  · have hy : 0 < t - (k : ℝ) := sub_pos.2 hgt
    rw [abs_of_pos hy] at h
    have hfl : ⌊t⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    have hfr : Int.fract t = t - k := by rw [← Int.self_sub_floor, hfl]
    have hx : 4 ≤ (t - (k : ℝ))⁻¹ := (le_inv_comm₀ (by norm_num) hy).2 (by linarith)
    have hturn : Canon.Tie.turn (-(t - (k : ℝ))⁻¹) = t - k := by
      rw [Canon.Tie.isTurn_turn.eq_left _ (neg_le_neg hx), inv_neg, inv_inv, neg_neg]
    rw [angle, hfr, if_neg hy.ne', ← hturn, MonotoneInterpolation.invFun_apply hd, hfl, arctan_neg,
      arctan_inv_of_pos hy, hturn]
    ring

/-- Near an integer the angle is that of a great circle. -/
theorem angle_eventuallyEq {t : ℝ} (ht : Int.fract t = 0) :
    angle =ᶠ[𝓝 t] fun y => 2 * π * ⌊t⌋ - π + 2 * arctan (y - ⌊t⌋) := by
  have : |t - ⌊t⌋| < 1 / 4 := by rw [Int.self_sub_floor, ht, abs_zero]; norm_num
  filter_upwards [(isOpen_lt (f := fun y : ℝ => |y - ⌊t⌋|) (by fun_prop)
    continuous_const).mem_nhds this] with y hy using angle_eq hy

/-- Between two integers the angle is that of the parameter of the long knot. -/
theorem angle_eventuallyEq' {t : ℝ} (ht : Int.fract t ≠ 0) :
    angle =ᶠ[𝓝 t] fun y => 2 * π * ⌊t⌋ + 2 * arctan (invFun Canon.Tie.turn (y - ⌊t⌋)) := by
  have h1 := (Int.fract_nonneg t).lt_of_ne' ht
  filter_upwards [Ioo_mem_nhds (show (⌊t⌋ : ℝ) < t by linarith [Int.self_sub_floor t])
    (Int.lt_floor_add_one t)] with y hy
  have hfl : ⌊y⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
  have hfr : Int.fract y = y - ⌊t⌋ := by rw [← Int.self_sub_floor, hfl]
  rw [angle, hfl, hfr, if_neg (by linarith [hy.1])]

/-- The fractional part of a number that is not an integer is a value of the turn. -/
theorem fract_mem_range {t : ℝ} (ht : Int.fract t ≠ 0) : Int.fract t ∈ range Canon.Tie.turn :=
  Canon.Tie.mem_range_turn ⟨(Int.fract_nonneg t).lt_of_ne' ht, Int.fract_lt_one t⟩

/-- The angle depends smoothly on the time. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle := contDiff_iff_contDiffAt.2 fun t => by
  by_cases ht : Int.fract t = 0
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (angle_eventuallyEq ht)
    exact (contDiff_const.add (contDiff_const.mul
      (contDiff_arctan.comp (contDiff_id.sub contDiff_const)))).contDiffAt
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (angle_eventuallyEq' ht)
    refine contDiffAt_const.add (contDiffAt_const.mul (contDiff_arctan.contDiffAt.comp t ?_))
    exact ContDiffAt.comp (g := invFun Canon.Tie.turn) (f := fun y : ℝ => y - ⌊t⌋) t
      (MonotoneInterpolation.contDiffAt_invFun Canon.Tie.contDiff_turn
        Canon.Tie.isTurn_turn.deriv_pos (fract_mem_range ht))
      (contDiffAt_id.sub contDiffAt_const)

/-- The angle increases with the time. -/
theorem deriv_angle_pos (t : ℝ) : 0 < deriv angle t := by
  by_cases ht : Int.fract t = 0
  · rw [(angle_eventuallyEq ht).deriv_eq,
      ((((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ)).arctan.const_mul 2).const_add _).deriv]
    positivity
  · have hd := Canon.Tie.isTurn_turn.deriv_pos
    have h := MonotoneInterpolation.hasDerivAt_invFun Canon.Tie.contDiff_turn hd
      (invFun Canon.Tie.turn (Int.fract t))
    rw [MonotoneInterpolation.apply_invFun (fract_mem_range ht)] at h
    have h' : HasDerivAt (fun y => invFun Canon.Tie.turn (y - ⌊t⌋)) _ t := h.comp_sub_const t _
    rw [(angle_eventuallyEq' ht).deriv_eq, ((h'.arctan.const_mul 2).const_add _).deriv]
    have := hd (invFun Canon.Tie.turn (Int.fract t))
    positivity

/-- The rotations are inverse to one another. -/
theorem rotate_neg_rotate (s : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    rotate (-s) (rotate s y) = y := by
  ext i
  fin_cases i <;> simp [rotate]
  · linear_combination y 0 * sin_sq_add_cos_sq s
  · linear_combination y 3 * sin_sq_add_cos_sq s

/-- The rotations depend smoothly on the angle and move the points smoothly. -/
theorem contDiff_rotate :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => rotate p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [rotate] <;> fun_prop

/-- The angle at the time `θ / (2 π)` on the way to the angle `θ` itself. -/
def blend (u θ : ℝ) : ℝ :=
  (1 - smoothTransition u) * angle (θ / (2 * π)) + smoothTransition u * θ

/-- The angles depend smoothly on both parameters. -/
theorem contDiff_blend : ContDiff ℝ ∞ fun p : ℝ × ℝ => blend p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => angle (p.2 / (2 * π)) :=
    contDiff_angle.comp (contDiff_snd.div_const _)
  exact ((contDiff_const.sub h1).mul h2).add (h1.mul contDiff_snd)

/-- Each of the angles increases. -/
theorem deriv_blend_pos (u θ : ℝ) : 0 < deriv (blend u) θ := by
  have h : HasDerivAt (fun θ => angle (θ / (2 * π)))
      (deriv angle (θ / (2 * π)) * (1 / (2 * π))) θ :=
    HasDerivAt.comp θ (h₂ := angle) (contDiff_angle.differentiable (by simp) _).hasDerivAt
      ((hasDerivAt_id θ).div_const _)
  have h' : HasDerivAt (blend u) _ θ :=
    (h.const_mul (1 - smoothTransition u)).add ((hasDerivAt_id' θ).const_mul (smoothTransition u))
  rw [h'.deriv, mul_one]
  have h0 := smoothTransition.nonneg u
  have h1 := smoothTransition.le_one u
  have h2 : 0 < deriv angle (θ / (2 * π)) * (1 / (2 * π)) :=
    mul_pos (deriv_angle_pos _) (by positivity)
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) h2.le]

/-- Each of the angles turns by `2 π` in a full period. -/
theorem blend_add_int_mul (u θ : ℝ) (k : ℤ) :
    blend u (θ + k * (2 * π)) = blend u θ + k * (2 * π) := by
  rw [blend, blend, add_div, mul_div_cancel_right₀ _ two_pi_pos.ne', angle_add_int]
  ring

/-- The curves between the closed curve of the proofs and the closure. -/
def betweenCurve (J : Knot.LongKnot) (u θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  rotate (π * (1 - smoothTransition u)) (LongKnot.closedCurve J (blend u θ))

/-- These curves depend smoothly on both parameters. -/
theorem contDiff_betweenCurve (J : Knot.LongKnot) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => betweenCurve J p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => π * (1 - smoothTransition p.1) :=
    contDiff_const.mul (contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => LongKnot.closedCurve J (blend p.1 p.2) :=
    (LongKnot.contDiff_closedCurve J).comp contDiff_blend
  simpa only [betweenCurve, comp_def] using contDiff_rotate.comp (h1.prodMk h2)

/-- These curves lie on the unit sphere. -/
theorem betweenCurve_mem (J : Knot.LongKnot) (u θ : ℝ) :
    betweenCurve J u θ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, betweenCurve, norm_rotate, ← mem_sphere_zero_iff_norm]
  exact LongKnot.closedCurve_mem_sphere J _

/-- The velocity of these curves vanishes nowhere. -/
theorem deriv_betweenCurve_ne_zero (J : Knot.LongKnot) (u θ : ℝ) :
    deriv (betweenCurve J u) θ ≠ 0 := by
  have hr (s : ℝ) : Differentiable ℝ (rotate s) :=
    (contDiff_rotate.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hb : DifferentiableAt ℝ (blend u) θ :=
    differentiableAt_of_deriv_ne_zero (deriv_blend_pos u θ).ne'
  have hc := ((LongKnot.contDiff_closedCurve J).differentiable (by simp) (blend u θ)).hasDerivAt
  have h := hc.scomp θ hb.hasDerivAt
  refine Canon.Tie.deriv_comp_ne_zero (f := LongKnot.closedCurve J ∘ blend u)
    (h := rotate (-(π * (1 - smoothTransition u)))) h.differentiableAt (hr _ _) (hr _ _)
    (.of_forall fun s => rotate_neg_rotate _ _) ?_
  rw [h.deriv]
  exact smul_ne_zero (deriv_blend_pos u θ).ne' (LongKnot.deriv_closedCurve_ne_zero J _)

/-- The knots between the closed curve of the proofs and the closure. -/
def between (J : Knot.LongKnot) (u : ℝ) : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Link.ofSphereCurve (fun _ => betweenCurve J u)
    (fun _ => by
      have h : ContDiff ℝ ∞ fun θ : ℝ => (u, θ) := contDiff_const.prodMk contDiff_id
      simpa only [comp_def] using (contDiff_betweenCurve J).comp h)
    (fun _ => betweenCurve_mem J u)
    (fun _ θ => by
      have h := blend_add_int_mul u θ 1
      rw [Int.cast_one, one_mul] at h
      rw [betweenCurve, h, LongKnot.periodic_closedCurve J, betweenCurve])
    (fun _ => deriv_betweenCurve_ne_zero J u)
    (fun i j s t h => ⟨Subsingleton.elim i j, by
      obtain ⟨k, hk⟩ := LongKnot.closedCurve_injective J
        (LeftInverse.injective (rotate_neg_rotate _) h)
      refine ⟨k, ?_⟩
      have h1 : blend u s = blend u (t + k * (2 * π)) := by rw [blend_add_int_mul]; linarith
      linarith [(strictMono_of_deriv_pos (deriv_blend_pos u)).injective h1]⟩)

/-- A knot of space that runs along the closed curve of the proofs is isotopic, in the 3-sphere, to
the closure of the long knot. -/
theorem isotopicB_closure {J : Knot.LongKnot} (h0 : ∀ s, J s ≠ 0)
    {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hM : ∀ t, M 0 (2 * π * t) = Canon.Tie.closureFun J t) :
    M.toSphere.IsotopicB (LongKnot.closure J) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨between J, fun _ => Manifold.contMDiff_sphere_prod_of_contDiff (contDiff_betweenCurve J)
    fun p => betweenCurve_mem J p.1 p.2, Link.ext fun i θ => Subtype.ext ?_,
    Link.ext fun i θ => Subtype.ext ?_⟩
  · change betweenCurve J 0 θ = stereoInv (M i θ)
    have h := stereoInv_closureFun J h0 (θ / (2 * π))
    rw [← hM, mul_div_cancel₀ _ two_pi_pos.ne', Subsingleton.elim 0 i] at h
    rw [h, betweenCurve, blend]
    simp
    rfl
  · change betweenCurve J 1 θ = LongKnot.closedCurve J θ
    ext i
    fin_cases i <;> simp [betweenCurve, blend, rotate]

/-- **Closures of long knots.** For a long knot off the origin the closed curve of the proofs is a
knot, and in the 3-sphere this knot is isotopic to the closure of the long knot. -/
theorem exists_link_isotopicB_closure (J : Knot.LongKnot) (h0 : ∀ s, J s ≠ 0) :
    ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, M 0 (2 * π * t) = Canon.Tie.closureFun J t) ∧
        M.toSphere.IsotopicB (LongKnot.closure J) := by
  obtain ⟨R, hR, -⟩ := Canon.Tie.IsLongIsotopic.exists_isLongKnot
    ((LongKnotIsotopy.isotopic_iff_isLongIsotopic J J).1 ⟨fun _ => J, J.contDiff'.comp contDiff_snd,
      J.eq_line'.imp fun _ h _ => h, rfl, rfl⟩)
  obtain ⟨N, W, hN, hJ⟩ := Canon.Tie.exists_closure hR h0
  obtain ⟨M, rfl⟩ := LinkBasic.knot_agreement.1.2 N
  have hM (t : ℝ) : M 0 (2 * π * t) = Canon.Tie.closureFun J t := by
    have hp : M.toPeriodOneKnot.curve t = M.toPeriodOneKnot.curve (Int.fract t) := by
      have h : Periodic M.toPeriodOneKnot.curve 1 := M.toPeriodOneKnot.periodic_curve
      rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ), h.sub_int_mul_eq]
    rw [← LinkBasic.knot_agreement.2 M t, hp, Canon.Tie.closureFun]
    split_ifs with ht
    · have h := hN.eq_curve 0 (by rw [abs_zero]; exact hN.pos.le)
      rw [ht, ← add_zero (0 : ℝ), ← h, Canon.Tie.axis_zero]
      rfl
    · rw [← hJ, Canon.Tie.longFun, Canon.Tie.inversion_inversion,
        MonotoneInterpolation.apply_invFun (fract_mem_range ht), zero_add]
      rfl
  exact ⟨M, hM, isotopicB_closure h0 hM⟩

end Published3.Links.LongKnotClosure
