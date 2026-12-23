/-
A frame of a split diagram in which the times rise along the rays of the surface.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainFrame

/-!
# The frame of a split diagram

Inner balls given by `p ↦ c + p / 4` have that map for coordinates.  The ball is seen after a
projective boost along the axis of the pole, the boost nearly carrying the centres to the pole.
Then time rises along every ray from a centre in a direction of the hemisphere of its side, as long
as the inner products with the centre stay over a bound depending on the boost.

## Main definitions and results

* `Lasagna.GlTwo.boost h`, `Lasagna.GlTwo.boostChange`: the boosts.
* `Lasagna.GlTwo.affineChange`: coordinates for a ball given by an affine map.
* `Lasagna.GlTwo.pressTime_ballToSpace_boost`: the pressed time of a boosted point.
* `Lasagna.GlTwo.splitFrame`, `Lasagna.GlTwo.exists_hasDerivAt_splitPlace`: the frame, and the
  rising times.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The boost by the velocity `h` along the last axis, in projective coordinates. -/
def boost (h : ℝ) (x : E4) : E4 :=
  (1 + h * x 3)⁻¹ •
    !₂[√(1 - h ^ 2) * x 0, √(1 - h ^ 2) * x 1, √(1 - h ^ 2) * x 2, x 3 + h]

theorem boost_zero (x : E4) : boost 0 x = x := by
  ext i
  fin_cases i <;> simp [boost]

theorem boost_boost {h : ℝ} (hh : h ^ 2 < 1) {x : E4} (hx : 0 < 1 + h * x 3) :
    0 < 1 + -h * boost h x 3 ∧ boost (-h) (boost h x) = x := by
  have hs : √(1 - h ^ 2) * √(1 - h ^ 2) = 1 - h ^ 2 := Real.mul_self_sqrt (by linarith)
  have h3 : boost h x 3 = (1 + h * x 3)⁻¹ * (x 3 + h) := by simp [boost]
  have hD : 1 + -h * boost h x 3 = (1 - h ^ 2) * (1 + h * x 3)⁻¹ := by
    rw [h3]
    field_simp
    ring
  have hk : 0 < 1 - h ^ 2 := by linarith
  refine ⟨hD ▸ mul_pos hk (inv_pos.2 hx), ?_⟩
  ext i
  rw [show boost (-h) (boost h x) = (1 + -h * boost h x 3)⁻¹ • _ from rfl, hD]
  fin_cases i <;> simp [boost]
  all_goals field_simp
  · linear_combination (x 0) * hs
  · linear_combination (x 1) * hs
  · linear_combination (x 2) * hs
  · ring

theorem norm_boost_sq {h : ℝ} (hh : h ^ 2 < 1) {x : E4} (hx : 1 + h * x 3 ≠ 0) :
    ‖boost h x‖ ^ 2 - 1 = (1 - h ^ 2) * (‖x‖ ^ 2 - 1) / (1 + h * x 3) ^ 2 := by
  have hs : √(1 - h ^ 2) * √(1 - h ^ 2) = 1 - h ^ 2 := Real.mul_self_sqrt (by linarith)
  rw [Knot.norm_sq_eq_sum_four, Knot.norm_sq_eq_sum_four, eq_div_iff (pow_ne_zero 2 hx)]
  simp [boost]
  field_simp
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * hs

theorem abs_apply_three_le (x : E4) : |x 3| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 3

theorem boost_denom_pos {h : ℝ} (hh : h ^ 2 < 1) {x : E4} (hx : ‖x‖ ≤ 1) : 0 < 1 + h * x 3 := by
  have h1 : |h * x 3| < 1 := by
    rw [abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _)
      ((sq_lt_one_iff_abs_lt_one h).1 hh) ((abs_apply_three_le x).trans hx)
  linarith [(abs_lt.1 h1).1]

theorem norm_boost_le {h : ℝ} (hh : h ^ 2 < 1) {x : E4} (hx : ‖x‖ ≤ 1) : ‖boost h x‖ ≤ 1 := by
  have e := norm_boost_sq hh (boost_denom_pos hh hx).ne'
  have : (1 - h ^ 2) * (‖x‖ ^ 2 - 1) / (1 + h * x 3) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (by linarith [(sq_le_one_iff₀ (norm_nonneg x)).2 hx])) (sq_nonneg _)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)

theorem norm_boost_lt_one {h : ℝ} (hh : h ^ 2 < 1) {x : E4} (hx : ‖x‖ < 1) : ‖boost h x‖ < 1 := by
  have e := norm_boost_sq hh (boost_denom_pos hh hx.le).ne'
  have : (1 - h ^ 2) * (‖x‖ ^ 2 - 1) / (1 + h * x 3) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith)
      (by linarith [(sq_lt_one_iff₀ (norm_nonneg x)).2 hx]))
      (pow_pos (boost_denom_pos hh hx.le) 2)
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by linarith)

theorem contDiffAt_boost {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : X → ℝ}
    {f : X → E4} {q : X} (ha : ContDiffAt ℝ ∞ a q) (hf : ContDiffAt ℝ ∞ f q)
    (hh : a q ^ 2 < 1) (hq : 1 + a q * f q 3 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => boost (a x) (f x)) q := by
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun x => f x i) q := fun i => contDiffAt_euclidean.1 hf i
  have hk : ContDiffAt ℝ ∞ (fun x => √(1 - a x ^ 2)) q :=
    (contDiffAt_const.sub (ha.pow 2)).sqrt (sub_pos.2 hh).ne'
  refine ((contDiffAt_const.add (ha.mul (hc 3))).inv hq).smul (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  exacts [(hk.mul (hc 0)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp),
    (hk.mul (hc 1)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp),
    (hk.mul (hc 2)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp),
    ((hc 3).add ha).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)]

theorem isOpen_boostDom (h : ℝ) : IsOpen {x : ℝ × E4 | 0 < 1 + h * x.2 3} :=
  isOpen_lt continuous_const (continuous_const.add (continuous_const.mul
    ((PiLp.continuous_apply 2 _ 3).comp continuous_snd)))

/-- The boosts have positive Jacobians at the centre. -/
theorem det_fderiv_boost_pos {h : ℝ} (hh : h ^ 2 < 1) : 0 < (fderiv ℝ (boost (-h)) 0).det := by
  set a : ℝ → ℝ := fun s => h * Real.smoothTransition s
  have ha : ∀ s, a s ^ 2 < 1 := fun s => by
    refine lt_of_le_of_lt ?_ hh
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg h) (pow_le_one₀ (Real.smoothTransition.nonneg s)
      (Real.smoothTransition.le_one s))
  have hac : ContDiff ℝ ∞ fun x : ℝ × E4 => a x.1 :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)
  have h1 : a 1 = h := by simp [a, Real.smoothTransition.one_of_one_le]
  have := det_fderiv_pos_of_family (f := fun x : ℝ × E4 => boost (-a x.1) x.2)
    (g := fun x : ℝ × E4 => boost (a x.1) x.2)
    (fun s => contDiffAt_boost hac.neg.contDiffAt contDiffAt_snd (by simpa using ha s) (by simp))
    (fun s => contDiffAt_boost hac.contDiffAt contDiffAt_snd (ha s) (by
      have := (boost_boost (h := -a s) (by simpa using ha s) (x := 0) (by simp)).1
      rw [neg_neg] at this
      exact this.ne'))
    (fun s => by
      have ho : IsOpen {y : E4 | 0 < 1 + -a s * y 3} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_const.mul
          (PiLp.continuous_apply 2 _ 3)))
      refine eventually_of_mem (ho.mem_nhds (by simp)) fun y hy => ?_
      simpa using (boost_boost (h := -a s) (by simpa using ha s) hy).2)
    (fun y => by simp [a, Real.smoothTransition.zero_of_nonpos, boost_zero]) 1
  simpa [h1] using this

/-- **A boost as a change of the ball**, the same at all parameters. -/
def boostChange {h : ℝ} (hh : h ^ 2 < 1) : BallChange ℝ :=
  have hh' : (-h) ^ 2 < 1 := by rwa [neg_sq]
  BallChange.ofMaps (fun x => boost (-h) x.2) (fun x => boost h x.2)
    (isOpen_boostDom (-h)) (isOpen_boostDom h)
    (fun _ hx => (contDiffAt_boost contDiffAt_const contDiffAt_snd hh' hx.ne').contDiffWithinAt)
    (fun _ hx => (contDiffAt_boost contDiffAt_const contDiffAt_snd hh hx.ne').contDiffWithinAt)
    (fun _ hx => by simpa using boost_boost hh' hx)
    (fun _ hx => boost_boost hh hx)
    (fun _ _ hy => ⟨boost_denom_pos hh' hy, norm_boost_le hh' hy⟩)
    (fun _ _ hy => ⟨boost_denom_pos hh hy, norm_boost_le hh hy⟩)
    fun _ => det_fderiv_boost_pos hh

/-- The pressed time of the place of a point of the ball. -/
theorem pressTime_ballToSpace {y : E4} (hy : ‖y‖ < 1) :
    pressTime (ballToSpace y).2 = (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 - 2 * y 3 + 1) := by
  obtain ⟨hz, e⟩ := ballToSpace_spec hy
  have h := congrArg (fun v => (ballToLower v).2) e
  simp only [spaceToBall] at h
  rw [ballToLower_lowerToBall ((pressTime_nonpos _).trans_lt one_pos)] at h
  simp only at h
  have hyp : y ≠ Pole.pole := fun h' => by simp [h', Pole.pole] at hy
  have hd : ‖y + -(Pole.pole : E4)‖ ^ 2 = ‖y‖ ^ 2 - 2 * y 3 + 1 := by
    rw [Knot.norm_sq_eq_sum_four, Knot.norm_sq_eq_sum_four]
    simp [Pole.pole]
    ring
  have hd0 : ‖y‖ ^ 2 - 2 * y 3 + 1 ≠ 0 := by
    rw [← hd]
    exact pow_ne_zero 2 (TopManifold.norm_add_ne_zero_of_ne_neg (by rwa [neg_neg]))
  rw [h, ballToLower, TopManifold.inversion, hd]
  simp [spaceTime_apply, Pole.pole]
  field_simp
  ring

/-- The pressed time of the place of a boosted point. -/
theorem pressTime_ballToSpace_boost {h : ℝ} (hh : h ^ 2 < 1) {x : E4} (hx : ‖x‖ < 1) :
    pressTime (ballToSpace (boost h x)).2 =
      (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 - x 3 ^ 2 + (1 - h) / (1 + h) * (1 - x 3) ^ 2) := by
  have habs := (sq_lt_one_iff_abs_lt_one h).1 hh
  have h1 : 0 < 1 + h := by linarith [(abs_lt.1 habs).1]
  have h2 : 0 < 1 - h := by linarith [(abs_lt.1 habs).2]
  have hD := boost_denom_pos hh hx.le
  have hs : √(1 - h ^ 2) * √(1 - h ^ 2) = 1 - h ^ 2 := Real.mul_self_sqrt (by linarith)
  have hx' : 0 ≤ ‖x‖ ^ 2 - x 3 ^ 2 := by
    rw [Knot.norm_sq_eq_sum_four]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have h3 : x 3 < 1 := ((le_abs_self _).trans (abs_apply_three_le x)).trans_lt hx
  have hM : 0 < ‖x‖ ^ 2 - x 3 ^ 2 + (1 - h) / (1 + h) * (1 - x 3) ^ 2 :=
    add_pos_of_nonneg_of_pos hx' (mul_pos (div_pos h2 h1) (pow_pos (sub_pos.2 h3) 2))
  have hn := norm_boost_sq hh hD.ne'
  rw [pressTime_ballToSpace (norm_boost_lt_one hh hx), hn,
    show ‖boost h x‖ ^ 2 = 1 + (1 - h ^ 2) * (‖x‖ ^ 2 - 1) / (1 + h * x 3) ^ 2 by linarith,
    show boost h x 3 = (1 + h * x 3)⁻¹ * (x 3 + h) by simp [boost]]
  have hk : 1 - h ^ 2 ≠ 0 := by linarith
  have hden : 1 + (1 - h ^ 2) * (‖x‖ ^ 2 - 1) / (1 + h * x 3) ^ 2 -
      2 * ((1 + h * x 3)⁻¹ * (x 3 + h)) + 1 = (1 - h ^ 2) / (1 + h * x 3) ^ 2 *
        (‖x‖ ^ 2 - x 3 ^ 2 + (1 - h) / (1 + h) * (1 - x 3) ^ 2) := by
    field_simp
    ring
  rw [hden]
  field_simp

/-- **Coordinates of a ball given by an affine map**: they are that map. -/
def affineChange (b : Ball (Manifold.Orientation.euclidean 4)) (c : E4)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, b.toFun p = c + (1 / 4 : ℝ) • p) : BallChange ℝ :=
  have he : ⇑(ballChart b) = b.toFun := (ballChart_spec b).1
  have hsub : closedBall (0 : E4) 1 ⊆ (ballChart b).source := (ballChart_spec b).2.1
  have hfix : ∀ q : E4, ‖q‖ ≤ 1 → c + (1 / 4 : ℝ) • q ∈ (ballChart b).target ∧
      (ballChart b).symm (c + (1 / 4 : ℝ) • q) = q := fun q hq => by
    have hq' := mem_closedBall_zero_iff.2 hq
    rw [← hb q hq', ← he]
    exact ⟨(ballChart b).map_source (hsub hq'), (ballChart b).left_inv (hsub hq')⟩
  have hL : ContDiff ℝ ∞ fun x : ℝ × E4 => c + (1 / 4 : ℝ) • x.2 :=
    contDiff_const.add (contDiff_snd.const_smul _)
  BallChange.ofMaps (fun x => (ballChart b).symm (c + (1 / 4 : ℝ) • x.2))
    (fun x => (4 : ℝ) • (b.toFun x.2 - c))
    ((ballChart b).open_target.preimage hL.continuous)
    ((ballChart b).open_source.preimage continuous_snd)
    ((ballChart_spec b).2.2.2.1.comp hL.contDiffOn fun _ hx => hx)
    (((he ▸ (ballChart_spec b).2.2.1 : ContDiffOn ℝ ∞ b.toFun (ballChart b).source).comp
      contDiffOn_snd fun _ hx => hx).sub contDiffOn_const |>.const_smul (4 : ℝ))
    (fun x hx => ⟨(ballChart b).map_target hx, by
      rw [← he, (ballChart b).right_inv hx, add_sub_cancel_left, smul_smul]
      norm_num⟩)
    (fun x hx => by
      have e : c + (1 / 4 : ℝ) • ((4 : ℝ) • (b.toFun x.2 - c)) = b.toFun x.2 := by
        rw [smul_smul]
        norm_num
      refine ⟨?_, ?_⟩
      · show c + (1 / 4 : ℝ) • ((4 : ℝ) • (b.toFun x.2 - c)) ∈ (ballChart b).target
        rw [e, ← he]
        exact (ballChart b).map_source hx
      · show (ballChart b).symm (c + (1 / 4 : ℝ) • ((4 : ℝ) • (b.toFun x.2 - c))) = x.2
        rw [e, ← he]
        exact (ballChart b).left_inv hx)
    (fun p y hy => ⟨(hfix y hy).1, by
      show ‖(ballChart b).symm (c + (1 / 4 : ℝ) • y)‖ ≤ 1
      rw [(hfix y hy).2]
      exact hy⟩)
    (fun p y hy => ⟨hsub (mem_closedBall_zero_iff.2 hy), by
      show ‖(4 : ℝ) • (b.toFun y - c)‖ ≤ 1
      rw [hb y (mem_closedBall_zero_iff.2 hy), add_sub_cancel_left, smul_smul]
      norm_num
      exact hy⟩)
    fun p => by
      show 0 < (fderiv ℝ (fun y : E4 => (ballChart b).symm (c + (1 / 4 : ℝ) • y)) 0).det
      have e : (fun y : E4 => (ballChart b).symm (c + (1 / 4 : ℝ) • y)) =ᶠ[𝓝 0] id :=
        eventually_of_mem (closedBall_mem_nhds (0 : E4) one_pos) fun q hq =>
          (hfix q (mem_closedBall_zero_iff.1 hq)).2
      rw [e.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]

theorem splitCentre_apply (b : Bool) :
    splitCentre b 0 = (if b then (1 / 2 : ℝ) else -(1 / 2)) ∧ splitCentre b 3 = 0 := by
  simp [splitCentre]

theorem norm_splitCentre (b : Bool) : ‖splitCentre b‖ = 1 / 2 := by
  cases b <;> simp [splitCentre]

theorem inner_splitCentre_self (b : Bool) : ⟪splitCentre b, splitCentre b⟫ = 1 / 4 := by
  rw [real_inner_self_eq_norm_sq, norm_splitCentre]
  norm_num

theorem splitCentre_not (b : Bool) : splitCentre (!b) = -splitCentre b := by
  cases b <;> simp [splitCentre, ← PiLp.single_neg]

variable {L : Bool → SphereLink} {T : SphereLink} {E : Lasagna.Diagram L T}

/-- **The frame of a split diagram**: the boost and the affine coordinates. -/
def splitFrame (hE : E.IsSplit) {h : ℝ} (hh : h ^ 2 < 1) : BallFrame ℝ E :=
  frameOf E (boostChange hh) fun b => affineChange (E.ball b) (splitCentre b) (hE.1 b)

variable (hE : E.IsSplit) {h : ℝ} (hh : h ^ 2 < 1)

theorem splitFrame_coord {b : Bool} {u : ℝ} {q : E4}
    (hq : (u, q) ∈ ((splitFrame hE hh).chart b).source) :
    (splitFrame hE hh).coord b (u, q) = splitCentre b + (1 / 4 : ℝ) • q := by
  refine (coord_frameOf E _ _ b (u, q)).trans ?_
  show (E.ball b).toFun ((ballChart (E.ball b)).symm _) = _
  rw [← (ballChart_spec (E.ball b)).1]
  exact (ballChart (E.ball b)).right_inv hq.1

theorem splitFrame_coord_of_le (b : Bool) (u : ℝ) {q : E4} (hq : ‖q‖ ≤ 1) :
    (splitFrame hE hh).coord b (u, q) = splitCentre b + (1 / 4 : ℝ) • q :=
  splitFrame_coord hE hh ((splitFrame hE hh).mem_source' b u q hq)

theorem splitFrame_coordInv {b : Bool} {u : ℝ} {y : E4}
    (hy : (u, y) ∈ ((splitFrame hE hh).chart b).target) :
    (splitFrame hE hh).coordInv b (u, y) = (4 : ℝ) • (y - splitCentre b) := by
  set F := splitFrame hE hh
  have hs : (u, F.coordInv b (u, y)) ∈ (F.chart b).source := by
    have e : ((u, F.coordInv b (u, y)) : ℝ × E4) = (F.chart b).symm (u, y) :=
      Prod.ext (F.chart_symm_fst b hy).symm rfl
    exact e ▸ (F.chart b).map_target hy
  have e := (splitFrame_coord hE hh hs).symm.trans (F.coord_coordInv b hy)
  rw [← eq_sub_iff_add_eq'] at e
  rw [← e, smul_smul]
  norm_num

theorem splitFrame_middle (b : Bool) (u : ℝ) :
    (splitFrame hE hh).middle b u = splitCentre b := by
  rw [BallFrame.middle, splitFrame_coord_of_le hE hh b u (by simp)]
  simp

theorem splitFrame_view (x : ℝ × (R3 × ℝ)) :
    (splitFrame hE hh).view.toFun x = boost (-h) (spaceToBall x.2) := rfl

theorem splitFrame_viewPlace (x : ℝ × E4) :
    (splitFrame hE hh).view.place x = ballToSpace (boost h x.2) := rfl

theorem splitFrame_place (b : Bool) (u : ℝ) :
    (splitFrame hE hh).place b u = ballToSpace (boost h (splitCentre b)) := by
  rw [BallFrame.place, splitFrame_middle, splitFrame_viewPlace]

theorem splitFrame_output_pole (u : ℝ) :
    ((splitFrame hE hh).view.output u Pole.pole : E4) = (Pole.pole : E4) := by
  show boost (-h) (Pole.pole : E4) = _
  have : 1 + -h ≠ 0 := fun h0 => by
    rw [show h = 1 by linarith] at hh
    norm_num at hh
  ext i
  fin_cases i <;> simp [boost, Pole.pole]
  field_simp

/-- The two places have one height. -/
theorem splitFrame_place_snd (u : ℝ) :
    ((splitFrame hE hh).place false u).2 = ((splitFrame hE hh).place true u).2 := by
  have hc : ∀ b, ‖splitCentre b‖ < 1 := fun b => by rw [norm_splitCentre]; norm_num
  refine strictMonoOn_pressTime.injOn ((splitFrame hE hh).place_spec false u).1
    ((splitFrame hE hh).place_spec true u).1 ?_
  rw [splitFrame_place, splitFrame_place, pressTime_ballToSpace_boost hh (hc _),
    pressTime_ballToSpace_boost hh (hc _), norm_splitCentre, norm_splitCentre,
    (splitCentre_apply false).2, (splitCentre_apply true).2]

/-- **Along the rays the times rise.** -/
theorem exists_hasDerivAt_splitPlace {b₀ : ℝ} (hb₀ : 4 * ((1 - h) / (1 + h)) ≤ b₀) (b : Bool)
    (u : ℝ) {p : E4} (hp : ‖p‖ = 1) (hbp : b₀ ≤ ⟪splitCentre b, p⟫) {s : ℝ} (hs : 0 ≤ s)
    (hx : ‖splitCentre b + s • p‖ < 1) :
    ∃ w : R3 × ℝ, 0 < w.2 ∧ HasDerivAt
      (fun σ : ℝ => (splitFrame hE hh).view.place (u, splitCentre b + σ • p)) w s := by
  set c := splitCentre b
  set m := (1 - h) / (1 + h)
  set β := ⟪c, p⟫
  have habs := (sq_lt_one_iff_abs_lt_one h).1 hh
  have hm : 0 < m := div_pos (by linarith [(abs_lt.1 habs).2]) (by linarith [(abs_lt.1 habs).1])
  have hn : ∀ σ : ℝ, ‖c + σ • p‖ ^ 2 = 1 / 4 + 2 * β * σ + σ ^ 2 := fun σ => by
    rw [norm_add_sq_real, norm_splitCentre, norm_smul, hp, mul_one, real_inner_smul_right,
      Real.norm_eq_abs, sq_abs]
    ring
  have h3 : ∀ σ : ℝ, (c + σ • p) 3 = σ * p 3 := fun σ => by simp [c, (splitCentre_apply b).2]
  have hβ : β ≤ 1 / 2 := by
    have := real_inner_le_norm c p
    rwa [norm_splitCentre, hp, mul_one] at this
  have hs' : s ≤ 3 / 2 := by
    have := norm_sub_le (c + s • p) c
    rw [add_sub_cancel_left, norm_smul, hp, mul_one, norm_splitCentre, Real.norm_eq_abs] at this
    linarith [le_abs_self s]
  have hp3 : p 3 ≤ 1 := ((le_abs_self _).trans (abs_apply_three_le p)).trans_eq hp
  have hp3' : p 3 ^ 2 ≤ 1 := by
    have := (sq_le_one_iff_abs_le_one (p 3)).2 ((abs_apply_three_le p).trans_eq hp)
    exact this
  set M : ℝ → ℝ := fun σ =>
    1 / 4 + 2 * β * σ + σ ^ 2 - (σ * p 3) ^ 2 + m * (1 - σ * p 3) ^ 2
  have hM : 0 < M s := by
    have hx3 : (s * p 3) ^ 2 ≤ ‖c + s • p‖ ^ 2 := by
      rw [← h3]
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (abs_apply_three_le _)
    have h31 : s * p 3 < 1 := by
      rw [← h3]
      exact ((le_abs_self _).trans (abs_apply_three_le _)).trans_lt hx
    rw [hn] at hx3
    exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos hm (pow_pos (sub_pos.2 h31) 2))
  -- the place moves differentiably
  have hbx : ‖boost h (c + s • p)‖ < 1 := norm_boost_lt_one hh hx
  have hγ : DifferentiableAt ℝ (fun σ : ℝ => ballToSpace (boost h (c + σ • p))) s :=
    (((contDiffOn_ballToSpace.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hbx))).comp s (contDiffAt_boost contDiffAt_const
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)) hh
        (boost_denom_pos hh hx.le).ne')).differentiableAt (by simp))
  refine ⟨deriv (fun σ : ℝ => ballToSpace (boost h (c + σ • p))) s, ?_, hγ.hasDerivAt⟩
  -- the pressed time is a rational function
  obtain ⟨k, hk, hkd⟩ := exists_hasDerivAt_pressTime (ballToSpace_spec hbx).1
  have h1 := hkd.comp s hγ.hasDerivAt.snd
  have hN : HasDerivAt (fun σ : ℝ => (1 / 4 + 2 * β * σ + σ ^ 2 - 1) / M σ)
      (((2 * β + 2 * s) * M s - (1 / 4 + 2 * β * s + s ^ 2 - 1) *
        (2 * β + 2 * s - 2 * (s * p 3) * p 3 + m * (2 * (1 - s * p 3) * -p 3))) / M s ^ 2) s := by
    have hl : HasDerivAt (fun σ : ℝ => σ * p 3) (p 3) s := by
      simpa using (hasDerivAt_id' s).mul_const (p 3)
    have hq : HasDerivAt (fun σ : ℝ => 1 / 4 + 2 * β * σ + σ ^ 2) (2 * β + 2 * s) s := by
      exact ((((hasDerivAt_id' s).const_mul (2 * β)).const_add (1 / 4)).fun_add
        ((hasDerivAt_id' s).fun_pow 2)).congr_deriv (by simp)
    exact ((hq.sub_const 1).div ((hq.sub (hl.pow 2)).add
      (((hl.const_sub 1).pow 2).const_mul m)) hM.ne').congr_deriv (by simp [M])
  have hev : ∀ᶠ σ : ℝ in 𝓝 s, pressTime (ballToSpace (boost h (c + σ • p))).2 =
      (1 / 4 + 2 * β * σ + σ ^ 2 - 1) / M σ := by
    have hcont : Continuous fun σ : ℝ => ‖c + σ • p‖ := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx)] with σ hσ
    rw [pressTime_ballToSpace_boost hh hσ, h3, hn]
  have he := h1.unique (hN.congr_of_eventuallyEq hev)
  -- it rises
  have hpos : 0 < (β + m * (β - 3 / 4 * p 3)) + (1 / 4 + m + 3 / 4 * (1 - p 3 ^ 2 + m * p 3 ^ 2)) *
      s + (β * p 3 ^ 2 * (1 - m) - m * p 3) * s ^ 2 := by
    have hm1 : m ≤ 1 / 8 := by linarith
    have a0 : β - 3 / 4 * m ≤ β + m * (β - 3 / 4 * p 3) := by
      nlinarith [mul_le_mul_of_nonneg_left hp3 hm.le]
    have a1 : 1 / 4 * s ≤ (1 / 4 + m + 3 / 4 * (1 - p 3 ^ 2 + m * p 3 ^ 2)) * s :=
      mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hm.le (sq_nonneg (p 3))]) hs
    have a2 : -m ≤ β * p 3 ^ 2 * (1 - m) - m * p 3 := by
      have : 0 ≤ β * p 3 ^ 2 * (1 - m) :=
        mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hp3 hm.le]
    have a3 : m * s ^ 2 ≤ 3 / 16 * s := by
      nlinarith [mul_le_mul hm1 hs' hs (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    nlinarith [mul_le_mul_of_nonneg_right a2 (sq_nonneg s)]
  have hrate : 0 < k * (deriv (fun σ : ℝ => ballToSpace (boost h (c + σ • p))) s).2 := by
    rw [he]
    refine div_pos ?_ (pow_pos hM 2)
    simp only [M]
    linarith
  exact pos_of_mul_pos_right hrate hk.le

end Lasagna.GlTwo

end
