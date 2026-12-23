/-
Zigzags inserted in a straight piece of a knot.
-/
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Kontsevich.Invariance.Window
import Canon.Lemmas.Kontsevich.Invariance.WindowCurve
import Canon.Lemmas.Kontsevich.Invariance.MorseStep
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPicture

/-!
# Zigzags inserted in a straight piece of a knot

A knot that is straight near a parameter, and a graph with monotone height on a window around
it, can be given a small zigzag of a fixed profile there.  The knot with the zigzag exists, it
is again a Morse knot with pairwise different critical values, it differs from the knot only
inside the window, its height has the pattern of a zigzag, and the knots with zigzags of two
sizes are the two ends of a family of Morse knots.

## Main results

* `Kontsevich.Invariance.exists_insert`: the three statements above, for all small sizes and all
  parameters near the centre of the window.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### The profile -/

namespace ZigzagProfile

variable (Z : ZigzagProfile)

/-- A zigzag profile differs from the identity by a bounded function. -/
theorem exists_abs_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |Z.toFun x - x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Z.smooth.continuous.sub continuous_id).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · have h1 : 1 ≤ |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rw [le_abs']
      rcases hx with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    rw [Z.eq_self x h1, sub_self, abs_zero]
    exact le_max_right _ _

end ZigzagProfile

/-! ### The height of a zigzag -/

/-- The height `h` with a zigzag of the profile `p`, the size `e` and the slope `v` inserted at
the parameter `s₁`. -/
def insertHeight (p h : ℝ → ℝ) (s₁ e v s : ℝ) : ℝ :=
  h s + e * v * (p ((s - s₁) / e) - (s - s₁) / e)

variable (Z : ZigzagProfile) {h : ℝ → ℝ} {s₀ s₁ e v ρ s : ℝ}

/-- Off the zigzag the height is not changed. -/
theorem insertHeight_eq_self (he : 0 < e) (hs : e ≤ |s - s₁|) :
    insertHeight Z.toFun h s₁ e v s = h s := by
  have h1 : 1 ≤ |(s - s₁) / e| := by
    rw [abs_div, abs_of_pos he]
    exact (one_le_div he).2 hs
  rw [insertHeight, Z.eq_self _ h1, sub_self, mul_zero, add_zero]

/-- Near a parameter off the zigzag the height is not changed. -/
theorem insertHeight_eventuallyEq_self (he : 0 < e) (hs : e < |s - s₁|) :
    insertHeight Z.toFun h s₁ e v =ᶠ[nhds s] h := by
  have ho : IsOpen {t : ℝ | e < |t - s₁|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  exact Filter.eventually_of_mem (ho.mem_nhds hs) fun t ht => insertHeight_eq_self Z he ht.le

/-- The change of the height by a zigzag is bounded by its size. -/
theorem abs_insertHeight_sub_le {p : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |p x - x| ≤ C) (he : 0 < e) :
    |insertHeight p h s₁ e v s - h s| ≤ e * |v| * C := by
  rw [insertHeight, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos he]
  exact mul_le_mul_of_nonneg_left (hC _) (mul_nonneg he.le (abs_nonneg v))

/-- On a straight piece of slope `v` the height with a zigzag is the profile, scaled. -/
theorem insertHeight_eq_of_straight {p : ℝ → ℝ} (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hs₁ : |s₁ - s₀| ≤ ρ)
    (hs : |s - s₀| ≤ ρ) :
    insertHeight p h s₁ e v s = h s₁ + e * v * p ((s - s₁) / e) := by
  rw [insertHeight, hlin s hs, hlin s₁ hs₁]
  field_simp
  ring

/-- Near a parameter of a straight piece the height with a zigzag is the scaled profile. -/
theorem insertHeight_eventuallyEq_of_straight {p : ℝ → ℝ} (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hs₁ : |s₁ - s₀| ≤ ρ)
    (hs : |s - s₀| < ρ) :
    insertHeight p h s₁ e v =ᶠ[nhds s] fun t => h s₁ + e * v * p ((t - s₁) / e) := by
  have ho : IsOpen {t : ℝ | |t - s₀| < ρ} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  exact Filter.eventually_of_mem (ho.mem_nhds hs) fun t ht =>
    insertHeight_eq_of_straight he hlin hs₁ (le_of_lt ht)

/-- The scaled profile has the derivative of the profile, times the slope. -/
theorem hasDerivAt_scaledProfile (he : 0 < e) (a : ℝ) :
    HasDerivAt (fun t => a + e * v * Z.toFun ((t - s₁) / e))
      (v * deriv Z.toFun ((s - s₁) / e)) s := by
  have h1 : HasDerivAt (fun t : ℝ => (t - s₁) / e) (1 / e) s :=
    ((hasDerivAt_id s).sub_const s₁).div_const e
  have h2 : HasDerivAt (fun t => Z.toFun ((t - s₁) / e))
      (deriv Z.toFun ((s - s₁) / e) * (1 / e)) s :=
    ((Z.smooth.differentiable (by simp)).differentiableAt.hasDerivAt).comp s h1
  have h3 : v * deriv Z.toFun ((s - s₁) / e) =
      e * v * (deriv Z.toFun ((s - s₁) / e) * (1 / e)) := by
    field_simp
  rw [h3]
  exact (h2.const_mul (e * v)).const_add a

/-- The second derivative of the scaled profile. -/
theorem deriv_deriv_scaledProfile (he : 0 < e) (a : ℝ) :
    deriv (deriv fun t => a + e * v * Z.toFun ((t - s₁) / e)) s =
      v / e * deriv (deriv Z.toFun) ((s - s₁) / e) := by
  have h0 : deriv (fun t => a + e * v * Z.toFun ((t - s₁) / e)) =
      fun t => v * deriv Z.toFun ((t - s₁) / e) :=
    funext fun _ => (hasDerivAt_scaledProfile Z he a).deriv
  rw [h0]
  have h1 : HasDerivAt (fun t : ℝ => (t - s₁) / e) (1 / e) s :=
    ((hasDerivAt_id s).sub_const s₁).div_const e
  have hd : Differentiable ℝ (deriv Z.toFun) :=
    (contDiff_infty_iff_deriv.1 Z.smooth).2.differentiable (by simp)
  have h2 : HasDerivAt (fun t => deriv Z.toFun ((t - s₁) / e))
      (deriv (deriv Z.toFun) ((s - s₁) / e) * (1 / e)) s :=
    (hd.differentiableAt.hasDerivAt).comp s h1
  rw [(h2.const_mul v).deriv]
  field_simp

/-- On a straight piece the derivative of the height with a zigzag is the derivative of the
profile, times the slope. -/
theorem deriv_insertHeight_of_straight (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hs₁ : |s₁ - s₀| ≤ ρ)
    (hs : |s - s₀| < ρ) :
    deriv (insertHeight Z.toFun h s₁ e v) s = v * deriv Z.toFun ((s - s₁) / e) :=
  (insertHeight_eventuallyEq_of_straight he hlin hs₁ hs).deriv_eq.trans
    (hasDerivAt_scaledProfile Z he _).deriv

/-- On a straight piece the second derivative of the height with a zigzag is the second
derivative of the profile, times the slope and divided by the size. -/
theorem deriv_deriv_insertHeight_of_straight (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hs₁ : |s₁ - s₀| ≤ ρ)
    (hs : |s - s₀| < ρ) :
    deriv (deriv (insertHeight Z.toFun h s₁ e v)) s =
      v / e * deriv (deriv Z.toFun) ((s - s₁) / e) :=
  (insertHeight_eventuallyEq_of_straight he hlin hs₁ hs).deriv.deriv_eq.trans
    (deriv_deriv_scaledProfile Z he _)

/-- Off the zigzag the derivative of the height is not changed. -/
theorem deriv_insertHeight_of_lt (he : 0 < e) (hs : e < |s - s₁|) :
    deriv (insertHeight Z.toFun h s₁ e v) s = deriv h s :=
  (insertHeight_eventuallyEq_self Z he hs).deriv_eq

/-- A parameter outside the straight piece is off a zigzag that lies inside it. -/
private theorem lt_abs_sub_of_le (hnear : |s₁ - s₀| + e < ρ) (hs : ρ ≤ |s - s₀|) :
    e < |s - s₁| := by
  have h1 := abs_sub_le s s₁ s₀
  linarith

/-- The parameters of a zigzag lie in the straight piece that contains it. -/
private theorem abs_sub_lt_of_abs_lt (he : 0 < e) (hnear : |s₁ - s₀| + e < ρ) {x : ℝ}
    (hx : |x| ≤ 1) : |s₁ + e * x - s₀| < ρ := by
  have h1 : |s₁ + e * x - s₀| ≤ |e * x| + |s₁ - s₀| := by
    have h2 : s₁ + e * x - s₀ = e * x + (s₁ - s₀) := by ring
    rw [h2]
    exact abs_add_le _ _
  have h3 : |e * x| ≤ e := by
    rw [abs_mul, abs_of_pos he]
    exact mul_le_of_le_one_right he.le hx
  linarith

/-- The height with a zigzag, its derivative and its second derivative at the point of the
zigzag over the point `x` of the profile. -/
theorem insertHeight_at (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hnear : |s₁ - s₀| + e < ρ) {x : ℝ}
    (hx : |x| ≤ 1) :
    insertHeight Z.toFun h s₁ e v (s₁ + e * x) = h s₁ + e * v * Z.toFun x ∧
      deriv (insertHeight Z.toFun h s₁ e v) (s₁ + e * x) = v * deriv Z.toFun x ∧
      deriv (deriv (insertHeight Z.toFun h s₁ e v)) (s₁ + e * x) =
        v / e * deriv (deriv Z.toFun) x := by
  have hq : (s₁ + e * x - s₁) / e = x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ he.ne']
  have hin := abs_sub_lt_of_abs_lt he hnear hx
  have hs₁ : |s₁ - s₀| ≤ ρ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [insertHeight_eq_of_straight he hlin hs₁ hin.le, hq]
  · rw [deriv_insertHeight_of_straight Z he hlin hs₁ hin, hq]
  · rw [deriv_deriv_insertHeight_of_straight Z he hlin hs₁ hin, hq]

variable {r σ : ℝ}

/-- Before the maximum of the zigzag the height with the zigzag is monotone in the direction
of the height. -/
theorem deriv_insertHeight_pos_of_lt (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hnear : |s₁ - s₀| + e < ρ)
    (hmono : ∀ s, |s - s₀| ≤ r → 0 < σ * deriv h s) (hσv : 0 < σ * v) (hs : |s - s₀| ≤ r)
    (hlt : s < s₁ + e * Z.xP) : 0 < σ * deriv (insertHeight Z.toFun h s₁ e v) s := by
  by_cases hin : |s - s₀| < ρ
  · rw [deriv_insertHeight_of_straight Z he hlin (by linarith [abs_nonneg (s₁ - s₀)]) hin,
      ← mul_assoc]
    refine mul_pos hσv (Z.deriv_pos_of_lt _ ?_)
    rw [div_lt_iff₀ he]
    linarith
  · rw [deriv_insertHeight_of_lt Z he (lt_abs_sub_of_le hnear (not_lt.1 hin))]
    exact hmono s hs

/-- Between its maximum and its minimum the height with the zigzag is monotone against the
direction of the height. -/
theorem deriv_insertHeight_neg (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hnear : |s₁ - s₀| + e < ρ)
    (hσv : 0 < σ * v) (h1 : s₁ + e * Z.xP < s) (h2 : s < s₁ + e * Z.xQ) :
    σ * deriv (insertHeight Z.toFun h s₁ e v) s < 0 := by
  have hP : -e < e * Z.xP := by
    have := mul_lt_mul_of_pos_left Z.neg_one_lt_xP he
    linarith
  have hQ : e * Z.xQ < e := by
    have := mul_lt_mul_of_pos_left Z.xQ_lt_one he
    linarith
  have hin : |s - s₀| < ρ := by
    have h3 := abs_sub_le s s₁ s₀
    have h4 : |s - s₁| < e := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  rw [deriv_insertHeight_of_straight Z he hlin (by linarith [abs_nonneg (s₁ - s₀)]) hin,
    ← mul_assoc]
  refine mul_neg_of_pos_of_neg hσv (Z.deriv_neg _ ?_ ?_)
  · rw [lt_div_iff₀ he]
    linarith
  · rw [div_lt_iff₀ he]
    linarith

/-- After the minimum of the zigzag the height with the zigzag is monotone in the direction of
the height. -/
theorem deriv_insertHeight_pos_of_gt (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hnear : |s₁ - s₀| + e < ρ)
    (hmono : ∀ s, |s - s₀| ≤ r → 0 < σ * deriv h s) (hσv : 0 < σ * v) (hs : |s - s₀| ≤ r)
    (hgt : s₁ + e * Z.xQ < s) : 0 < σ * deriv (insertHeight Z.toFun h s₁ e v) s := by
  by_cases hin : |s - s₀| < ρ
  · rw [deriv_insertHeight_of_straight Z he hlin (by linarith [abs_nonneg (s₁ - s₀)]) hin,
      ← mul_assoc]
    refine mul_pos hσv (Z.deriv_pos_of_gt _ ?_)
    rw [lt_div_iff₀ he]
    linarith
  · rw [deriv_insertHeight_of_lt Z he (lt_abs_sub_of_le hnear (not_lt.1 hin))]
    exact hmono s hs

/-- The critical points of the height with a zigzag in the window are the maximum and the
minimum of the zigzag. -/
theorem eq_of_deriv_insertHeight_eq_zero (he : 0 < e)
    (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v) (hnear : |s₁ - s₀| + e < ρ)
    (hmono : ∀ s, |s - s₀| ≤ r → 0 < σ * deriv h s) (hσv : 0 < σ * v) (hs : |s - s₀| ≤ r)
    (hcrit : deriv (insertHeight Z.toFun h s₁ e v) s = 0) :
    s = s₁ + e * Z.xP ∨ s = s₁ + e * Z.xQ := by
  rcases lt_trichotomy s (s₁ + e * Z.xP) with h1 | h1 | h1
  · have := deriv_insertHeight_pos_of_lt Z he hlin hnear hmono hσv hs h1
    rw [hcrit, mul_zero] at this
    exact absurd this (lt_irrefl 0)
  · exact Or.inl h1
  · rcases lt_trichotomy s (s₁ + e * Z.xQ) with h2 | h2 | h2
    · have := deriv_insertHeight_neg Z he hlin hnear hσv h1 h2
      rw [hcrit, mul_zero] at this
      exact absurd this (lt_irrefl 0)
    · exact Or.inr h2
    · have := deriv_insertHeight_pos_of_gt Z he hlin hnear hmono hσv hs h2
      rw [hcrit, mul_zero] at this
      exact absurd this (lt_irrefl 0)

/-- A function that is affine of slope `v` near a parameter has the derivative `v` there. -/
private theorem deriv_eq_of_straight (hlin : ∀ t, |t - s₀| ≤ ρ → h t = h s₀ + (t - s₀) * v)
    (hs : |s - s₀| < ρ) : deriv h s = v := by
  have ho : IsOpen {t : ℝ | |t - s₀| < ρ} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : h =ᶠ[nhds s] fun t => h s₀ + (t - s₀) * v :=
    Filter.eventually_of_mem (ho.mem_nhds hs) fun t ht => hlin t (le_of_lt ht)
  have hd : HasDerivAt (fun t => h s₀ + (t - s₀) * v) (1 * v) s :=
    (((hasDerivAt_id s).sub_const s₀).mul_const v).const_add (h s₀)
  rw [hev.deriv_eq, hd.deriv, one_mul]

/-! ### The curve of a zigzag -/

/-- The knot `K` with a zigzag of the profile `p`, the size `e` and the slope `v` inserted at
the parameter `s₁`, as a curve: the height is changed, the projection to the plane is not. -/
def insertCurve (p : ℝ → ℝ) (K : Knot3) (s₁ e v s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  K 0 s + (e * v * (p ((s - s₁) / e) - (s - s₁) / e)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

variable {K K' : Knot3}

/-- The first coordinate of the curve of a zigzag is that of the knot. -/
theorem insertCurve_apply_zero {p : ℝ → ℝ} : insertCurve p K s₁ e v s 0 = K 0 s 0 := by
  simp [insertCurve]

/-- The second coordinate of the curve of a zigzag is that of the knot. -/
theorem insertCurve_apply_one {p : ℝ → ℝ} : insertCurve p K s₁ e v s 1 = K 0 s 1 := by
  simp [insertCurve]

/-- The height of the curve of a zigzag is the height of the knot with the zigzag. -/
theorem insertCurve_apply_two {p : ℝ → ℝ} :
    insertCurve p K s₁ e v s 2 = insertHeight p (K.height 0) s₁ e v s := by
  simp [insertCurve, insertHeight, Knot.Link.height]

/-- Off the zigzag the curve of a zigzag is the knot. -/
theorem insertCurve_eq_self (he : 0 < e) (hs : e ≤ |s - s₁|) :
    insertCurve Z.toFun K s₁ e v s = K 0 s := by
  have h1 : 1 ≤ |(s - s₁) / e| := by
    rw [abs_div, abs_of_pos he]
    exact (one_le_div he).2 hs
  rw [insertCurve, Z.eq_self _ h1, sub_self, mul_zero, zero_smul, add_zero]

/-- The curve of a zigzag stays within the size of the zigzag of the knot. -/
theorem dist_insertCurve_le {p : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |p x - x| ≤ C) (he : 0 < e) :
    dist (insertCurve p K s₁ e v s) (K 0 s) ≤ e * |v| * C := by
  rw [insertCurve, dist_self_add_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos he]
  exact mul_le_mul_of_nonneg_left (hC _) (mul_nonneg he.le (abs_nonneg v))

/-- The curves of the zigzags of sizes that depend smoothly on a time form a jointly smooth
family. -/
theorem contDiff_insertCurve {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (hE0 : ∀ τ, E τ ≠ 0)
    (K : Knot3) (s₁ v : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => insertCurve Z.toFun K s₁ (E q.1) v q.2 := by
  have hq : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 - s₁) / E q.1 :=
    (contDiff_snd.sub contDiff_const).div (hE.comp contDiff_fst) fun q => hE0 q.1
  exact ((K.contDiff 0).comp contDiff_snd).add
    ((((hE.comp contDiff_fst).mul contDiff_const).mul ((Z.smooth.comp hq).sub hq)).smul
      contDiff_const)

/-- A knot has a zigzag inserted if it follows the curve of the zigzag over a period. -/
theorem isInsert_iff {p : ℝ → ℝ} {ε : ℝ} :
    IsInsert p K s₁ ε K' ↔ ∀ s, |s - s₁| ≤ Real.pi →
      K' 0 s = insertCurve p K s₁ ε (deriv (K.height 0) s₁) s := by
  refine forall₂_congr fun s _ => ⟨fun hi => ?_, fun hi => ?_⟩
  · ext i
    fin_cases i
    · exact hi.1.trans insertCurve_apply_zero.symm
    · exact hi.2.1.trans insertCurve_apply_one.symm
    · exact hi.2.2.trans (insertCurve_apply_two (K := K)).symm
  · rw [hi]
    exact ⟨insertCurve_apply_zero, insertCurve_apply_one, insertCurve_apply_two⟩

/-- A knot that follows the curve of a zigzag over the period around one parameter follows it
over the period around every nearby parameter. -/
theorem eq_insertCurve_of_abs_le (K K' : Knot3) (he : 0 < e) {a b : ℝ}
    (hf : ∀ s, |s - a| ≤ Real.pi → K' 0 s = insertCurve Z.toFun K s₁ e v s)
    (hab : |b - a| ≤ 1) (hs₁ : |s₁ - a| + e ≤ 1) :
    ∀ s, |s - b| ≤ Real.pi → K' 0 s = insertCurve Z.toFun K s₁ e v s := by
  intro s hs
  have hpi := Real.two_le_pi
  have hab' := abs_le.1 hab
  have hs' := abs_le.1 hs
  have hs₁' := abs_le.1 (show |s₁ - a| ≤ 1 - e by linarith)
  by_cases hsa : |s - a| ≤ Real.pi
  · exact hf s hsa
  · rw [not_le, lt_abs] at hsa
    rcases hsa with hsa | hsa
    · have h1 := hf (s - 2 * Real.pi) (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [(K'.periodic 0).sub_eq s, insertCurve_eq_self Z he
        (le_abs'.2 (Or.inl (by linarith))), (K.periodic 0).sub_eq s] at h1
      rw [h1, insertCurve_eq_self Z he (le_abs'.2 (Or.inr (by linarith)))]
    · have h1 := hf (s + 2 * Real.pi) (abs_le.2 ⟨by linarith, by linarith⟩)
      rw [K'.periodic 0 s, insertCurve_eq_self Z he
        (le_abs'.2 (Or.inr (by linarith))), K.periodic 0 s] at h1
      rw [h1, insertCurve_eq_self Z he (le_abs'.2 (Or.inl (by linarith)))]

/-- Every parameter has a translate by a multiple of the period within half a period of a given
parameter. -/
private theorem exists_int_abs_add_sub_le (s s₀ : ℝ) :
    ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨-round ((s - s₀) / (2 * Real.pi)), ?_⟩
  have h1 := abs_sub_round ((s - s₀) / (2 * Real.pi))
  have h2 : s + ((-round ((s - s₀) / (2 * Real.pi)) : ℤ) : ℝ) * (2 * Real.pi) - s₀ =
      2 * Real.pi * ((s - s₀) / (2 * Real.pi) - round ((s - s₀) / (2 * Real.pi))) := by
    push_cast
    field_simp
    ring
  rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  nlinarith

/-- Outside the inner part of the window the curve of a zigzag in the straight piece is the
knot. -/
theorem insertCurve_eq_of_le (he : 0 < e) (hnear : |s₁ - s₀| + e < ρ) (hρ : ρ ≤ r / 2)
    (hs : 3 * r / 4 ≤ |s - s₀|) : insertCurve Z.toFun K s₁ e v s = K 0 s := by
  refine insertCurve_eq_self Z he ?_
  have h1 := abs_sub_le s s₁ s₀
  have h2 := abs_nonneg (s₁ - s₀)
  linarith

/-- The heights of the curve of a small zigzag stay near the level of the window. -/
theorem abs_insertCurve_sub_lt {p : ℝ → ℝ} {C m c₀ η : ℝ} (hC : ∀ x, |p x - x| ≤ C)
    (he : 0 < e) (hsmall : e * |v| * C < m) (hm : |K.height 0 s - c₀| ≤ η - m) :
    |insertCurve p K s₁ e v s 2 - c₀| < η := by
  rw [insertCurve_apply_two]
  have h1 := abs_insertHeight_sub_le (h := K.height 0) (s₁ := s₁) (v := v) (s := s) hC he
  have h2 := abs_sub_le (insertHeight p (K.height 0) s₁ e v s) (K.height 0 s) c₀
  linarith

/-- A knot that follows a curve over the period around a parameter coincides with the curve
near every parameter less than half a period away. -/
private theorem eventuallyEq_of_abs_lt_pi {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hK : ∀ t, |t - s₀| ≤ Real.pi → K' 0 t = c t) (hs : |s - s₀| < Real.pi) :
    K' 0 =ᶠ[nhds s] c := by
  have ho : IsOpen {t : ℝ | |t - s₀| < Real.pi} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  exact Filter.eventually_of_mem (ho.mem_nhds hs) fun t ht => hK t (le_of_lt ht)

/-- A continuous function that stays within `η` of a level on a window stays within `η - m` of
it there, for some positive `m`. -/
private theorem exists_forall_abs_sub_le {f : ℝ → ℝ} (hf : Continuous f) {c₀ η : ℝ} (hr : 0 ≤ r)
    (hl : ∀ t, |t - s₀| ≤ r → |f t - c₀| < η) :
    ∃ m, 0 < m ∧ ∀ t, |t - s₀| ≤ r → |f t - c₀| ≤ η - m := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by linarith : s₀ - r ≤ s₀ + r))
    (continuous_abs.comp (hf.sub continuous_const)).continuousOn
  have hx' : |x - s₀| ≤ r := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨η - |f x - c₀|, by linarith [hl x hx'], fun t ht => ?_⟩
  have h1 : |f t - c₀| ≤ |f x - c₀| := isMaxOn_iff.1 hmax t
    ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
  linarith

/-! ### Zigzags in a straight piece of a knot -/

/-- **Zigzags in a straight piece of a knot.**  Let the Morse knot `K` with pairwise different
critical values be straight near the centre `s₀` of a window on which it is a graph with
monotone height.  Then for all small sizes `ε` and all parameters `s₁` near `s₀`: the knot `K`
with a zigzag of the profile `Z` and the size `ε` inserted at `s₁` exists; it is a Morse knot
with pairwise different critical values, a modification of `K` inside the window, and its
height has the pattern of a zigzag with the critical points `s₁ + ε xP` and `s₁ + ε xQ`; and
the knots with zigzags of two sizes at `s₁` are the two ends of one step. -/
theorem exists_insert (Z : ZigzagProfile) {K : Knot3}
    {s₀ r d c₀ η ν₀ ν₁ σ ρK : ℝ} {V : EuclideanSpace ℝ (Fin 3)}
    (hB : IsWindowBase K s₀ r d c₀ η) (hM : K.IsMorse) (hS : HasDistinctCriticalValues K)
    (hρK : 0 < ρK) (hρK' : ρK ≤ r / 2)
    (hV : ∀ s, |s - s₀| ≤ ρK → K 0 s = K 0 s₀ + (s - s₀) • V)
    (hg : ∀ s, |s - s₀| ≤ r →
      0 < deriv (fun x => K 0 x 0) s * ν₀ + deriv (fun x => K 0 x 1) s * ν₁)
    (hh : ∀ s, |s - s₀| ≤ r → 0 < σ * deriv (K.height 0) s)
    (hl : ∀ s, |s - s₀| ≤ r → |K.height 0 s - c₀| < η) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ 2 * ε₀ ≤ ρK ∧ ∀ s₁ ε, 0 < ε → ε ≤ ε₀ → |s₁ - s₀| ≤ ε₀ →
      (∃ K' : Knot3, IsInsert Z.toFun K s₁ ε K') ∧
      (∀ K' : Knot3, IsInsert Z.toFun K s₁ ε K' → K'.IsMorse ∧ HasDistinctCriticalValues K' ∧
        IsWindowModif K K' s₀ r ν₀ ν₁ κ c₀ η ∧
        HasZigzagPattern K' s₀ r σ (s₁ + ε * Z.xP) (s₁ + ε * Z.xQ)) ∧
      ∀ (ε' : ℝ) (K' K'' : Knot3), 0 < ε' → ε' ≤ ε → IsInsert Z.toFun K s₁ ε' K' →
        IsInsert Z.toFun K s₁ ε K'' → MorseStep K' K'' := by
  obtain ⟨C, hC0, hC⟩ := Z.exists_abs_sub_le
  obtain ⟨m, hm0, hm⟩ := exists_forall_abs_sub_le (K.contDiff_height 0).continuous
    hB.r_pos.le hl
  have hr := hB.r_pos
  have hr1 := hB.r_lt
  have hpi := Real.two_le_pi
  have hlin : ∀ t, |t - s₀| ≤ ρK → K.height 0 t = K.height 0 s₀ + (t - s₀) * V 2 := by
    intro t ht
    show K 0 t 2 = K 0 s₀ 2 + (t - s₀) * V 2
    rw [hV t ht]
    simp
  have hσv : 0 < σ * V 2 := by
    have h1 := hh s₀ (by rw [sub_self, abs_zero]; exact hr.le)
    rwa [deriv_eq_of_straight hlin (by rw [sub_self, abs_zero]; exact hρK)] at h1
  have hv0 : V 2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hσv
    exact lt_irrefl 0 hσv
  have hxP : |Z.xP| ≤ 1 := abs_le.2 ⟨Z.neg_one_lt_xP.le, (Z.xP_lt_xQ.trans Z.xQ_lt_one).le⟩
  have hxQ : |Z.xQ| ≤ 1 := abs_le.2 ⟨(Z.neg_one_lt_xP.trans Z.xP_lt_xQ).le, Z.xQ_lt_one.le⟩
  set μ : ℝ := min (min κ d) m with hμ
  have hμ0 : 0 < μ := lt_min (lt_min hκ hB.d_pos) hm0
  have hμκ : μ ≤ κ := (min_le_left _ _).trans (min_le_left _ _)
  have hμd : μ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hμm : μ ≤ m := min_le_right _ _
  set B : ℝ := |V 2| * C + 1 with hBdef
  have hB0 : 0 < B := add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg _) hC0) one_pos
  have hρ4 : min (ρK / 4) (μ / (2 * B)) ≤ ρK / 4 := min_le_left _ _
  have hμB : min (ρK / 4) (μ / (2 * B)) ≤ μ / (2 * B) := min_le_right _ _
  refine ⟨min (ρK / 4) (μ / (2 * B)), lt_min (by linarith) (by positivity), by linarith, ?_⟩
  intro s₁ ε hε hεle hs₁
  -- the sizes up to `ε`
  have hnear : ∀ e, e ≤ ε → |s₁ - s₀| + e < ρK := fun e he => by linarith
  have hsmall : ∀ e, 0 < e → e ≤ ε → e * |V 2| * C < μ := by
    intro e he0 he
    have h1 : e * |V 2| * C ≤ e * B := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) he0.le
    have h2 : e * B ≤ μ / (2 * B) * B := mul_le_mul_of_nonneg_right (by linarith) hB0.le
    have h3 : μ / (2 * B) * B = μ / 2 := by
      field_simp
    linarith
  have hslope : deriv (K.height 0) s₁ = V 2 :=
    deriv_eq_of_straight hlin (by linarith [abs_nonneg (s₁ - s₀)])
  -- the curves of the zigzags of these sizes
  have hfun : ∀ e, (fun x => insertCurve Z.toFun K s₁ e (V 2) x 2) =
      insertHeight Z.toFun (K.height 0) s₁ e (V 2) := fun e =>
    funext fun _ => insertCurve_apply_two
  have hsm : ∀ e, 0 < e → ContDiff ℝ ∞ (insertCurve Z.toFun K s₁ e (V 2)) := fun e he =>
    (contDiff_insertCurve Z (E := fun _ => e) contDiff_const (fun _ => he.ne') K s₁ (V 2)).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have c_eq : ∀ e, 0 < e → e ≤ ε → ∀ s, 3 * r / 4 ≤ |s - s₀| →
      insertCurve Z.toFun K s₁ e (V 2) s = K 0 s := fun e he0 he s hs =>
    insertCurve_eq_of_le Z he0 (hnear e he) hρK' hs
  have c_graph : ∀ e s, |s - s₀| ≤ r →
      0 < deriv (fun x => insertCurve Z.toFun K s₁ e (V 2) x 0) s * ν₀ +
        deriv (fun x => insertCurve Z.toFun K s₁ e (V 2) x 1) s * ν₁ := by
    intro e s hs
    simp only [insertCurve_apply_zero, insertCurve_apply_one]
    exact hg s hs
  have c_close : ∀ e, 0 < e → e ≤ ε → ∀ s,
      dist (insertCurve Z.toFun K s₁ e (V 2) s) (K 0 s) < μ := fun e he0 he s =>
    (dist_insertCurve_le hC he0).trans_lt (hsmall e he0 he)
  have c_level : ∀ e, 0 < e → e ≤ ε → ∀ s, |s - s₀| ≤ r →
      |insertCurve Z.toFun K s₁ e (V 2) s 2 - c₀| < η := fun e he0 he s hs =>
    abs_insertCurve_sub_lt hC he0 ((hsmall e he0 he).trans_le hμm) (hm s hs)
  have c_nondeg : ∀ e, 0 < e → e ≤ ε → ∀ s, |s - s₀| ≤ r →
      deriv (fun x => insertCurve Z.toFun K s₁ e (V 2) x 2) s = 0 →
      deriv (deriv fun x => insertCurve Z.toFun K s₁ e (V 2) x 2) s ≠ 0 := by
    intro e he0 he s hs hcrit
    rw [hfun e] at hcrit ⊢
    rcases eq_of_deriv_insertHeight_eq_zero Z he0 hlin (hnear e he) hh hσv hs hcrit with
      rfl | rfl
    · rw [(insertHeight_at Z he0 hlin (hnear e he) hxP).2.2]
      exact mul_ne_zero (div_ne_zero hv0 he0.ne') Z.deriv_deriv_xP.ne
    · rw [(insertHeight_at Z he0 hlin (hnear e he) hxQ).2.2]
      exact mul_ne_zero (div_ne_zero hv0 he0.ne') Z.deriv_deriv_xQ.ne'
  have c_distinct : ∀ e, 0 < e → e ≤ ε → ∀ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r →
      deriv (fun x => insertCurve Z.toFun K s₁ e (V 2) x 2) s = 0 →
      deriv (fun x => insertCurve Z.toFun K s₁ e (V 2) x 2) s' = 0 →
      insertCurve Z.toFun K s₁ e (V 2) s 2 = insertCurve Z.toFun K s₁ e (V 2) s' 2 →
      s = s' := by
    intro e he0 he s s' hs hs' hc hc' hval
    rw [hfun e] at hc hc'
    rw [insertCurve_apply_two, insertCurve_apply_two] at hval
    have hP := (insertHeight_at Z he0 hlin (hnear e he) hxP).1
    have hQ := (insertHeight_at Z he0 hlin (hnear e he) hxQ).1
    rw [Z.apply_xP] at hP
    rw [Z.apply_xQ] at hQ
    have hev : e * V 2 ≠ 0 := mul_ne_zero he0.ne' hv0
    rcases eq_of_deriv_insertHeight_eq_zero Z he0 hlin (hnear e he) hh hσv hs hc with
      rfl | rfl <;>
    rcases eq_of_deriv_insertHeight_eq_zero Z he0 hlin (hnear e he) hh hσv hs' hc' with
      rfl | rfl
    · rfl
    · rw [hP, hQ] at hval
      exact absurd (by linarith : e * V 2 = 0) hev
    · rw [hP, hQ] at hval
      exact absurd (by linarith : e * V 2 = 0) hev
    · rfl
  -- a knot with a zigzag follows the curve of the zigzag over the period around `s₀`
  have hfollow : ∀ (e : ℝ) (L : Knot3), 0 < e → e ≤ ε → IsInsert Z.toFun K s₁ e L →
      ∀ s, |s - s₀| ≤ Real.pi → L 0 s = insertCurve Z.toFun K s₁ e (V 2) s := by
    intro e L he0 he hL
    have h1 := isInsert_iff.1 hL
    rw [hslope] at h1
    exact eq_insertCurve_of_abs_le Z K L he0 h1 (by rw [abs_sub_comm]; linarith)
      (by rw [sub_self, abs_zero]; linarith)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨K', hK'⟩ := exists_knot_of_window_curve hB (hsm ε hε) (c_eq ε hε le_rfl)
      (c_graph ε) fun s => (c_close ε hε le_rfl s).trans_le hμd
    refine ⟨K', isInsert_iff.2 ?_⟩
    rw [hslope]
    exact eq_insertCurve_of_abs_le Z K K' hε hK' (by linarith) (by linarith [hnear ε le_rfl])
  · intro K' hK'
    have hK'c := hfollow ε K' hε le_rfl hK'
    obtain ⟨hM', hS'⟩ := isMorse_of_window_curve hB hM hS (hsm ε hε) (c_eq ε hε le_rfl)
      (c_level ε hε le_rfl) (c_nondeg ε hε le_rfl) (c_distinct ε hε le_rfl) hK'c
    have hev : ∀ s, |s - s₀| ≤ r → K' 0 =ᶠ[nhds s] insertCurve Z.toFun K s₁ ε (V 2) :=
      fun s hs => eventuallyEq_of_abs_lt_pi hK'c (by linarith)
    have hevh : ∀ s, |s - s₀| ≤ r →
        K'.height 0 =ᶠ[nhds s] insertHeight Z.toFun (K.height 0) s₁ ε (V 2) := fun s hs =>
      (hev s hs).mono fun t ht => by
        show K' 0 t 2 = _
        rw [ht, insertCurve_apply_two]
    refine ⟨hM', hS', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro s hs
      obtain ⟨k, hk⟩ := exists_int_abs_add_sub_le s s₀
      rw [← (K'.periodic 0).int_mul k s, ← (K.periodic 0).int_mul k s, hK'c _ hk]
      exact c_eq ε hε le_rfl _ (hs k)
    · intro s hs
      have h0 : (fun x => K' 0 x 0) =ᶠ[nhds s] fun x => K 0 x 0 :=
        (hev s hs).mono fun t ht => by
          show K' 0 t 0 = K 0 t 0
          rw [ht, insertCurve_apply_zero]
      have h1 : (fun x => K' 0 x 1) =ᶠ[nhds s] fun x => K 0 x 1 :=
        (hev s hs).mono fun t ht => by
          show K' 0 t 1 = K 0 t 1
          rw [ht, insertCurve_apply_one]
      rw [h0.deriv_eq, h1.deriv_eq]
      exact hg s hs
    · intro s
      obtain ⟨k, hk⟩ := exists_int_abs_add_sub_le s s₀
      rw [← (K'.periodic 0).int_mul k s, ← (K.periodic 0).int_mul k s, hK'c _ hk]
      exact (c_close ε hε le_rfl _).trans_le hμκ
    · intro s hs
      show |K' 0 s 2 - c₀| < η
      rw [hK'c s (by linarith)]
      exact c_level ε hε le_rfl s hs
    · have hP := insertHeight_at Z hε hlin (hnear ε le_rfl) hxP
      have hQ := insertHeight_at Z hε hlin (hnear ε le_rfl) hxQ
      have hinP := abs_lt.1 (abs_sub_lt_of_abs_lt hε (hnear ε le_rfl) hxP)
      have hinQ := abs_lt.1 (abs_sub_lt_of_abs_lt hε (hnear ε le_rfl) hxQ)
      have hwin : ∀ s, s₀ - r ≤ s → s ≤ s₀ + r → |s - s₀| ≤ r := fun s h1 h2 =>
        abs_le.2 ⟨by linarith, by linarith⟩
      have hlt : s₁ + ε * Z.xP < s₁ + ε * Z.xQ := by
        have := mul_lt_mul_of_pos_left Z.xP_lt_xQ hε
        linarith
      refine ⟨by linarith, hlt, by linarith, ?_, ?_, fun s h1 h2 => ?_, fun s h1 h2 => ?_,
        fun s h1 h2 => ?_⟩
      · rw [(hevh _ (hwin _ (by linarith) (by linarith))).deriv_eq, hP.2.1, Z.deriv_xP,
          mul_zero]
      · rw [(hevh _ (hwin _ (by linarith) (by linarith))).deriv_eq, hQ.2.1, Z.deriv_xQ,
          mul_zero]
      · have hs := hwin s h1 (by linarith)
        rw [(hevh s hs).deriv_eq]
        exact deriv_insertHeight_pos_of_lt Z hε hlin (hnear ε le_rfl) hh hσv hs h2
      · have hs := hwin s (by linarith) (by linarith)
        rw [(hevh s hs).deriv_eq]
        exact deriv_insertHeight_neg Z hε hlin (hnear ε le_rfl) hσv h1 h2
      · have hs := hwin s (by linarith) h2
        rw [(hevh s hs).deriv_eq]
        exact deriv_insertHeight_pos_of_gt Z hε hlin (hnear ε le_rfl) hh hσv hs h1
  · intro ε' K' K'' hε' hε'ε hK' hK''
    have hE0 : ∀ τ, 0 < ε' + (ε - ε') * Real.smoothTransition τ := fun τ => by
      have h1 := mul_nonneg (sub_nonneg.2 hε'ε) (Real.smoothTransition.nonneg τ)
      linarith
    have hEle : ∀ τ, ε' + (ε - ε') * Real.smoothTransition τ ≤ ε := fun τ => by
      have h1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one τ)
        (sub_nonneg.2 hε'ε)
      linarith
    have hEsm : ContDiff ℝ ∞ fun τ => ε' + (ε - ε') * Real.smoothTransition τ :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    refine MorseStep.of_window_curves hB hM hS
      (c := fun τ => insertCurve Z.toFun K s₁ (ε' + (ε - ε') * Real.smoothTransition τ) (V 2))
      (contDiff_insertCurve Z hEsm (fun τ => (hE0 τ).ne') K s₁ (V 2))
      (fun τ => c_eq _ (hE0 τ) (hEle τ)) (fun τ => c_graph _)
      (fun τ s => (c_close _ (hE0 τ) (hEle τ) s).trans_le hμd)
      (fun τ => c_level _ (hE0 τ) (hEle τ)) (fun τ => c_nondeg _ (hE0 τ) (hEle τ))
      (fun τ => c_distinct _ (hE0 τ) (hEle τ)) zero_le_one ?_ ?_
    · have h0 : ε' + (ε - ε') * Real.smoothTransition 0 = ε' := by
        rw [Real.smoothTransition.zero, mul_zero, add_zero]
      rw [h0]
      exact hfollow ε' K' hε' hε'ε hK'
    · have h1 : ε' + (ε - ε') * Real.smoothTransition 1 = ε := by
        rw [Real.smoothTransition.one, mul_one, add_sub_cancel]
      rw [h1]
      exact hfollow ε K'' hε le_rfl hK''

end Invariance

end Kontsevich

end
