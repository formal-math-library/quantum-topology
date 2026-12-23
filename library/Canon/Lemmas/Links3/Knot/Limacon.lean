/-
The family of limaçons, through the cardioid: a small loop is born at a cusp.
-/
import Canon.Lemmas.Diagram.CurveFamilies
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Reidemeister.Stability

/-!
# The limaçons

The limaçon with parameter `b` is the closed plane curve with the polar equation `r = b + cos t`.
For `b > 1` it has no double point, for `b = 1` it is the cardioid, which has a cusp at the origin,
and for `0 < b < 1` it has a small inner loop, with one double point at the origin.  The family of
limaçons is the standard example of a loop that is born at a cusp.

## Main definitions and results

* `Published3.Limacon.limacon`: the limaçons.
* `Published3.Limacon.deriv_limacon_eq_zero_iff`: the velocity of a limaçon vanishes only at the
  cusp of the cardioid.
* `Published3.Limacon.limacon_eq_iff`: the double points of the limaçons.
* `Published3.Limacon.isGeneric_limacon`: a limaçon with `0 < b`, `b ≠ 1` is in general position.
* `Published3.Limacon.isCuspTime_limacon`: the family passes through a cusp at `b = 1`.
-/

open scoped ContDiff
open Diagram (SameParam planeDet)
open Diagram.PlaneCurve (vec_ext)
open Real (cos sin pi)

namespace Published3.Limacon

/-- The limaçon with the polar equation `r = b + cos t`. -/
noncomputable def limacon (b t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(b + cos t) * cos t, (b + cos t) * sin t]

/-- The position on a limaçon is a smooth function of the parameter of the family and the
parameter of the curve. -/
theorem contDiff_limacon : ContDiff ℝ ∞ fun p : ℝ × ℝ => limacon p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_fst.add (Real.contDiff_cos.comp contDiff_snd)).mul
      (Real.contDiff_cos.comp contDiff_snd)
  · exact (contDiff_fst.add (Real.contDiff_cos.comp contDiff_snd)).mul
      (Real.contDiff_sin.comp contDiff_snd)

/-- A limaçon is a closed curve. -/
theorem periodic_limacon (b : ℝ) : Function.Periodic (limacon b) (2 * pi) := by
  intro t
  simp only [limacon, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a limaçon. -/
theorem hasDerivAt_limacon (b t : ℝ) : HasDerivAt (limacon b)
    (!₂[-b * sin t - 2 * sin t * cos t, b * cos t + cos t ^ 2 - sin t ^ 2] :
      EuclideanSpace ℝ (Fin 2)) t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  fin_cases i
  · exact ((hc.const_add b).mul hc).congr_deriv (by simp; ring)
  · exact ((hc.const_add b).mul hs).congr_deriv (by simp; ring)

/-- The velocity of a limaçon. -/
theorem deriv_limacon (b : ℝ) : deriv (limacon b) = fun t =>
    !₂[-b * sin t - 2 * sin t * cos t, b * cos t + cos t ^ 2 - sin t ^ 2] :=
  funext fun t => (hasDerivAt_limacon b t).deriv

/-- The acceleration of a limaçon. -/
theorem iteratedDeriv_two_limacon (b : ℝ) : iteratedDeriv 2 (limacon b) = fun t =>
    !₂[-b * cos t - 2 * cos t ^ 2 + 2 * sin t ^ 2, -b * sin t - 4 * sin t * cos t] := by
  funext t
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_limacon]
  refine HasDerivAt.deriv ?_
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  fin_cases i
  · exact ((hs.const_mul (-b)).sub ((hs.const_mul 2).mul hc)).congr_deriv (by simp; ring)
  · exact (((hc.const_mul b).add (hc.pow 2)).sub (hs.pow 2)).congr_deriv (by simp; ring)

/-- The third derivative of a limaçon. -/
theorem iteratedDeriv_three_limacon (b : ℝ) : iteratedDeriv 3 (limacon b) = fun t =>
    !₂[b * sin t + 8 * sin t * cos t, -b * cos t - 4 * cos t ^ 2 + 4 * sin t ^ 2] := by
  funext t
  rw [iteratedDeriv_succ, iteratedDeriv_two_limacon]
  refine HasDerivAt.deriv ?_
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  fin_cases i
  · exact (((hc.const_mul (-b)).sub ((hc.pow 2).const_mul 2)).add
      ((hs.pow 2).const_mul 2)).congr_deriv (by simp; ring)
  · exact ((hs.const_mul (-b)).sub ((hs.const_mul 4).mul hc)).congr_deriv (by simp; ring)

/-- The first coordinate of the velocity of a limaçon. -/
theorem deriv_limacon_zero (b t : ℝ) :
    deriv (limacon b) t 0 = -b * sin t - 2 * sin t * cos t := by
  rw [deriv_limacon]
  rfl

/-- The second coordinate of the velocity of a limaçon. -/
theorem deriv_limacon_one (b t : ℝ) :
    deriv (limacon b) t 1 = b * cos t + cos t ^ 2 - sin t ^ 2 := by
  rw [deriv_limacon]
  rfl

/-- For a positive parameter the velocity of a limaçon vanishes only at the cusp of the
cardioid. -/
theorem deriv_limacon_eq_zero_iff {b t : ℝ} (hb : 0 < b) :
    deriv (limacon b) t = 0 ↔ b = 1 ∧ cos t = -1 := by
  have h1 := Real.sin_sq_add_cos_sq t
  constructor
  · intro h
    have e0 : -b * sin t - 2 * sin t * cos t = 0 := by rw [← deriv_limacon_zero, h]; rfl
    have e1 : b * cos t + cos t ^ 2 - sin t ^ 2 = 0 := by rw [← deriv_limacon_one, h]; rfl
    have e2 : b ^ 2 + 2 * b * cos t + 1 = 0 := by
      have : (-b * sin t - 2 * sin t * cos t) ^ 2 + (b * cos t + cos t ^ 2 - sin t ^ 2) ^ 2 =
          b ^ 2 + 2 * b * cos t + 1 := by
        linear_combination (b ^ 2 + 2 * b * cos t + sin t ^ 2 + cos t ^ 2 + 1) * h1
      rw [← this, e0, e1]
      ring
    have e3 : (b + cos t) ^ 2 + sin t ^ 2 = 0 := by linear_combination e2 + h1
    have e4 : b + cos t = 0 := by nlinarith [sq_nonneg (b + cos t), sq_nonneg (sin t)]
    have e5 : sin t = 0 := by nlinarith [sq_nonneg (b + cos t), sq_nonneg (sin t)]
    have e6 : cos t ^ 2 = 1 := by rw [e5] at h1; linarith
    have e7 : b = 1 := by nlinarith
    exact ⟨e7, by linarith⟩
  · rintro ⟨rfl, h⟩
    have hs : sin t = 0 := by rw [h] at h1; nlinarith
    refine vec_ext ?_ ?_
    · rw [deriv_limacon_zero, hs]
      simp
    · rw [deriv_limacon_one, hs, h]
      simp

/-- For a positive parameter two parameters have the same point of the limaçon exactly when they
are the same modulo the period or both belong to the origin. -/
theorem limacon_eq_iff {b s t : ℝ} (hb : 0 < b) :
    limacon b s = limacon b t ↔
      (∃ k : ℤ, s - t = k * (2 * pi)) ∨ cos s = -b ∧ cos t = -b := by
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  constructor
  · intro h
    have h0 : (b + cos s) * cos s = (b + cos t) * cos t :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    have h1 : (b + cos s) * sin s = (b + cos t) * sin t :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    have h2 : (b + cos s) ^ 2 = (b + cos t) ^ 2 := by
      linear_combination (((b + cos s) * cos s + (b + cos t) * cos t) * h0 +
        ((b + cos s) * sin s + (b + cos t) * sin t) * h1 - (b + cos s) ^ 2 * hs +
        (b + cos t) ^ 2 * ht)
    rcases eq_or_ne (b + cos s) 0 with h3 | h3
    · rw [h3] at h2
      exact Or.inr ⟨by linarith, by nlinarith⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h4 | h4
      · rw [h4] at h0 h1 h3
        exact Or.inl (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ h3 h0)
          (mul_left_cancel₀ h3 h1))
      · have h5 : cos s = -cos t := by
          have : (b + cos t) * (cos s + cos t) = 0 := by rw [h4] at h0; linarith
          rcases mul_eq_zero.1 this with h6 | h6
          · exact absurd (by rw [h4, h6, neg_zero]) h3
          · linarith
        exact absurd (by linarith) hb.ne'
  · rintro (⟨k, hk⟩ | ⟨h1, h2⟩)
    · rw [show s = t + k * (2 * pi) by linarith]
      exact (periodic_limacon b).int_mul k t
    · refine vec_ext ?_ ?_
      · show (b + cos s) * cos s = (b + cos t) * cos t
        rw [h1, h2]
      · show (b + cos s) * sin s = (b + cos t) * sin t
        rw [h1, h2]
        ring

/-- The velocities of the two branches of a limaçon through the origin are not parallel, unless
the parameter is `1`. -/
theorem planeDet_limacon_ne_zero {b s t : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (hs : cos s = -b)
    (ht : cos t = -b) (h : ¬ ∃ k : ℤ, s - t = k * (2 * pi)) :
    planeDet (deriv (limacon b) s) (deriv (limacon b) t) ≠ 0 := by
  have hs1 := Real.sin_sq_add_cos_sq s
  have ht1 := Real.sin_sq_add_cos_sq t
  have h1 : sin s = -sin t := by
    have : sin s ^ 2 = sin t ^ 2 := by rw [hs] at hs1; rw [ht] at ht1; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h2 | h2
    · exact absurd (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hs, ht]) h2) h
    · exact h2
  have h2 : sin t ≠ 0 := by
    intro h0
    rw [h0, ht] at ht1
    exact hb1 (by nlinarith)
  have h3 : planeDet (deriv (limacon b) s) (deriv (limacon b) t) = 2 * b * sin t ^ 3 := by
    rw [planeDet, deriv_limacon_zero, deriv_limacon_zero, deriv_limacon_one, deriv_limacon_one, h1,
      hs, ht]
    ring
  rw [h3]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') (pow_ne_zero 3 h2)

/-- For a positive parameter a limaçon has no triple point. -/
theorem no_triple_limacon {b r s t : ℝ} (hb : 0 < b) (h : limacon b r = limacon b s)
    (h' : limacon b s = limacon b t) : (∃ k : ℤ, r - s = k * (2 * pi)) ∨
      (∃ k : ℤ, s - t = k * (2 * pi)) ∨ ∃ k : ℤ, r - t = k * (2 * pi) := by
  rcases (limacon_eq_iff hb).1 h with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · rcases (limacon_eq_iff hb).1 h' with h3 | ⟨-, h3⟩
    · exact Or.inr (Or.inl h3)
    · have hr := Real.sin_sq_add_cos_sq r
      have hs := Real.sin_sq_add_cos_sq s
      have ht := Real.sin_sq_add_cos_sq t
      rw [h1] at hr
      rw [h2] at hs
      rw [h3] at ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : sin r ^ 2 = sin s ^ 2) with h4 | h4
      · exact Or.inl (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [h1, h2]) h4)
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : sin s ^ 2 = sin t ^ 2) with h5 | h5
        · exact Or.inr (Or.inl (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [h2, h3]) h5))
        · exact Or.inr (Or.inr (Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [h1, h3])
            (by rw [h4, h5, neg_neg])))

/-- A limaçon with positive parameter, different from the cardioid, is in general position. -/
theorem isGeneric_limacon {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) :
    Reidemeister.IsGeneric (2 * pi) fun _ : Fin 1 => limacon b where
  period_pos := Real.two_pi_pos
  contDiff _ := (contDiff_limacon.comp (contDiff_prodMk_right b)).of_le
    (WithTop.coe_le_coe.2 le_top)
  periodic _ := periodic_limacon b
  deriv_ne_zero _ _ h := hb1 ((deriv_limacon_eq_zero_iff hb).1 h).1
  transversal i j s t h := by
    obtain ⟨h1, h2⟩ := h
    have h3 : ¬ ∃ k : ℤ, s - t = k * (2 * pi) := fun h => h2 ⟨Subsingleton.elim _ _, h⟩
    obtain ⟨h4, h5⟩ := ((limacon_eq_iff hb).1 h1).resolve_left h3
    exact planeDet_limacon_ne_zero hb hb1 h4 h5 h3
  no_triple i j k s t u h h' := by
    rcases no_triple_limacon hb h h' with h1 | h1 | h1
    · exact Or.inl ⟨Subsingleton.elim _ _, h1⟩
    · exact Or.inr (Or.inl ⟨Subsingleton.elim _ _, h1⟩)
    · exact Or.inr (Or.inr ⟨Subsingleton.elim _ _, h1⟩)

/-- The cardioid is not in general position, since it has a cusp. -/
theorem not_isGeneric_cardioid : ¬ Reidemeister.IsGeneric (2 * pi) fun _ : Fin 1 => limacon 1 :=
  fun h => h.deriv_ne_zero 0 pi ((deriv_limacon_eq_zero_iff one_pos).2 ⟨rfl, Real.cos_pi⟩)

/-- The cardioid has only one parameter over each of its points. -/
theorem cardioid_injective {s t : ℝ} (h : limacon 1 s = limacon 1 t) :
    ∃ k : ℤ, s - t = k * (2 * pi) := by
  rcases (limacon_eq_iff one_pos).1 h with h | ⟨hs, ht⟩
  · exact h
  · have hs1 := Real.sin_sq_add_cos_sq s
    have ht1 := Real.sin_sq_add_cos_sq t
    rw [hs] at hs1
    rw [ht] at ht1
    exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hs, ht])
      (by rw [pow_eq_zero_iff two_ne_zero |>.1 (by linarith : sin s ^ 2 = 0),
        pow_eq_zero_iff two_ne_zero |>.1 (by linarith : sin t ^ 2 = 0)])

/-- The rate at which the velocity of a limaçon at the parameter `π` changes with the parameter
of the family. -/
theorem deriv_deriv_limacon (g : ℝ → ℝ) {g' e : ℝ} (hg : HasDerivAt g g' e) :
    deriv (fun u => deriv (limacon (g u)) pi) e = !₂[0, -g'] := by
  refine HasDerivAt.deriv ?_
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  simp only [deriv_limacon]
  fin_cases i
  · exact (hasDerivAt_const e (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => by simp)
  · exact (hg.neg.add_const 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by simp)

/-- **The birth of a loop.**  A family of limaçons whose parameter passes through `1` with nonzero
speed passes through a cusp. -/
theorem isCuspTime_limacon {g : ℝ → ℝ} {g' e : ℝ} (hg : HasDerivAt g g' e) (hg' : g' ≠ 0)
    (he : g e = 1) : Diagram.IsCuspTime (fun u (_ : Fin 1) => limacon (g u)) e 0 pi where
  deriv_eq_zero := by
    rw [he]
    exact (deriv_limacon_eq_zero_iff one_pos).2 ⟨rfl, Real.cos_pi⟩
  planeDet_time := by
    rw [deriv_deriv_limacon g hg, iteratedDeriv_two_limacon, he]
    simpa [planeDet, show (1 : ℝ) - 2 ≠ 0 by norm_num] using hg'
  planeDet_cusp := by
    rw [iteratedDeriv_two_limacon, iteratedDeriv_three_limacon, he]
    simp [planeDet]
    norm_num
  sameParam_of_deriv_eq_zero j t h := by
    rw [he] at h
    obtain ⟨-, h1⟩ := (deriv_limacon_eq_zero_iff one_pos).1 h
    refine ⟨Subsingleton.elim _ _, cardioid_injective ((limacon_eq_iff one_pos).2 ?_)⟩
    exact Or.inr ⟨Real.cos_pi, h1⟩
  transversal i j s t h hne := by
    rw [he] at h
    exact absurd ⟨Subsingleton.elim _ _, cardioid_injective h⟩ hne
  no_triple i j k s t u h _ := by
    rw [he] at h
    exact Or.inl ⟨Subsingleton.elim _ _, cardioid_injective h⟩

/-- A family of limaçons whose parameter stays at `1` to first order does not pass through a
cusp. -/
theorem not_isCuspTime_limacon {g : ℝ → ℝ} {e : ℝ} (hg : HasDerivAt g 0 e) (he : g e = 1)
    (i : Fin 1) (t : ℝ) : ¬ Diagram.IsCuspTime (fun u (_ : Fin 1) => limacon (g u)) e i t := by
  intro h
  have h1 := h.deriv_eq_zero
  simp only [he] at h1
  obtain ⟨-, h2⟩ := (deriv_limacon_eq_zero_iff one_pos).1 h1
  obtain ⟨k, hk⟩ := cardioid_injective ((limacon_eq_iff one_pos).2 (Or.inr ⟨h2, Real.cos_pi⟩))
  have h3 : ∀ b, deriv (limacon b) t = deriv (limacon b) pi := by
    intro b
    rw [deriv_limacon, show t = pi + k * (2 * pi) by linarith]
    simp only [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  refine h.planeDet_time ?_
  simp only [h3]
  rw [deriv_deriv_limacon g hg]
  simp [planeDet]

end Published3.Limacon
