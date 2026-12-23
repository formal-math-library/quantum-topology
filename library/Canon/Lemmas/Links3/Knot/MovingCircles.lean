/-
Moving unit circles: two circles that touch at one time, three circles through a common point at
one time.
-/
import Canon.Lemmas.Diagram.CurveFamilies
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Reidemeister.Stability

/-!
# Moving circles

Unit circles in the plane whose centres depend on the time are the simplest families of closed
curves that pass through a tangency or through a triple point.

## Main definitions and results

* `Published3.MovingCircles.circlesAt P`: the unit circles with the centres `P i`.
* `Published3.MovingCircles.isGeneric_circlesAt`: a criterion for general position.
* `Published3.MovingCircles.isTangencyTime_pair`: two circles that approach each other pass
  through a tangency when their centres are at distance `2`.
* `Published3.MovingCircles.isTripleTime_three`: three circles, one of which moves across a
  crossing of the two others, pass through a triple point.
-/

open scoped ContDiff
open Diagram (SameParam planeDet)
open Diagram.PlaneCurve (vec_ext circleAt circleAt_eq_iff)
open Real (cos sin pi)

namespace Published3.MovingCircles

variable {n : ℕ}

/-- The unit circles with the centres `P i`, run counterclockwise. -/
noncomputable def circlesAt (P : Fin n → ℝ × ℝ) (i : Fin n) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  circleAt (P i).1 (P i).2

/-- The square of the distance of two points of the plane. -/
def sqDist (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- The determinant of the velocities at a common point of two unit circles in terms of the
distance of their centres. -/
theorem planeDet_circleAt_sq {p q : ℝ × ℝ} {s t : ℝ}
    (h : circleAt p.1 p.2 s = circleAt q.1 q.2 t) :
    planeDet (deriv (circleAt p.1 p.2) s) (deriv (circleAt q.1 q.2) t) ^ 2 =
      sqDist p q * (4 - sqDist p q) / 4 := by
  obtain ⟨h1, h2⟩ := circleAt_eq_iff.1 h
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  have h3 : sqDist p q = 2 - 2 * (cos s * cos t + sin s * sin t) := by
    rw [sqDist, show p.1 - q.1 = cos t - cos s by linarith,
      show p.2 - q.2 = sin t - sin s by linarith]
    linear_combination hs + ht
  rw [h3, planeDet, Diagram.PlaneCurve.deriv_circleAt_apply_zero,
    Diagram.PlaneCurve.deriv_circleAt_apply_zero, Diagram.PlaneCurve.deriv_circleAt_apply_one,
    Diagram.PlaneCurve.deriv_circleAt_apply_one]
  linear_combination (sin t ^ 2 + cos t ^ 2) * hs + ht

/-- Unit circles whose centres are at distances different from `0` and `2` meet transversally. -/
theorem transversal_circlesAt {P : Fin n → ℝ × ℝ}
    (h : ∀ i j, i ≠ j → sqDist (P i) (P j) ≠ 0 ∧ sqDist (P i) (P j) ≠ 4) {i j : Fin n} {s t : ℝ}
    (h1 : circlesAt P i s = circlesAt P j t) (h2 : ¬ SameParam i j s t) :
    planeDet (deriv (circlesAt P i) s) (deriv (circlesAt P j) t) ≠ 0 := by
  intro h0
  have hij : i ≠ j := by
    rintro rfl
    exact h2 ⟨rfl, Diagram.PlaneCurve.circleAt_injective h1⟩
  have h4 := planeDet_circleAt_sq h1
  rw [show planeDet (deriv (circleAt (P i).1 (P i).2) s) (deriv (circleAt (P j).1 (P j).2) t) = 0
    from h0] at h4
  have h5 : sqDist (P i) (P j) * (4 - sqDist (P i) (P j)) = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact (h i j hij).1 h6
  · exact (h i j hij).2 (by linarith)

/-- Of two points of the circles with the same image, the circles are different. -/
theorem ne_of_not_sameParam {P : Fin n → ℝ × ℝ} {i j : Fin n} {s t : ℝ}
    (h : circlesAt P i s = circlesAt P j t) (hne : ¬ SameParam i j s t) : i ≠ j := by
  rintro rfl
  exact hne ⟨rfl, Diagram.PlaneCurve.circleAt_injective h⟩

/-- Unit circles whose centres are at distances different from `0` and `2`, no three of which have
a common point, are in general position. -/
theorem isGeneric_circlesAt {P : Fin n → ℝ × ℝ}
    (h : ∀ i j, i ≠ j → sqDist (P i) (P j) ≠ 0 ∧ sqDist (P i) (P j) ≠ 4)
    (h3 : ∀ i j k s t r, i ≠ j → j ≠ k → i ≠ k → circlesAt P i s = circlesAt P j t →
      circlesAt P j t ≠ circlesAt P k r) :
    Reidemeister.IsGeneric (2 * pi) (circlesAt P) where
  period_pos := Real.two_pi_pos
  contDiff i := (Diagram.PlaneCurve.contDiff_circleAt _ _).of_le (WithTop.coe_le_coe.2 le_top)
  periodic i := Diagram.PlaneCurve.periodic_circleAt _ _
  deriv_ne_zero i t := Diagram.PlaneCurve.deriv_circleAt_ne_zero _ _ t
  transversal i j s t hst := transversal_circlesAt h hst.1 hst.2
  no_triple i j k s t r h1 h2 := by
    by_contra hcon
    push Not at hcon
    exact h3 i j k s t r (ne_of_not_sameParam h1 hcon.1) (ne_of_not_sameParam h2 hcon.2.1)
      (ne_of_not_sameParam (h1.trans h2) hcon.2.2) h1 h2

/-- The derivative of a function that is differentiable at a point is injective as soon as the
function is stationary along no line through the point. -/
theorem injective_fderiv_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (h : ∀ v, HasDerivAt (fun r : ℝ => f (x + r • v)) 0 0 → v = 0) :
    Function.Injective (fderiv ℝ f x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => h v ?_
  have h1 : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
  simpa [hv, Function.comp_def] using h2.comp_hasDerivAt (0 : ℝ) h1

/-- The derivative of a function that is stationary along a line is not injective. -/
theorem not_injective_fderiv_of {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} (hv : v ≠ 0)
    (h : HasDerivAt (fun r : ℝ => f (x + r • v)) 0 0) : ¬ Function.Injective (fderiv ℝ f x) := by
  intro hi
  refine hv (hi (Eq.trans ?_ (map_zero _).symm))
  by_cases hf : DifferentiableAt ℝ f x
  · have h2 : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h3 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
    exact (h3.comp_hasDerivAt (0 : ℝ) h2).unique h
  · rw [fderiv_zero_of_not_differentiableAt hf]
    rfl

/-- Unit circles whose centres do not move to first order. -/
theorem hasDerivAt_circlesAt {P : ℝ → Fin n → ℝ × ℝ} {e : ℝ} {i : Fin n}
    (hP : HasDerivAt (fun u => P u i) 0 e) (t : ℝ) :
    HasDerivAt (fun r : ℝ => circlesAt (P (e + r * 1)) i t) 0 0 := by
  have h1 : HasDerivAt (fun r : ℝ => P (e + r * 1) i) 0 0 := by
    have h2 : HasDerivAt (fun r : ℝ => e + r * 1) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add e
    have h3 : HasDerivAt (fun u => P u i) 0 (e + 0 * 1) := by simpa using hP
    simpa [Function.comp_def] using HasDerivAt.scomp (0 : ℝ) h3 h2
  have h4 : HasDerivAt (fun r : ℝ => (P (e + r * 1) i).1) 0 0 := h1.fst
  have h5 : HasDerivAt (fun r : ℝ => (P (e + r * 1) i).2) 0 0 := h1.snd
  rw [Knot.hasDerivAt_euclidean_iff]
  intro j
  fin_cases j
  · exact h4.add_const (cos t)
  · exact h5.add_const (sin t)

/-- The velocities of a unit circle do not depend on the centre. -/
theorem deriv_circlesAt (P : Fin n → ℝ × ℝ) (i : Fin n) (t : ℝ) :
    deriv (circlesAt P i) t = !₂[-sin t, cos t] :=
  Diagram.PlaneCurve.deriv_circleAt _ _ t

/-- Unit circles whose centres do not move to first order do not pass through a tangency. -/
theorem not_isTangencyTime_circlesAt {P : ℝ → Fin n → ℝ × ℝ} {e : ℝ}
    (hP : ∀ i, HasDerivAt (fun u => P u i) 0 e) (i j : Fin n) (s t : ℝ) :
    ¬ Diagram.IsTangencyTime (fun u => circlesAt (P u)) e i j s t := by
  intro h
  refine not_injective_fderiv_of (v := ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (by simp) ?_
    h.injective_fderiv
  have h1 := (hasDerivAt_circlesAt (hP i) s).sub (hasDerivAt_circlesAt (hP j) t)
  have h2 := h1.prodMk (hasDerivAt_const (0 : ℝ)
    (planeDet (!₂[-sin s, cos s] : EuclideanSpace ℝ (Fin 2)) !₂[-sin t, cos t]))
  have h3 : HasDerivAt (fun r : ℝ => (circlesAt (P (e + r * 1)) i s -
      circlesAt (P (e + r * 1)) j t, planeDet (deriv (circlesAt (P (e + r * 1)) i) s)
        (deriv (circlesAt (P (e + r * 1)) j) t))) 0 0 := by
    simp only [deriv_circlesAt]
    exact h2.congr_deriv (Prod.ext (sub_zero _) rfl)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  simp

/-- Unit circles whose centres do not move to first order do not pass through a triple point. -/
theorem not_isTripleTime_circlesAt {P : ℝ → Fin n → ℝ × ℝ} {e : ℝ}
    (hP : ∀ i, HasDerivAt (fun u => P u i) 0 e) (i j k : Fin n) (s t r : ℝ) :
    ¬ Diagram.IsTripleTime (fun u => circlesAt (P u)) e i j k s t r := by
  intro h
  refine not_injective_fderiv_of (v := ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))) (by simp) ?_
    h.injective_fderiv
  have h1 := ((hasDerivAt_circlesAt (hP i) s).sub (hasDerivAt_circlesAt (hP j) t)).prodMk
    ((hasDerivAt_circlesAt (hP j) t).sub (hasDerivAt_circlesAt (hP k) r))
  have h3 : HasDerivAt (fun q : ℝ => (circlesAt (P (e + q * 1)) i s -
      circlesAt (P (e + q * 1)) j t, circlesAt (P (e + q * 1)) j t -
        circlesAt (P (e + q * 1)) k r)) 0 0 :=
    h1.congr_deriv (Prod.ext (sub_zero _) (sub_zero _))
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp

/-! ### Two circles -/

/-- Two unit circles with centres at distance `|d|`, on a horizontal line. -/
noncomputable def pair (d : ℝ) : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  circlesAt ![(0, 0), (d, 0)]

/-- Two unit circles at distance `0 < d`, `d ≠ 2`, are in general position. -/
theorem isGeneric_pair {d : ℝ} (hd : 0 < d) (hd2 : d ≠ 2) :
    Reidemeister.IsGeneric (2 * pi) (pair d) := by
  have h1 : d ^ 2 ≠ 0 := by positivity
  have h2 : d ^ 2 ≠ 4 := fun h => hd2 (by nlinarith)
  refine isGeneric_circlesAt ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [sqDist]
  · intro i j k s t r hij hjk hik
    exact absurd (by omega) hij

/-- Two unit circles at distance `2` touch at one point, at the parameter `0` of the first and
the parameter `π` of the second. -/
theorem pair_two_eq_iff {s t : ℝ} : pair 2 0 s = pair 2 1 t ↔ cos s = 1 ∧ cos t = -1 := by
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  have h : pair 2 0 s = pair 2 1 t ↔ 0 + cos s = 2 + cos t ∧ 0 + sin s = 0 + sin t :=
    circleAt_eq_iff
  rw [h]
  constructor
  · rintro ⟨h1, -⟩
    have := Real.cos_le_one s
    have := Real.neg_one_le_cos t
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1] at hs
    rw [h2] at ht
    have h3 : sin s = 0 := by nlinarith
    have h4 : sin t = 0 := by nlinarith
    exact ⟨by rw [h1, h2]; norm_num, by rw [h3, h4]⟩

/-- Two parameters with the same cosine `1`, or the same cosine `-1`, agree modulo the period. -/
theorem exists_int_of_cos {σ s t : ℝ} (hσ : σ ^ 2 = 1) (hs : cos s = σ) (ht : cos t = σ) :
    ∃ k : ℤ, s - t = k * (2 * pi) := by
  have hs1 := Real.sin_sq_add_cos_sq s
  have ht1 := Real.sin_sq_add_cos_sq t
  rw [hs, hσ] at hs1
  rw [ht, hσ] at ht1
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by rw [hs, ht])
    (by rw [(pow_eq_zero_iff two_ne_zero).1 (by linarith : sin s ^ 2 = 0),
      (pow_eq_zero_iff two_ne_zero).1 (by linarith : sin t ^ 2 = 0)])

/-- **Two circles that meet.**  Two unit circles whose distance passes through `2` with nonzero
speed pass through a tangency. -/
theorem isTangencyTime_pair {g : ℝ → ℝ} {g' e : ℝ} (hg : HasDerivAt g g' e) (hg' : g' ≠ 0)
    (he : g e = 2) : Diagram.IsTangencyTime (fun u => pair (g u)) e 0 1 0 pi where
  not_sameParam h := absurd h.1 (by simp)
  eq := by
    rw [he]
    exact pair_two_eq_iff.2 ⟨Real.cos_zero, Real.cos_pi⟩
  planeDet_eq_zero := by
    show planeDet (deriv (circleAt 0 0) 0) (deriv (circleAt (g e) 0) pi) = 0
    simp [planeDet, Diagram.PlaneCurve.deriv_circleAt]
  injective_fderiv := by
    have hf : (fun x : ℝ × ℝ × ℝ => (pair (g x.1) 0 x.2.1 - pair (g x.1) 1 x.2.2,
        planeDet (deriv (pair (g x.1) 0) x.2.1) (deriv (pair (g x.1) 1) x.2.2))) =
        fun x => (!₂[cos x.2.1 - (g x.1 + cos x.2.2), sin x.2.1 - sin x.2.2],
          cos x.2.1 * sin x.2.2 - sin x.2.1 * cos x.2.2) := by
      funext x
      refine Prod.ext (vec_ext ?_ ?_) ?_
      · simp [pair, circlesAt, circleAt]
      · simp [pair, circlesAt, circleAt]
      · show planeDet (deriv (circleAt 0 0) x.2.1) (deriv (circleAt (g x.1) 0) x.2.2) = _
        simp [planeDet, Diagram.PlaneCurve.deriv_circleAt]
        ring
    rw [hf]
    refine injective_fderiv_of ?_ ?_
    · refine DifferentiableAt.prodMk ?_ ?_
      · rw [differentiableAt_euclidean]
        intro i
        have h1 : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => g x.1) (e, 0, pi) :=
          DifferentiableAt.comp (e, (0 : ℝ), pi) hg.differentiableAt differentiableAt_fst
        fin_cases i
        · exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ => cos x.2.1) (e, 0, pi)).sub
            (h1.add (by fun_prop))
        · exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ =>
            sin x.2.1 - sin x.2.2) (e, 0, pi))
      · fun_prop
    · rintro ⟨a, b, c⟩ h
      have hl : ∀ x y : ℝ, HasDerivAt (fun r : ℝ => x + r * y) y 0 := fun x y => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
      have h0 : HasDerivAt (fun r => cos (0 + r * b) - (g (e + r * a) + cos (pi + r * c))) 0 0 :=
        Knot.hasDerivAt_euclidean_iff.1 h.fst 0
      have h1 : HasDerivAt (fun r => sin (0 + r * b) - sin (pi + r * c)) 0 0 :=
        Knot.hasDerivAt_euclidean_iff.1 h.fst 1
      have h2 : HasDerivAt (fun r => cos (0 + r * b) * sin (pi + r * c) -
        sin (0 + r * b) * cos (pi + r * c)) 0 0 := h.snd
      have ha : HasDerivAt (fun r : ℝ => g (e + r * a)) (g' * a) 0 :=
        HasDerivAt.comp (0 : ℝ) (by simpa using hg) (hl e a)
      have k0 := h0.unique (((hl 0 b).cos).sub (ha.add (hl pi c).cos))
      have k1 := h1.unique ((hl 0 b).sin.sub (hl pi c).sin)
      have k2 := h2.unique (((hl 0 b).cos.mul (hl pi c).sin).sub ((hl 0 b).sin.mul (hl pi c).cos))
      simp only [zero_mul, add_zero, Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi,
        neg_zero] at k0 k1 k2
      have ha : a = 0 := (mul_eq_zero.1 (by linarith)).resolve_left hg'
      rw [ha, show b = 0 by linarith, show c = 0 by linarith]
      rfl
  deriv_ne_zero k r := Diagram.PlaneCurve.deriv_circleAt_ne_zero _ _ r
  sameParam_of_planeDet_eq_zero k l r r' h hne _ := by
    simp only [he] at h
    have hkl : k ≠ l := by
      rintro rfl
      exact hne ⟨rfl, Diagram.PlaneCurve.circleAt_injective h⟩
    rcases (by omega : k = 0 ∧ l = 1 ∨ k = 1 ∧ l = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := pair_two_eq_iff.1 h
      exact Or.inl ⟨⟨rfl, exists_int_of_cos (one_pow 2) Real.cos_zero h1⟩,
        ⟨rfl, exists_int_of_cos (by norm_num) Real.cos_pi h2⟩⟩
    · obtain ⟨h1, h2⟩ := pair_two_eq_iff.1 h.symm
      exact Or.inr ⟨⟨rfl, exists_int_of_cos (by norm_num) Real.cos_pi h2⟩,
        ⟨rfl, exists_int_of_cos (one_pow 2) Real.cos_zero h1⟩⟩
  no_triple := Diagram.PlaneCurve.no_triple_of_two fun i _ _ =>
    Diagram.PlaneCurve.circleAt_injective

/-! ### Three circles -/

/-- Three unit circles: the first two cross at the origin and at the point `(1, 1)`, and the centre
of the third is `-v (3/5, 4/5)`. -/
noncomputable def three (v : ℝ) : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  circlesAt ![(1, 0), (0, 1), (-(3 / 5 * v), -(4 / 5 * v))]

/-- The distances of the centres of the three circles. -/
theorem sqDist_three {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 11 / 10) (i j : Fin 3) (hij : i ≠ j) :
    sqDist (![(1, 0), (0, 1), (-(3 / 5 * v), -(4 / 5 * v))] i)
        (![(1, 0), (0, 1), (-(3 / 5 * v), -(4 / 5 * v))] j) ≠ 0 ∧
      sqDist (![(1, 0), (0, 1), (-(3 / 5 * v), -(4 / 5 * v))] i)
        (![(1, 0), (0, 1), (-(3 / 5 * v), -(4 / 5 * v))] j) ≠ 4 := by
  have key : ∀ p q : ℝ × ℝ, sqDist p q = sqDist q p := fun p q => by
    rw [sqDist, sqDist]
    ring
  have h01 : sqDist (1, 0) (0, 1) = 2 := by
    rw [sqDist]
    norm_num
  have h02 : sqDist (1, 0) (-(3 / 5 * v), -(4 / 5 * v)) = 1 + 6 / 5 * v + v ^ 2 := by
    rw [sqDist]
    ring
  have h12 : sqDist (0, 1) (-(3 / 5 * v), -(4 / 5 * v)) = 1 + 8 / 5 * v + v ^ 2 := by
    rw [sqDist]
    ring
  have b02 : 1 + 6 / 5 * v + v ^ 2 ≠ 0 ∧ 1 + 6 / 5 * v + v ^ 2 ≠ 4 := by
    constructor <;> intro h <;> nlinarith
  have b12 : 1 + 8 / 5 * v + v ^ 2 ≠ 0 ∧ 1 + 8 / 5 * v + v ^ 2 ≠ 4 := by
    constructor <;> intro h <;> nlinarith
  have b01 : (2 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 4 := by norm_num
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01 ▸ b01
  · exact h02 ▸ b02
  · exact key (1, 0) (0, 1) ▸ h01 ▸ b01
  · exact absurd rfl hij
  · exact h12 ▸ b12
  · exact key (1, 0) _ ▸ h02 ▸ b02
  · exact key (0, 1) _ ▸ h12 ▸ b12
  · exact absurd rfl hij

/-- The three circles have a common point only for `v = 1`, and then it is the origin. -/
theorem three_common {v s t r : ℝ} (hv : 0 < v) (h : three v 0 s = three v 1 t)
    (h' : three v 1 t = three v 2 r) :
    v = 1 ∧ cos s = -1 ∧ sin t = -1 ∧ cos r = 3 / 5 ∧ sin r = 4 / 5 := by
  obtain ⟨h1, h2⟩ : 1 + cos s = 0 + cos t ∧ 0 + sin s = 1 + sin t := circleAt_eq_iff.1 h
  obtain ⟨h3, h4⟩ : 0 + cos t = -(3 / 5 * v) + cos r ∧ 1 + sin t = -(4 / 5 * v) + sin r :=
    circleAt_eq_iff.1 h'
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  have hr := Real.sin_sq_add_cos_sq r
  have h5 : sin t = cos s := by
    rw [show cos t = 1 + cos s by linarith] at ht
    rw [show sin s = 1 + sin t by linarith] at hs
    linarith
  have h6 : (1 + cos s) * cos s = 0 := by
    rw [show cos t = 1 + cos s by linarith, h5] at ht
    linarith
  rcases mul_eq_zero.1 h6 with h7 | h7
  · have h8 : cos s = -1 := by linarith
    have h9 : cos r = 3 / 5 * v := by linarith
    have h10 : sin r = 4 / 5 * v := by linarith
    have h11 : v = 1 := by
      rw [h9, h10] at hr
      nlinarith
    exact ⟨h11, h8, by linarith, by rw [h9, h11, mul_one], by rw [h10, h11, mul_one]⟩
  · have h9 : cos r = 1 + 3 / 5 * v := by linarith
    have := Real.cos_le_one r
    linarith

/-- A point on all three circles exists only for `v = 1`, and then it is the origin. -/
theorem three_common' {v : ℝ} (hv : 0 < v) {x : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, ∃ t, three v i t = x) : v = 1 ∧ x = 0 := by
  obtain ⟨s, hs⟩ := h 0
  obtain ⟨t, ht⟩ := h 1
  obtain ⟨r, hr⟩ := h 2
  obtain ⟨h1, h2, h3, -⟩ := three_common hv (hs.trans ht.symm) (ht.trans hr.symm)
  have h4 := Real.sin_sq_add_cos_sq s
  have h5 : sin s = 0 := by rw [h2] at h4; nlinarith
  refine ⟨h1, hs ▸ vec_ext ?_ ?_⟩
  · show 1 + cos s = 0
    rw [h2]
    ring
  · show 0 + sin s = 0
    rw [h5, add_zero]

/-- Three different indices of three are all of them. -/
theorem forall_of_ne {p : Fin 3 → Prop} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : p i) (hj : p j) (hk : p k) (l : Fin 3) : p l := by
  rcases (by omega : l = i ∨ l = j ∨ l = k) with rfl | rfl | rfl
  exacts [hi, hj, hk]

/-- The three circles are in general position for `0 < v ≤ 11/10`, `v ≠ 1`. -/
theorem isGeneric_three {v : ℝ} (hv : 0 < v) (hv' : v ≤ 11 / 10) (hv1 : v ≠ 1) :
    Reidemeister.IsGeneric (2 * pi) (three v) := by
  refine isGeneric_circlesAt (fun i j hij => sqDist_three hv.le hv' i j hij) ?_
  intro i j k s t r hij hjk hik h h'
  exact hv1 (three_common' hv (x := three v i s)
    (forall_of_ne (p := fun l => ∃ q, three v l q = three v i s) hij hjk hik ⟨s, rfl⟩ ⟨t, h.symm⟩
      ⟨r, (h.trans h').symm⟩)).1

/-- The parameter of the third circle at the origin. -/
theorem cos_arccos_three_fifths : cos (Real.arccos (3 / 5)) = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

/-- The parameter of the third circle at the origin. -/
theorem sin_arccos_three_fifths : sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- For `v = 1` the three circles pass through the origin. -/
theorem three_one_eq_zero : three 1 0 pi = 0 ∧ three 1 1 (-(pi / 2)) = 0 ∧
    three 1 2 (Real.arccos (3 / 5)) = 0 := by
  refine ⟨vec_ext ?_ ?_, vec_ext ?_ ?_, vec_ext ?_ ?_⟩
  · show 1 + cos pi = 0
    rw [Real.cos_pi]; ring
  · show 0 + sin pi = 0
    rw [Real.sin_pi]; ring
  · show 0 + cos (-(pi / 2)) = 0
    rw [Real.cos_neg, Real.cos_pi_div_two]; ring
  · show 1 + sin (-(pi / 2)) = 0
    rw [Real.sin_neg, Real.sin_pi_div_two]; ring
  · show -(3 / 5 * 1) + cos (Real.arccos (3 / 5)) = 0
    rw [cos_arccos_three_fifths]; ring
  · show -(4 / 5 * 1) + sin (Real.arccos (3 / 5)) = 0
    rw [sin_arccos_three_fifths]; ring

/-- **Three circles that meet.**  When the third circle moves across the crossing of the two others
with nonzero speed, the three circles pass through a triple point. -/
theorem isTripleTime_three {g : ℝ → ℝ} {g' e : ℝ} (hg : HasDerivAt g g' e) (hg' : g' ≠ 0)
    (he : g e = 1) : Diagram.IsTripleTime (fun u => three (g u)) e 0 1 2 pi (-(pi / 2))
      (Real.arccos (3 / 5)) where
  not_sameParam₁₂ h := absurd h.1 (by decide)
  not_sameParam₁₃ h := absurd h.1 (by decide)
  not_sameParam₂₃ h := absurd h.1 (by decide)
  eq₁₂ := by rw [he, three_one_eq_zero.1, three_one_eq_zero.2.1]
  eq₂₃ := by rw [he, three_one_eq_zero.2.1, three_one_eq_zero.2.2]
  injective_fderiv := by
    have hf : (fun x : ℝ × ℝ × ℝ × ℝ => (three (g x.1) 0 x.2.1 - three (g x.1) 1 x.2.2.1,
        three (g x.1) 1 x.2.2.1 - three (g x.1) 2 x.2.2.2)) =
        fun x => (!₂[1 + cos x.2.1 - cos x.2.2.1, sin x.2.1 - (1 + sin x.2.2.1)],
          !₂[cos x.2.2.1 + 3 / 5 * g x.1 - cos x.2.2.2,
            1 + sin x.2.2.1 + 4 / 5 * g x.1 - sin x.2.2.2]) := by
      funext x
      refine Prod.ext (vec_ext ?_ ?_) (vec_ext ?_ ?_)
      · simp [three, circlesAt, circleAt]
      · simp [three, circlesAt, circleAt]
      · simp [three, circlesAt, circleAt]
        ring
      · simp [three, circlesAt, circleAt]
        ring
    rw [hf]
    have hr1 := cos_arccos_three_fifths
    have hr2 := sin_arccos_three_fifths
    set ρ := Real.arccos (3 / 5)
    refine injective_fderiv_of ?_ ?_
    · have h1 : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ × ℝ => g x.1) (e, pi, -(pi / 2), ρ) :=
        DifferentiableAt.comp (e, pi, -(pi / 2), ρ) hg.differentiableAt differentiableAt_fst
      refine DifferentiableAt.prodMk ?_ ?_
      · rw [differentiableAt_euclidean]
        intro i
        fin_cases i
        · exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
            1 + cos x.2.1 - cos x.2.2.1) (e, pi, -(pi / 2), ρ))
        · exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
            sin x.2.1 - (1 + sin x.2.2.1)) (e, pi, -(pi / 2), ρ))
      · rw [differentiableAt_euclidean]
        intro i
        fin_cases i
        · exact ((by fun_prop : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ × ℝ => cos x.2.2.1)
            (e, pi, -(pi / 2), ρ)).add (h1.const_mul (3 / 5))).sub (by fun_prop)
        · exact ((by fun_prop : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℝ × ℝ => 1 + sin x.2.2.1)
            (e, pi, -(pi / 2), ρ)).add (h1.const_mul (4 / 5))).sub (by fun_prop)
    · rintro ⟨a, b, c, d⟩ h
      have hl : ∀ x y : ℝ, HasDerivAt (fun r : ℝ => x + r * y) y 0 := fun x y => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
      have h0 : HasDerivAt (fun r => 1 + cos (pi + r * b) - cos (-(pi / 2) + r * c)) 0 0 :=
        Knot.hasDerivAt_euclidean_iff.1 h.fst 0
      have h1 : HasDerivAt (fun r => sin (pi + r * b) - (1 + sin (-(pi / 2) + r * c))) 0 0 :=
        Knot.hasDerivAt_euclidean_iff.1 h.fst 1
      have h2 : HasDerivAt (fun r => cos (-(pi / 2) + r * c) + 3 / 5 * g (e + r * a) -
          cos (ρ + r * d)) 0 0 := by
        have h3 : HasDerivAt (fun r => (!₂[cos (-(pi / 2) + r * c) + 3 / 5 * g (e + r * a) -
          cos (ρ + r * d), 1 + sin (-(pi / 2) + r * c) + 4 / 5 * g (e + r * a) -
            sin (ρ + r * d)] : EuclideanSpace ℝ (Fin 2))) 0 0 := h.snd
        exact Knot.hasDerivAt_euclidean_iff.1 h3 0
      have h3 : HasDerivAt (fun r => 1 + sin (-(pi / 2) + r * c) + 4 / 5 * g (e + r * a) -
          sin (ρ + r * d)) 0 0 := by
        have h3 : HasDerivAt (fun r => (!₂[cos (-(pi / 2) + r * c) + 3 / 5 * g (e + r * a) -
          cos (ρ + r * d), 1 + sin (-(pi / 2) + r * c) + 4 / 5 * g (e + r * a) -
            sin (ρ + r * d)] : EuclideanSpace ℝ (Fin 2))) 0 0 := h.snd
        exact Knot.hasDerivAt_euclidean_iff.1 h3 1
      have ha : HasDerivAt (fun r : ℝ => g (e + r * a)) (g' * a) 0 :=
        HasDerivAt.comp (0 : ℝ) (by simpa using hg) (hl e a)
      have k0 := h0.unique (((hl pi b).cos.const_add 1).sub (hl (-(pi / 2)) c).cos)
      have k1 := h1.unique ((hl pi b).sin.sub ((hl (-(pi / 2)) c).sin.const_add 1))
      have k2 := h2.unique (((hl (-(pi / 2)) c).cos.add (ha.const_mul (3 / 5))).sub (hl ρ d).cos)
      have k3 := h3.unique ((((hl (-(pi / 2)) c).sin.const_add 1).add
        (ha.const_mul (4 / 5))).sub (hl ρ d).sin)
      simp only [zero_mul, add_zero, Real.sin_pi, Real.cos_pi, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_two, Real.cos_pi_div_two, hr1, hr2] at k0 k1 k2 k3
      have hc : c = 0 := by linarith
      have hb : b = 0 := by linarith
      have hd : d = 0 := by subst hc; linarith
      have ha : a = 0 := (mul_eq_zero.1 (by subst hc hd; linarith)).resolve_left hg'
      rw [ha, hb, hc, hd]
      rfl
  deriv_ne_zero l q := Diagram.PlaneCurve.deriv_circleAt_ne_zero _ _ q
  transversal l m q q' h hne := by
    simp only [he] at h ⊢
    exact transversal_circlesAt
      (fun i j hij => sqDist_three zero_le_one (by norm_num) i j hij) h hne
  sameParam_of_eq l q h := by
    simp only [he] at h
    have h0 := three_one_eq_zero
    have h1 : ∀ i s t, three 1 i s = three 1 i t → SameParam i i s t := fun i s t h =>
      ⟨rfl, Diagram.PlaneCurve.circleAt_injective h⟩
    fin_cases l
    · exact Or.inl (h1 0 pi q h.symm)
    · exact Or.inr (Or.inl (h1 1 _ q ((h0.2.1.trans h0.1.symm).trans h.symm)))
    · exact Or.inr (Or.inr (h1 2 _ q ((h0.2.2.trans h0.1.symm).trans h.symm)))
  eq_of_triple l m o q q' q'' h h' hlm hmo hlo := by
    simp only [he] at h h' ⊢
    rw [three_one_eq_zero.1]
    exact (three_common' one_pos (x := three 1 l q)
      (forall_of_ne (p := fun i => ∃ t, three 1 i t = three 1 l q) (ne_of_not_sameParam h hlm)
        (ne_of_not_sameParam h' hmo) (ne_of_not_sameParam (h.trans h') hlo) ⟨q, rfl⟩ ⟨q', h.symm⟩
        ⟨q'', (h.trans h').symm⟩)).2

end Published3.MovingCircles
