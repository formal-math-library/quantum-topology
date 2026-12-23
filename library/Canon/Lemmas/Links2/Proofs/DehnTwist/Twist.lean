/-
Twists along open annular bands as official Dehn twists.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.AnnularBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass

/-!
# Dehn twists along bands

The proofs twist a surface along an open annular band `e`, a map of the plane with period `1` in the
first variable: `e (x, s)` goes to `e (x + n h(s), s)`, where `h` rises from `0` to `1` between the
heights `-1/2` and `1/2`.  An official Dehn twist turns a closed annulus in the surface, with any
angle function.  The twists of the proofs are the official twists with the angle function that is
`h` up to scale.

## Main definitions

* `Published2.Links.DehnTwist.stepProfile`: this angle function.
* `Published2.Links.DehnTwist.middleBand`: the official band `ℝ / ℤ × [-3/2, 3/2]` in an open band.
* `Published2.Links.DehnTwist.openBand`: the open band inside an official band.

## Main results

* `Published2.Links.DehnTwist.annulusTwist_exp`: the model twists agree.
* `Published2.Links.DehnTwist.twist_eq`, `Published2.Links.DehnTwist.twist_openBand`: the twist of
  the proofs along an open band is the official twist along its closed part, and the official twist
  along a band is the twist of the proofs along the open band inside it.
* `Published2.Links.DehnTwist.exists_twistHomeomorph_eq_iff`: both notions give the same
  homeomorphisms.
-/

open Set Function
open scoped Manifold ContDiff
open Surface.AnnulusExtension

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand Profile)

/-- The angle function of the twists of the proofs, read on the unit interval. -/
def stepProfile : Profile where
  toFun t := Canon.Band.step (3 * (t - 1 / 2))
  contDiff := Canon.Band.contDiff_step.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))
  monotone s t h := Real.smoothTransition.monotone (by linarith)
  eq_zero := ⟨1 / 3, by norm_num, fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  eq_one := ⟨2 / 3, by norm_num, fun t ht => Real.smoothTransition.one_of_one_le (by linarith)⟩

/-- **The model twists agree.**  The official twist of the annulus `S¹ × [0, 1]` by `n` turns is, in
the coordinates `(x, s) ↦ (exp (2πi x), 1/2 + s/3)`, the model twist of the strip of the proofs. -/
theorem annulusTwist_exp (n : ℤ) (x : ℝ) (t : Icc (0 : ℝ) 1) :
    stepProfile.annulusTwist n (Circle.exp (2 * Real.pi * x), t) =
      (Circle.exp (2 * Real.pi * (Canon.Band.shear n (x, 3 * ((t : ℝ) - 1 / 2))).1), t) := by
  refine Prod.ext ?_ rfl
  change Circle.exp (2 * Real.pi * x) * Circle.exp (2 * Real.pi * Canon.Band.step _) ^ n =
    Circle.exp (2 * Real.pi * (x + n * Canon.Band.step _))
  rw [← Circle.exp_intCast_mul, ← Circle.exp_add]
  congr 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {e : ℝ × ℝ → S}

/-- The closed part `ℝ / ℤ × [-3/2, 3/2]` of an open band. -/
def middleBand (he : Canon.IsAnnularBand I e) : AnnularBand I S :=
  closedBand he (a := -(3 / 2)) (b := 3 / 2) (by norm_num)

/-- The closed part in the coordinates of the open band. -/
theorem middleBand_apply (he : Canon.IsAnnularBand I e) (x : ℝ) (t : Icc (0 : ℝ) 1) :
    middleBand he (Circle.exp (2 * Real.pi * x), t) = e (x, 3 * ((t : ℝ) - 1 / 2)) :=
  (closedBand_apply he _ x t).trans (congrArg e (Prod.ext rfl (by ring)))

/-- The twist along an open band is the twist along its closed part. -/
theorem twist_eq (he : Canon.IsAnnularBand I e) (n : ℤ) :
    Canon.Band.twist e n = (middleBand he).twist stepProfile n := by
  funext x
  by_cases hx : x ∈ range (middleBand he)
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
    have hp : p = (Circle.exp (2 * Real.pi * (u / (2 * Real.pi))), p.2) := Prod.ext
      (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hu]) rfl
    rw [AnnularBand.twist_apply, hp, annulusTwist_exp, middleBand_apply, middleBand_apply,
      Canon.Band.twist_apply he]
    rfl
  · rw [AnnularBand.twist_apply_of_notMem _ _ _ hx]
    by_cases hx' : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx'
      refine Canon.Band.twist_apply_of_notMem_Icc he n fun hq => hx ?_
      refine ⟨(Circle.exp (2 * Real.pi * q.1), ⟨q.2 / 3 + 1 / 2, by linarith [hq.1],
        by linarith [hq.2]⟩), (middleBand_apply he _ _).trans (congrArg e (Prod.ext rfl ?_))⟩
      change 3 * (q.2 / 3 + 1 / 2 - 1 / 2) = q.2
      ring
    · exact Canon.Band.twist_of_notMem hx' n

/-- A smooth function with positive derivative that is the identity on the negative half-line and
stays below `1`. -/
private theorem exists_bounded : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    (∀ x, ∃ d, 0 < d ∧ HasDerivAt f d x) ∧ (∀ x, f x < 1) ∧ (∀ x, x ≤ 0 → f x = x) ∧
      ∀ x, 0 < x → 0 < f x := by
  have hG : ∀ x, HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := fun x => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hD : ∀ x, 0 < 1 + x * expNegInvGlue x := fun x => by
    rcases lt_or_ge 0 x with h | h
    · have := mul_pos h (expNegInvGlue.pos_of_pos h)
      linarith
    · rw [expNegInvGlue.zero_of_nonpos h]
      norm_num
  have hE : ∀ x, 0 < x → expNegInvGlue x = Real.exp (-x⁻¹) := fun x h => by
    rw [expNegInvGlue, if_neg (not_le.2 h)]
  have key : ∀ x y g : ℝ, x * y = 1 →
      1 * (1 + x * g) - x * (1 * g + x * (y ^ 2 * g)) = 1 - g := fun x y g h => by
    linear_combination (-g * (x * y + 1)) * h
  refine ⟨fun x => x / (1 + x * expNegInvGlue x), ?_, fun x => ?_, fun x => ?_, fun x h => ?_,
    fun x h => div_pos h (hD x)⟩
  · exact contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff))
      fun x => (hD x).ne'
  · have h := (hasDerivAt_id x).div (((hasDerivAt_id x).mul (hG x)).const_add 1) (hD x).ne'
    have h' : HasDerivAt (fun x => x / (1 + x * expNegInvGlue x))
      ((1 * (1 + x * expNegInvGlue x) -
        x * (1 * expNegInvGlue x + x * (x⁻¹ ^ 2 * expNegInvGlue x))) /
          (1 + x * expNegInvGlue x) ^ 2) x := h
    refine ⟨_, ?_, h'⟩
    refine div_pos ?_ (pow_pos (hD x) 2)
    rcases lt_or_ge 0 x with h0 | h0
    · rw [key x x⁻¹ _ (mul_inv_cancel₀ h0.ne'), hE x h0]
      exact sub_pos.2 ((Real.exp_lt_exp.2 (neg_lt_zero.2 (inv_pos.2 h0))).trans_eq Real.exp_zero)
    · rw [expNegInvGlue.zero_of_nonpos h0]
      norm_num
  · change x / (1 + x * expNegInvGlue x) < 1
    rw [div_lt_one (hD x)]
    rcases lt_or_ge 0 x with h0 | h0
    · have h1 := Real.add_one_lt_exp (neg_ne_zero.2 (inv_ne_zero h0.ne'))
      have h2 := mul_lt_mul_of_pos_left h1 h0
      rw [mul_add, mul_neg, mul_inv_cancel₀ h0.ne', mul_one] at h2
      rw [hE x h0]
      linarith
    · rw [expNegInvGlue.zero_of_nonpos h0]
      linarith
  · change x / (1 + x * expNegInvGlue x) = x
    rw [expNegInvGlue.zero_of_nonpos h, mul_zero, add_zero, div_one]

private theorem exists_height : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ v, 0 < deriv σ v) ∧
    (∀ v, σ v ∈ Ioo (0 : ℝ) 1) ∧ ∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), σ v = 1 / 2 + v / 3 := by
  obtain ⟨f, hf, hd, h1, h0, hp⟩ := exists_bounded
  refine ⟨fun v => 1 / 3 - f (-1 - f (v - 1 / 2)) / 3, ?_, fun v => ?_, fun v => ⟨?_, ?_⟩,
    fun v hv => ?_⟩
  · exact contDiff_const.sub ((hf.comp (contDiff_const.sub
      (hf.comp (contDiff_id.sub contDiff_const)))).div_const 3)
  · obtain ⟨a, ha, hfa⟩ := hd (v - 1 / 2)
    obtain ⟨b, hb, hfb⟩ := hd (-1 - f (v - 1 / 2))
    have h : HasDerivAt (fun v => 1 / 3 - f (-1 - f (v - 1 / 2)) / 3)
        (-(b * -(a * 1) / 3)) v :=
      ((hfb.comp v ((hfa.comp v ((hasDerivAt_id v).sub_const (1 / 2))).const_sub
        (-1))).div_const 3).const_sub (1 / 3)
    rw [h.deriv]
    have := mul_pos hb ha
    linarith
  · change 0 < 1 / 3 - f (-1 - f (v - 1 / 2)) / 3
    have := h1 (-1 - f (v - 1 / 2))
    linarith
  · change 1 / 3 - f (-1 - f (v - 1 / 2)) / 3 < 1
    have := h1 (v - 1 / 2)
    rcases lt_or_ge 0 (-1 - f (v - 1 / 2)) with h2 | h2
    · have := hp _ h2
      linarith
    · have := h0 _ h2
      linarith
  · change 1 / 3 - f (-1 - f (v - 1 / 2)) / 3 = 1 / 2 + v / 3
    rw [h0 (v - 1 / 2) (by linarith [hv.2]), h0 (-1 - (v - 1 / 2)) (by linarith [hv.1])]
    ring

/-- The height in an official band of the circle at height `v` of the open band inside it. -/
private def height : ℝ → ℝ := exists_height.choose

private theorem contDiff_height : ContDiff ℝ ∞ height := exists_height.choose_spec.1

private theorem deriv_height_pos (v : ℝ) : 0 < deriv height v :=
  exists_height.choose_spec.2.1 v

private theorem height_mem (v : ℝ) : height v ∈ Ioo (0 : ℝ) 1 :=
  exists_height.choose_spec.2.2.1 v

private theorem height_eq {v : ℝ} (hv : v ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    height v = 1 / 2 + v / 3 :=
  exists_height.choose_spec.2.2.2 v hv

/-- The coordinates of the open annulus inside the closed annulus. -/
private def chart (q : ℝ × ℝ) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp (2 * Real.pi * q.1), ⟨height q.2, Ioo_subset_Icc_self (height_mem q.2)⟩)

/-- The open annulus inside an official band, as an open band of the proofs. -/
def openBand (b : AnnularBand I S) (q : ℝ × ℝ) : S :=
  b (chart q)

/-- The open annulus inside an official band is an open band of the proofs. -/
theorem isAnnularBand_openBand (b : AnnularBand I S) : Canon.IsAnnularBand I (openBand b) :=
  isAnnularBand_comp b (σ := fun v => ⟨height v, Ioo_subset_Icc_self (height_mem v)⟩)
    contDiff_height deriv_height_pos

/-- At the heights between `-1/2` and `1/2` the open annulus inside an official band is the middle
third of the band. -/
theorem openBand_apply (b : AnnularBand I S) (x : ℝ) {v : ℝ}
    (hv : v ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : openBand b (x, v) =
      b (Circle.exp (2 * Real.pi * x), projIcc 0 1 zero_le_one (1 / 2 + v / 3)) :=
  congrArg b (Prod.ext rfl (Subtype.ext ((height_eq hv).trans
    (congrArg Subtype.val (projIcc_of_mem zero_le_one (x := 1 / 2 + v / 3)
      ⟨by linarith [hv.1], by linarith [hv.2]⟩)).symm)))

/-- The core of the open annulus inside an official band is the core of the band. -/
theorem openBand_zero (b : AnnularBand I S) (x : ℝ) :
    openBand b (x, 0) = b.core (Circle.exp (2 * Real.pi * x)) :=
  congrArg b (Prod.ext rfl (Subtype.ext (by
    change height 0 = 1 / 2
    rw [height_eq ⟨by norm_num, by norm_num⟩]
    norm_num)))

/-- The twist of the proofs along the open annulus inside an official band is the official twist
along the band. -/
theorem twist_openBand (b : AnnularBand I S) (n : ℤ) :
    Canon.Band.twist (openBand b) n = b.twist stepProfile n := by
  have hb := isAnnularBand_openBand b
  have hmono : StrictMono height := strictMono_of_deriv_pos deriv_height_pos
  have hstep : ∀ v, Canon.Band.step (3 * (height v - 1 / 2)) = Canon.Band.step v := fun v => by
    rcases lt_or_ge v (-(1 / 2)) with h | h
    · have := hmono h
      rw [height_eq ⟨le_rfl, by norm_num⟩] at this
      rw [Canon.Band.step, Canon.Band.step, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    rcases lt_or_ge (1 / 2) v with h' | h'
    · have := hmono h'
      rw [height_eq ⟨by norm_num, le_rfl⟩] at this
      rw [Canon.Band.step, Canon.Band.step, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    · rw [height_eq ⟨h, h'⟩]
      congr 1
      ring
  funext x
  by_cases hx : x ∈ range (openBand b)
  · obtain ⟨q, rfl⟩ := hx
    rw [Canon.Band.twist_apply hb]
    change b (chart (Canon.Band.shear n q)) = b.twist stepProfile n (b (chart q))
    rw [AnnularBand.twist_apply, chart, chart, annulusTwist_exp]
    simp only [Canon.Band.shear, hstep]
  · rw [Canon.Band.twist_of_notMem hx]
    by_cases hx' : x ∈ range b
    · obtain ⟨p, rfl⟩ := hx'
      rw [AnnularBand.twist_apply]
      refine congrArg b (Prod.ext ?_ rfl)
      have hp : ∃ m : ℤ, stepProfile p.2 = m := by
        refine Canon.Band.exists_step_eq fun hq => hx ?_
        obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
        refine ⟨(u / (2 * Real.pi), 3 * ((p.2 : ℝ) - 1 / 2)), congrArg b (Prod.ext ?_
          (Subtype.ext ?_))⟩
        · change Circle.exp (2 * Real.pi * (u / (2 * Real.pi))) = p.1
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hu]
        · change height (3 * ((p.2 : ℝ) - 1 / 2)) = p.2
          rw [height_eq hq]
          ring
      obtain ⟨m, hm⟩ := hp
      change p.1 = p.1 * Circle.exp (2 * Real.pi * stepProfile p.2) ^ n
      rw [hm, mul_comm (2 * Real.pi), Circle.exp_int_mul_two_pi, one_zpow, mul_one]
    · exact (b.twist_apply_of_notMem _ _ hx').symm

variable [I.Boundaryless]

/-- The homeomorphism that the proofs call the twist along an open band is the official twist along
its closed part. -/
theorem twistHomeomorph_eq (he : Canon.IsAnnularBand I e) (n : ℤ) :
    Canon.Band.twistHomeomorph he n = (middleBand he).twist stepProfile n :=
  Homeomorph.ext (congrFun (twist_eq he n))

/-- **The twists along bands agree.** A homeomorphism of the surface is the twist by `n` turns along
an open band in the sense of the proofs exactly when it is the official twist by `n` turns along an
annular band, with the angle function of the proofs. -/
theorem exists_twistHomeomorph_eq_iff (F : S ≃ₜ S) (n : ℤ) :
    (∃ (e : ℝ × ℝ → S) (he : Canon.IsAnnularBand I e), Canon.Band.twistHomeomorph he n = F) ↔
      ∃ b : AnnularBand I S, b.twist stepProfile n = F :=
  ⟨fun ⟨_, he, h⟩ => ⟨middleBand he, (twistHomeomorph_eq he n).symm.trans h⟩,
    fun ⟨b, h⟩ => ⟨openBand b, isAnnularBand_openBand b,
      (Homeomorph.ext (congrFun (twist_openBand b n))).trans h⟩⟩

end Published2.Links.DehnTwist
