/-
Lemmas only: explicit tori in the unit cotangent bundle of Euclidean three-space.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.KnotContact.Oval
import Canon.Lemmas.Manifold.TorusDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tori over the round circle

The torus `roundTorus` of the unit conormals of the round circle is a Legendrian torus.  The other
tori of this file miss one of its properties each.  Nothing here uses the notion of a Legendrian
embedding.

## Main definitions

* `FurtherProofs.ConormalTorus.roundTorus`: over `z` the covectors that `w` turns from the radial
  to the vertical one.
* `FurtherProofs.ConormalTorus.turnedTorus σ`: the same with the circle run through by `σ`.
* `FurtherProofs.ConormalTorus.longTorus`: the same with covectors of length two.
* `FurtherProofs.ConormalTorus.planarTorus`: all unit covectors of the plane over the circle.
-/

open scoped ContDiff Manifold RealInnerProductSpace

open KnotContact Real

noncomputable section

namespace FurtherProofs.ConormalTorus

/-- The unit conormals of the round circle: over `z` the covectors that `w` turns from the radial
to the vertical one. -/
def roundTorus (x : Circle × Circle) : Phase :=
  (!₂[(x.1 : ℂ).re, (x.1 : ℂ).im, 0],
    !₂[(x.2 : ℂ).re * (x.1 : ℂ).re, (x.2 : ℂ).re * (x.1 : ℂ).im, (x.2 : ℂ).im])

/-- A map given by smooth functions as coordinates is smooth. -/
theorem contMDiff_vec {f g h f' g' h' : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hf' : ContDiff ℝ ∞ f') (hg' : ContDiff ℝ ∞ g')
    (hh' : ContDiff ℝ ∞ h') : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞
      fun x : Circle × Circle => ((!₂[f (x.1, x.2), g (x.1, x.2), h (x.1, x.2)],
        !₂[f' (x.1, x.2), g' (x.1, x.2), h' (x.1, x.2)]) : Phase) := by
  have key {f g h : ℂ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ fun x => (!₂[f x, g x, h x] : Space) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> assumption
  exact Manifold.contMDiff_torus (g := fun x => ((!₂[f x, g x, h x], !₂[f' x, g' x, h' x]) : Phase))
    ((key hf hg hh).prodMk (key hf' hg' hh'))

theorem contMDiff_roundTorus : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ roundTorus := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact contMDiff_vec (f := fun x => x.1.re) (g := fun x => x.1.im) (h := fun _ => 0)
    (f' := fun x => x.2.re * x.1.re) (g' := fun x => x.2.re * x.1.im) (h' := fun x => x.2.im)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- The coordinates of a point of the circle have square sum one. -/
theorem re_mul_self_add (z : Circle) : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  rw [← Complex.normSq_apply, Circle.normSq_coe]

theorem norm_roundTorus_snd (x : Circle × Circle) : ‖(roundTorus x).2‖ = 1 :=
  norm_vec_eq_one (by
    linear_combination (x.2 : ℂ).re ^ 2 * re_mul_self_add x.1 + re_mul_self_add x.2)

theorem roundTorus_injective : Function.Injective roundTorus := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  have h0 := congrArg (fun x : Phase => x.1 0) h
  have h1 := congrArg (fun x : Phase => x.1 1) h
  have h2 := congrArg (fun x : Phase => x.2 0) h
  have h3 := congrArg (fun x : Phase => x.2 1) h
  have h4 := congrArg (fun x : Phase => x.2 2) h
  simp only [roundTorus, Matrix.cons_val] at h0 h1 h2 h3 h4
  rw [← h0] at h2
  rw [← h1] at h3
  refine Prod.ext (Circle.ext (Complex.ext h0 h1)) (Circle.ext (Complex.ext ?_ h4))
  linear_combination ((w' : ℂ).re - (w : ℂ).re) * re_mul_self_add z + (z : ℂ).re * h2 +
    (z : ℂ).im * h3

/-- The derivative along the circle. -/
theorem hasDerivAt_roundTorus_fst (a b : ℝ) :
    HasDerivAt (fun s => roundTorus (Circle.exp s, Circle.exp b))
      ((!₂[-sin a, cos a, 0], !₂[cos b * -sin a, cos b * cos a, 0]) : Phase) a := by
  have h := ((hasDerivAt_vec (hasDerivAt_cos a) (hasDerivAt_sin a) (hasDerivAt_const a 0)).prodMk
    (hasDerivAt_vec ((hasDerivAt_cos a).const_mul (cos b)) ((hasDerivAt_sin a).const_mul (cos b))
      (hasDerivAt_const a (sin b))))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp [roundTorus, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The derivative along the circle of covectors. -/
theorem hasDerivAt_roundTorus_snd (a b : ℝ) :
    HasDerivAt (fun t => roundTorus (Circle.exp a, Circle.exp t))
      ((0, !₂[-sin b * cos a, -sin b * sin a, cos b]) : Phase) b := by
  have h := ((hasDerivAt_const b (!₂[cos a, sin a, 0] : Space)).prodMk
    (hasDerivAt_vec ((hasDerivAt_cos b).mul_const (cos a)) ((hasDerivAt_cos b).mul_const (sin a))
      (hasDerivAt_sin b)))
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp [roundTorus, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-! ### Other parametrisations of the circle -/

section Turned

/-- The round torus with the circle run through by `σ`. -/
def turnedTorus (σ : Circle → Circle) (x : Circle × Circle) : Phase := roundTorus (σ x.1, x.2)

variable {σ : Circle → Circle} {f f' : ℝ → ℝ}

theorem contMDiff_turnedTorus (hσ : ContMDiff (𝓡 1) (𝓡 1) ∞ σ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ (turnedTorus σ) :=
  contMDiff_roundTorus.comp ((hσ.comp contMDiff_fst).prodMk contMDiff_snd)

variable (hσ : ContMDiff (𝓡 1) (𝓡 1) ∞ σ) (hf : ∀ a, HasDerivAt f (f' a) a)
  (h : ∀ a, σ (Circle.exp a) = Circle.exp (f a))

include hf h in
theorem hasDerivAt_turnedTorus_fst (a b : ℝ) :
    HasDerivAt (fun s => turnedTorus σ (Circle.exp s, Circle.exp b))
      (f' a • ((!₂[-sin (f a), cos (f a), 0],
        !₂[cos b * -sin (f a), cos b * cos (f a), 0]) : Phase)) a := by
  simp only [turnedTorus, h]
  exact (hasDerivAt_roundTorus_fst (f a) b).scomp a (hf a)

include h in
theorem hasDerivAt_turnedTorus_snd (a b : ℝ) :
    HasDerivAt (fun t => turnedTorus σ (Circle.exp a, Circle.exp t))
      ((0, !₂[-sin b * cos (f a), -sin b * sin (f a), cos b]) : Phase) b := by
  simp only [turnedTorus, h]
  exact hasDerivAt_roundTorus_snd (f a) b

include hσ hf h in
/-- The form `p dq` vanishes, whatever `σ` is. -/
theorem inner_mfderiv_turnedTorus (x : Circle × Circle) (v : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    ⟪(turnedTorus σ x).2,
      (show Phase from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (turnedTorus σ) x v).1⟫ = 0 := by
  obtain ⟨z, w⟩ := x
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
  obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = w := ⟨_, Circle.exp_arg w⟩
  refine Manifold.forall_mfderiv_torus (contMDiff_turnedTorus hσ)
    (hasDerivAt_turnedTorus_fst hf h a b) (hasDerivAt_turnedTorus_snd h a b)
    (P := fun u : Phase => ⟪(turnedTorus σ (Circle.exp a, Circle.exp b)).2, u.1⟫ = 0)
    (fun s t => ?_) v
  simp only [turnedTorus, h, roundTorus, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero,
    real_inner_smul_right, inner_vec, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

include hσ hf h in
/-- The differential is injective where the speed of `σ` is not zero. -/
theorem injective_mfderiv_turnedTorus {a : ℝ} (ha : f' a ≠ 0) (w : Circle) :
    Function.Injective
      (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (turnedTorus σ) (Circle.exp a, w)) := by
  obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = w := ⟨_, Circle.exp_arg w⟩
  refine Manifold.injective_mfderiv_torus (contMDiff_turnedTorus hσ)
    (hasDerivAt_turnedTorus_fst hf h a b) (hasDerivAt_turnedTorus_snd h a b) fun s t e => ?_
  have h0 := congrArg (fun u : Phase => u.1 0) e
  have h1 := congrArg (fun u : Phase => u.1 1) e
  have h2 := congrArg (fun u : Phase => u.2 0) e
  have h3 := congrArg (fun u : Phase => u.2 1) e
  have h4 := congrArg (fun u : Phase => u.2 2) e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero, zero_add] at h0 h1 h2 h3 h4
  have hs : s * f' a = 0 := by
    linear_combination -sin (f a) * h0 + cos (f a) * h1 - s * f' a * sin_sq_add_cos_sq (f a)
  have ht : t = 0 := by
    linear_combination -sin b * cos (f a) * h2 - sin b * sin (f a) * h3 + cos b * h4 -
      t * sin b ^ 2 * sin_sq_add_cos_sq (f a) - t * sin_sq_add_cos_sq b
  exact ⟨(mul_eq_zero.1 hs).resolve_right ha, ht⟩

end Turned

theorem contMDiff_square : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z * z :=
  contMDiff_id.mul contMDiff_id

/-- Pauses at `1`: the point at the angle `a` goes to the one at `a - sin a`. -/
def pause (z : Circle) : Circle := z * Circle.exp (-(z : ℂ).im)

theorem contMDiff_pause : ContMDiff (𝓡 1) (𝓡 1) ∞ pause :=
  contMDiff_id.mul (contMDiff_circleExp.comp
    (Complex.imCLM.contDiff.neg.contMDiff.comp Manifold.contMDiff_circle_coe))

theorem pause_exp (a : ℝ) : pause (Circle.exp a) = Circle.exp (a - sin a) := by
  rw [pause, sub_eq_add_neg, Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem pause_injective : Function.Injective pause := by
  have hm : StrictMono fun a : ℝ => a - sin a := fun a b hab => by
    have hd : 0 < (b - a) / 2 := by linarith
    have h1 := (le_abs_self (sin ((b - a) / 2) * cos ((b + a) / 2))).trans_lt <|
      (abs_mul _ _).trans_lt <| (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans_lt
        (abs_sin_lt_abs hd.ne')
    rw [abs_of_pos hd] at h1
    linarith [sin_sub_sin b a]
  intro z w h
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
  obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = w := ⟨_, Circle.exp_arg w⟩
  rw [pause_exp, pause_exp, Circle.exp_eq_exp] at h
  obtain ⟨m, hm'⟩ := h
  refine Circle.exp_eq_exp.2 ⟨m, hm.injective ?_⟩
  simp only [sin_add_int_mul_two_pi]
  linarith

/-! ### Covectors of another length or direction -/

/-- The covectors of the round torus with twice their length. -/
def longTorus (x : Circle × Circle) : Phase := ((roundTorus x).1, (2 : ℝ) • (roundTorus x).2)

/-- Covectors are doubled. -/
def double : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Space Space).prod ((2 : ℝ) • ContinuousLinearMap.snd ℝ Space Space)

theorem double_injective : Function.Injective double := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :)
    (smul_right_injective Space (two_ne_zero : (2 : ℝ) ≠ 0) (congrArg Prod.snd h :))

theorem contMDiff_longTorus : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ longTorus :=
  double.contDiff.contMDiff.comp contMDiff_roundTorus

theorem mfderiv_longTorus (x : Circle × Circle) (v : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) longTorus x v =
      double (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) roundTorus x v) := by
  have h := mfderiv_comp x (I' := 𝓘(ℝ, Phase)) double.differentiableAt.mdifferentiableAt
    (contMDiff_roundTorus.mdifferentiable (by simp) x)
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact DFunLike.congr_fun h v

/-- All unit covectors of the plane at the points of the round circle. -/
def planarTorus (x : Circle × Circle) : Phase :=
  (!₂[(x.1 : ℂ).re, (x.1 : ℂ).im, 0], !₂[(x.2 : ℂ).re, (x.2 : ℂ).im, 0])

theorem contMDiff_planarTorus : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ planarTorus := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact contMDiff_vec (f := fun x => x.1.re) (g := fun x => x.1.im) (h := fun _ => 0)
    (f' := fun x => x.2.re) (g' := fun x => x.2.im) (h' := fun _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem norm_planarTorus_snd (x : Circle × Circle) : ‖(planarTorus x).2‖ = 1 :=
  norm_vec_eq_one (by linear_combination re_mul_self_add x.2)

theorem planarTorus_injective : Function.Injective planarTorus := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  exact Prod.ext
    (Circle.ext (Complex.ext (congrArg (fun x : Phase => x.1 0) h)
      (congrArg (fun x : Phase => x.1 1) h)))
    (Circle.ext (Complex.ext (congrArg (fun x : Phase => x.2 0) h)
      (congrArg (fun x : Phase => x.2 1) h)))

theorem hasDerivAt_planarTorus_fst (a b : ℝ) :
    HasDerivAt (fun s => planarTorus (Circle.exp s, Circle.exp b))
      ((!₂[-sin a, cos a, 0], 0) : Phase) a := by
  refine ((hasDerivAt_vec (hasDerivAt_cos a) (hasDerivAt_sin a) (hasDerivAt_const a 0)).prodMk
    (hasDerivAt_const a (!₂[cos b, sin b, 0] : Space))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  simp [planarTorus, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem hasDerivAt_planarTorus_snd (a b : ℝ) :
    HasDerivAt (fun t => planarTorus (Circle.exp a, Circle.exp t))
      ((0, !₂[-sin b, cos b, 0]) : Phase) b := by
  refine ((hasDerivAt_const b (!₂[cos a, sin a, 0] : Space)).prodMk (hasDerivAt_vec
    (hasDerivAt_cos b) (hasDerivAt_sin b) (hasDerivAt_const b 0))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  simp [planarTorus, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem injective_mfderiv_planarTorus (x : Circle × Circle) :
    Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) planarTorus x) := by
  obtain ⟨z, w⟩ := x
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
  obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = w := ⟨_, Circle.exp_arg w⟩
  refine Manifold.injective_mfderiv_torus contMDiff_planarTorus (hasDerivAt_planarTorus_fst a b)
    (hasDerivAt_planarTorus_snd a b) fun s t e => ?_
  have h0 := congrArg (fun u : Phase => u.1 0) e
  have h1 := congrArg (fun u : Phase => u.1 1) e
  have h2 := congrArg (fun u : Phase => u.2 0) e
  have h3 := congrArg (fun u : Phase => u.2 1) e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero, zero_add] at h0 h1 h2 h3
  constructor
  · linear_combination -sin a * h0 + cos a * h1 - s * sin_sq_add_cos_sq a
  · linear_combination -sin b * h2 + cos b * h3 - t * sin_sq_add_cos_sq b

end FurtherProofs.ConormalTorus
