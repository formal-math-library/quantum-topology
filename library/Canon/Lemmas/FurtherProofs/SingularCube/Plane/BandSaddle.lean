/-
A band between a circle and a strand in the plane.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Squeeze
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SimpleZeros
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Tubes

/-!
# A band between a circle and a strand

In suitable coordinates of the plane the two lines which a band joins are the branches of a
hyperbola.  Far away from the band one of them is closed to a circle.  The function of these curves
changes while the band grows.

## Main definitions

* `FurtherProofs.SingularCube.bandMap`: the coordinates.
* `FurtherProofs.SingularCube.bandProfile`: the square of the height of the curves.
* `FurtherProofs.SingularCube.bandSaddle`: the function of the curves.

## Main results

* `FurtherProofs.SingularCube.fderiv_bandSaddle_ne_zero`: the moving curves are smooth.
* `FurtherProofs.SingularCube.bandSaddle_eq_bandEquation`: near the band the function is that of
  the band.
-/

open Set Filter Function Manifold
open Real (smoothTransition)
open FloerTheory.BorderedUniqueness.Lower (deriv_smoothTransition_eq_zero)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### The coordinates -/

private theorem contDiff_sqrt : ContDiff ℝ ∞ fun w : ℂ => √(1 + w.im ^ 2) :=
  (contDiff_const.add (Complex.imCLM.contDiff.pow 2)).sqrt fun w => by positivity

/-- Coordinates of the plane in which the lines over `0` and `1` are the branches of a hyperbola. -/
def bandMap : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toFun w := ⟨(1 + w.re / √(1 + w.im ^ 2)) / 2, w.im⟩
  invFun z := ⟨(2 * z.re - 1) * √(1 + z.im ^ 2), z.im⟩
  left_inv w := Complex.ext (by
    have h : √(1 + w.im ^ 2) ≠ 0 := by positivity
    simp only
    field_simp
    ring) rfl
  right_inv z := Complex.ext (by
    have h : √(1 + z.im ^ 2) ≠ 0 := by positivity
    simp only
    field_simp
    ring) rfl
  contMDiff_toFun := (Complex.equivRealProdCLM.symm.contDiff.comp (((contDiff_const.add
    (Complex.reCLM.contDiff.div contDiff_sqrt fun w => by positivity)).div_const 2).prodMk
      Complex.imCLM.contDiff)).contMDiff
  contMDiff_invFun := (Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const).mul contDiff_sqrt).prodMk
      Complex.imCLM.contDiff)).contMDiff

theorem contDiff_bandMap : ContDiff ℝ ∞ bandMap := bandMap.contMDiff.contDiff

theorem bandMap_im (w : ℂ) : (bandMap w).im = w.im := rfl

theorem bandMap_re (w : ℂ) : (2 * (bandMap w).re - 1) * √(1 + w.im ^ 2) = w.re :=
  congrArg Complex.re (bandMap.symm_apply_apply w)

theorem bandMap_re_sq (w : ℂ) :
    (2 * (bandMap w).re - 1) ^ 2 * (1 + w.im ^ 2) = w.re ^ 2 := by
  rw [← bandMap_re w, mul_pow, Real.sq_sqrt (by positivity)]

/-! ### The curves -/

theorem hasDerivAt_smoothTransition {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => smoothTransition (f y)) (deriv smoothTransition (f x) * f') x :=
  (((smoothTransition.contDiff (n := 1)).differentiable (by simp) (f x)).hasDerivAt).comp x hf

/-- The square of the height of the curves. -/
def bandProfile (x : ℝ) : ℝ := (x ^ 2 - 1) * (1 - 2 * smoothTransition (-x - 20))

theorem contDiff_bandProfile : ContDiff ℝ ∞ bandProfile := by
  have hS := smoothTransition.contDiff (n := ⊤)
  unfold bandProfile
  fun_prop

theorem bandProfile_of_le {x : ℝ} (hx : -20 ≤ x) : bandProfile x = x ^ 2 - 1 := by
  rw [bandProfile, smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem bandProfile_le (x : ℝ) : bandProfile x ≤ x ^ 2 - 1 := by
  rcases le_or_gt (-20) x with h | h
  · exact (bandProfile_of_le h).le
  · have h1 := smoothTransition.nonneg (-x - 20)
    exact mul_le_of_le_one_right (by nlinarith) (by linarith)

/-- The profile has simple zeros. -/
theorem deriv_bandProfile_ne_zero {x : ℝ} (hx : bandProfile x = 0) : deriv bandProfile x ≠ 0 := by
  have h1 : HasDerivAt bandProfile (2 * x * (1 - 2 * smoothTransition (-x - 20)) +
      (x ^ 2 - 1) * (2 * deriv smoothTransition (-x - 20))) x := by
    have h2 := hasDerivAt_smoothTransition ((hasDerivAt_neg x).sub_const 20)
    refine (((hasDerivAt_pow 2 x).sub_const 1).mul ((h2.const_mul 2).const_sub 1)).congr_deriv ?_
    norm_num
  rw [h1.deriv]
  rcases mul_eq_zero.1 hx with h2 | h2
  · rw [h2, smoothTransition.zero_of_nonpos (by nlinarith)]
    intro h3
    have h4 : x = 0 := by linarith
    norm_num [h4] at h2
  · have h3 : x < -20 := by
      by_contra! h3
      rw [smoothTransition.zero_of_nonpos (by linarith)] at h2
      norm_num at h2
    rw [h2, mul_zero, zero_add]
    refine mul_ne_zero (by nlinarith) (mul_ne_zero two_ne_zero fun h4 => ?_)
    rcases smoothTransition_eq_zero_or_one h4 with h5 | h5 <;> norm_num [h5] at h2

/-- The function of the curves when the band has the size `c`. -/
def bandSaddle (c : ℝ) (w : ℂ) : ℝ := bandProfile w.re - w.im ^ 2 +
  2 * c * (smoothTransition (2 - w.re ^ 2) * smoothTransition (9 - w.im ^ 2))

theorem contDiff_bandSaddle {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => bandSaddle (γ p.1) p.2 := by
  have hS := smoothTransition.contDiff (n := ⊤)
  have hp := contDiff_bandProfile
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold bandSaddle
  fun_prop

/-- **The moving curves are smooth**, if the band does not stop growing when it has one half of its
size. -/
theorem fderiv_bandSaddle_ne_zero {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} {w : ℂ} (h0 : 0 ≤ γ t)
    (h1 : γ t = 1 / 2 → deriv γ t ≠ 0) (h : bandSaddle (γ t) w = 0) :
    fderiv ℝ (fun p : ℝ × ℂ => bandSaddle (γ p.1) p.2) (t, w) ≠ 0 := by
  intro hd
  have hd : HasFDerivAt (fun p : ℝ × ℂ => bandSaddle (γ p.1) p.2) (0 : ℝ × ℂ →L[ℝ] ℝ) (t, w) :=
    hd ▸ ((contDiff_bandSaddle hγ).differentiable (by simp) (t, w)).hasFDerivAt
  have hq := ((contDiff_bandProfile.differentiable (by simp)) w.re).hasDerivAt
  have hS {x : ℝ} (k : ℝ) := hasDerivAt_smoothTransition ((hasDerivAt_pow 2 x).const_sub k)
  have hv : HasDerivAt (fun v => bandSaddle (γ t) ⟨w.re, v⟩) _ w.im :=
    ((hasDerivAt_pow 2 w.im).const_sub (bandProfile w.re)).add
      (((hS 9).const_mul (smoothTransition (2 - w.re ^ 2))).const_mul (2 * γ t))
  have hx : HasDerivAt (fun x => bandSaddle (γ t) ⟨x, w.im⟩) _ w.re :=
    (hq.sub_const (w.im ^ 2)).add
      (((hS 2).mul_const (smoothTransition (9 - w.im ^ 2))).const_mul (2 * γ t))
  have ht : HasDerivAt (fun s => bandSaddle (γ s) w) _ t :=
    ((((hγ.differentiable (by simp)) t).hasDerivAt.const_mul 2).mul_const
      (smoothTransition (2 - w.re ^ 2) * smoothTransition (9 - w.im ^ 2))).const_add
        (bandProfile w.re - w.im ^ 2)
  have hv' := hv.unique (hd.comp_hasDerivAt (f := fun v : ℝ => (t, (⟨w.re, v⟩ : ℂ))) w.im
    ((hasDerivAt_const w.im t).prodMk (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_const w.im w.re).prodMk (hasDerivAt_id' w.im)))))
  have hx' := hx.unique (hd.comp_hasDerivAt (f := fun x : ℝ => (t, (⟨x, w.im⟩ : ℂ))) w.re
    ((hasDerivAt_const w.re t).prodMk (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' w.re).prodMk (hasDerivAt_const w.re w.im)))))
  have ht' := ht.unique (hd.comp_hasDerivAt (f := fun s : ℝ => (s, w)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w)))
  simp only [zero_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hv' hx' ht'
  have hS' (x : ℝ) : 0 ≤ deriv smoothTransition x := smoothTransition.monotone.deriv_nonneg
  have hv0 : w.im = 0 := by
    have h2 := mul_nonneg h0 (mul_nonneg (smoothTransition.nonneg (2 - w.re ^ 2))
      (hS' (9 - w.im ^ 2)))
    have h3 : w.im * (1 + 2 * (γ t * (smoothTransition (2 - w.re ^ 2) *
      deriv smoothTransition (9 - w.im ^ 2)))) = 0 := by linear_combination - hv' / 2
    exact (mul_eq_zero.1 h3).resolve_right (by positivity)
  have h9 : smoothTransition (9 - w.im ^ 2) = 1 :=
    smoothTransition.one_of_one_le (by norm_num [hv0])
  rw [bandSaddle, h9, mul_one, hv0] at h
  rw [h9, mul_one] at hx' ht'
  rcases le_or_gt (2 - w.re ^ 2) 0 with h2 | h2
  · rw [deriv_smoothTransition_eq_zero (.inl h2)] at hx'
    rw [smoothTransition.zero_of_nonpos h2] at h
    exact deriv_bandProfile_ne_zero (by linarith) (by linarith)
  have h3 : -20 < w.re := by nlinarith
  rw [bandProfile_of_le h3.le] at h
  have h4 : deriv bandProfile w.re = 2 * w.re := by
    have h5 : bandProfile =ᶠ[𝓝 w.re] fun x => x ^ 2 - 1 := by
      filter_upwards [lt_mem_nhds h3] with x hx using bandProfile_of_le hx.le
    rw [h5.deriv_eq]
    simp
  have h5 : 1 ≤ 2 - w.re ^ 2 := by
    nlinarith [mul_nonneg h0 (smoothTransition.nonneg (2 - w.re ^ 2))]
  rw [deriv_smoothTransition_eq_zero (.inr h5), h4] at hx'
  rw [smoothTransition.one_of_one_le h5] at h ht'
  have h6 : w.re = 0 := by linarith
  rw [h6] at h
  exact h1 (by linarith) (by linarith)

theorem contDiff_bandSaddle_const (c : ℝ) : ContDiff ℝ ∞ (bandSaddle c) :=
  (contDiff_bandSaddle (contDiff_const (c := c))).comp (contDiff_prodMk_right (0 : ℝ))

theorem fderiv_bandSaddle_const_ne_zero {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≠ 1 / 2) {w : ℂ}
    (hw : bandSaddle c w = 0) : fderiv ℝ (bandSaddle c) w ≠ 0 := fun h => by
  refine fderiv_bandSaddle_ne_zero (γ := fun _ => c) contDiff_const (t := 0) h0
    (fun h => (h1 h).elim) hw ?_
  have h2 : HasFDerivAt (bandSaddle c) (0 : ℂ →L[ℝ] ℝ) w :=
    h ▸ ((contDiff_bandSaddle_const c).differentiable (by simp) w).hasFDerivAt
  exact (HasFDerivAt.comp (f := Prod.snd) ((0 : ℝ), w) h2 hasFDerivAt_snd).fderiv.trans
    (ContinuousLinearMap.zero_comp _)

/-- Near the band the function is that of the band. -/
theorem bandSaddle_eq_bandEquation {c : ℝ} {w : ℂ} (h : -20 ≤ w.re) :
    bandSaddle c w = bandEquation c (bandMap w) := by
  have h1 := bandMap_re_sq w
  rw [bandSaddle, bandProfile_of_le h, bandEquation, bandMap_im, h1]
  linear_combination - h1

/-- Far away from the band the curves stand still. -/
theorem bandSaddle_eq_bandSaddle_zero {c : ℝ} {w : ℂ} (h : ¬(w.re ^ 2 < 2 ∧ w.im ^ 2 < 9)) :
    bandSaddle c w = bandSaddle 0 w := by
  have h1 : smoothTransition (2 - w.re ^ 2) * smoothTransition (9 - w.im ^ 2) = 0 := by
    rw [not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · exact mul_eq_zero_of_left (smoothTransition.zero_of_nonpos (by linarith)) _
    · exact mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos (by linarith))
  rw [bandSaddle, bandSaddle, h1]
  ring

theorem bandSaddle_zero (w : ℂ) : bandSaddle 0 w = bandProfile w.re - w.im ^ 2 := by
  simp [bandSaddle]

end FurtherProofs.SingularCube
