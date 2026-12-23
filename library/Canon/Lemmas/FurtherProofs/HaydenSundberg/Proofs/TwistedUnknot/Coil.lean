/-
Curves that coil twice round a circle are torus knots.
-/
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.Sphere

/-!
# Coils

A coil goes twice round a closed curve in the half-plane of radius and height while its azimuth
grows by an odd number `m` of full turns.  The closed curve is an ellipse or the section of the
Clifford torus or lies between them.  All coils with the number `m` are isotopic, so they are torus
knots.

## Main definitions

* `FurtherProofs.HaydenSundberg.coil a Θ`: the curve with the azimuth `Θ` over the closed curve
  with the number `a`, from the ellipse at zero to the Clifford torus at one.
* `FurtherProofs.HaydenSundberg.coilKnot`: the coil as a knot.

## Main results

* `FurtherProofs.HaydenSundberg.isotopicB_torusKnot_of_coil`
-/

noncomputable section

open Real Set Knot Braid.ClosedBraid
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The radius of a coil. -/
def coilRadius (a t : ℝ) : ℝ := (1 - a) * (36 + 16 * sin (2 * t)) + a / (√2 - sin (2 * t))

/-- The height of a coil. -/
def coilHeight (a t : ℝ) : ℝ :=
  (1 - a) * 3 + cos (2 * t) * ((1 - a) * 7 + a / (√2 - sin (2 * t)))

/-- The coil with the azimuth `Θ`. -/
def coil (a : ℝ) (Θ : ℝ → ℝ) (t : ℝ) : E3 := cyl (coilRadius a t, coilHeight a t) (Θ t)

theorem sqrt_two_sub_sin_pos (x : ℝ) : 0 < √2 - sin x := by
  have h : (1 : ℝ) < √2 := by
    rw [lt_sqrt zero_le_one]
    norm_num
  linarith [sin_le_one x]

theorem contDiff_coilRadius : ContDiff ℝ ∞ fun p : ℝ × ℝ => coilRadius p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (2 * p.2) := by fun_prop
  exact ((contDiff_const.sub contDiff_fst).mul (contDiff_const.add (contDiff_const.mul h))).add
    (contDiff_fst.div (contDiff_const.sub h) fun p => (sqrt_two_sub_sin_pos _).ne')

theorem contDiff_coilHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => coilHeight p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (2 * p.2) := by fun_prop
  have h' : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos (2 * p.2) := by fun_prop
  exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
    (h'.mul (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.div (contDiff_const.sub h) fun p => (sqrt_two_sub_sin_pos _).ne')))

/-- After half a turn of the parameter the closed curve has been run through once. -/
theorem coil_add_pi (a t : ℝ) :
    coilRadius a (t + π) = coilRadius a t ∧ coilHeight a (t + π) = coilHeight a t := by
  have h : 2 * (t + π) = 2 * t + 2 * π := by ring
  simp only [coilRadius, coilHeight, h, sin_add_two_pi, cos_add_two_pi, and_self]

section

variable {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
include ha

/-- A mean of positive numbers is positive. -/
theorem mean_div_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < (1 - a) * c + a / d := by
  rcases ha.1.eq_or_lt with rfl | h
  · simpa using hc
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) hc.le) (div_pos h hd)

theorem coilRadius_pos (t : ℝ) : 0 < coilRadius a t :=
  mean_div_pos ha (by linarith [neg_one_le_sin (2 * t)]) (sqrt_two_sub_sin_pos _)

/-- The place on the closed curve determines the parameter up to half turns. -/
theorem exists_int_of_coil_eq {s t : ℝ} (hr : coilRadius a s = coilRadius a t)
    (hz : coilHeight a s = coilHeight a t) : ∃ k : ℤ, s - t = k * π := by
  have hs := sqrt_two_sub_sin_pos (2 * s)
  have ht := sqrt_two_sub_sin_pos (2 * t)
  have hsin : sin (2 * s) = sin (2 * t) := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right
      (mean_div_pos ha (c := 16) (by norm_num) (mul_pos hs ht)).ne')
    rw [coilRadius, coilRadius] at hr
    field_simp at hr ⊢
    linear_combination hr
  have hcos : cos (2 * s) = cos (2 * t) := by
    rw [coilHeight, coilHeight, hsin] at hz
    exact mul_right_cancel₀ (mean_div_pos ha (c := 7) (by norm_num) ht).ne' (by linarith)
  obtain ⟨k, hk⟩ := cos_sin_eq_iff.1 ⟨hcos, hsin⟩
  exact ⟨k, by linarith⟩

/-- The closed curve is immersed. -/
theorem deriv_coil_ne_zero (t : ℝ) :
    deriv (coilRadius a) t ≠ 0 ∨ deriv (coilHeight a) t ≠ 0 := by
  have ht := sqrt_two_sub_sin_pos (2 * t)
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hs := h2.sin
  have hq := (hasDerivAt_const t a).fun_div (hs.const_sub √2) ht.ne'
  have hR : HasDerivAt (coilRadius a) _ t :=
    (((hs.const_mul 16).const_add 36).const_mul (1 - a)).add hq
  have hZ : HasDerivAt (coilHeight a) _ t :=
    (h2.cos.mul (hq.const_add ((1 - a) * 7))).const_add ((1 - a) * 3)
  rw [hR.deriv, hZ.deriv]
  by_cases h : cos (2 * t) = 0
  · right
    have hs : sin (2 * t) ≠ 0 := fun h' => by
      have := sin_sq_add_cos_sq (2 * t)
      norm_num [h, h'] at this
    simp [h, hs, (mean_div_pos ha (c := 7) (by norm_num) ht).ne']
  · left
    convert mul_ne_zero (mul_ne_zero two_ne_zero h)
      (mean_div_pos ha (c := 16) (by norm_num) (pow_pos ht 2)).ne' using 1
    ring

/-- Coils have nonzero velocity. -/
theorem deriv_coil_curve_ne_zero {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) (t : ℝ) :
    deriv (coil a Θ) t ≠ 0 := by
  have hR : HasDerivAt (coilRadius a) (deriv (coilRadius a) t) t :=
    ((contDiff_coilRadius.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) t).hasDerivAt
  have hZ : HasDerivAt (coilHeight a) (deriv (coilHeight a) t) t :=
    ((contDiff_coilHeight.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) t).hasDerivAt
  have hΘ' := (hΘ.differentiable (by simp) t).hasDerivAt
  have hd : DifferentiableAt ℝ (coil a Θ) t := by
    refine (contDiff_cyl (f := fun t => (coilRadius a t, coilHeight a t)) ?_ hΘ).differentiable
      (by simp) t
    exact (contDiff_coilRadius.prodMk contDiff_coilHeight).comp (contDiff_const.prodMk contDiff_id)
  intro h
  have h0 := deriv_euclidean_apply hd 0
  have h1 := deriv_euclidean_apply hd 1
  have h2 := deriv_euclidean_apply hd 2
  rw [h] at h0 h1 h2
  have e0 : deriv (fun t => coil a Θ t 0) t = _ := (hR.mul hΘ'.cos).deriv
  have e1 : deriv (fun t => coil a Θ t 1) t = _ := (hR.mul hΘ'.sin).deriv
  have e2 : deriv (fun t => coil a Θ t 2) t = deriv (coilHeight a) t := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  refine (deriv_coil_ne_zero ha t).elim (fun hne => hne ?_) fun hne => hne h2.symm
  simp only [PiLp.zero_apply] at h0 h1
  linear_combination -cos (Θ t) * h0 - sin (Θ t) * h1 -
    deriv (coilRadius a) t * sin_sq_add_cos_sq (Θ t)

variable {m : ℤ} (hm : Odd m) {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ)
  (h : ∀ t, Θ (t + π) = Θ t + m * π)

/-- Coils are embedded. -/
theorem exists_of_coil_eq (hm : Odd m) (h : ∀ t, Θ (t + π) = Θ t + m * π) {s t : ℝ}
    (he : coil a Θ s = coil a Θ t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨hp, q, hq⟩ := cyl_eq_cyl (coilRadius_pos ha s) (coilRadius_pos ha t) he
  obtain ⟨k, hk⟩ := exists_int_of_coil_eq ha (congrArg Prod.fst hp) (congrArg Prod.snd hp)
  have hper : Function.Periodic (fun t => Θ t - m * t) π := fun t => by
    simp only [h]
    ring
  have h1 := hper.int_mul k t
  rw [← hk, add_sub_cancel] at h1
  have h2 : ((m * k : ℤ) : ℝ) * π = ((q * 2 : ℤ) : ℝ) * π := by
    push_cast
    linear_combination -(m : ℝ) * hk - h1 + hq
  have h3 : m * k = q * 2 := by exact_mod_cast mul_right_cancel₀ pi_ne_zero h2
  obtain ⟨j, rfl⟩ : Even k := by
    have : Even (m * k) := ⟨q, by rw [h3, mul_two]⟩
    exact (Int.even_mul.1 this).resolve_left (Int.not_even_iff_odd.2 hm)
  exact ⟨j, by rw [hk]; push_cast; ring⟩

/-- The coil as a knot. -/
def coilKnot : Link 𝓘(ℝ, E3) E3 1 :=
  Link.ofContDiff (fun _ => coil a Θ)
    (fun _ => contDiff_cyl (f := fun t => (coilRadius a t, coilHeight a t))
      ((contDiff_coilRadius.prodMk contDiff_coilHeight).comp
        (contDiff_const.prodMk contDiff_id)) hΘ)
    (fun _ t => by
      have e : t + 2 * π = t + π + π := by ring
      have e' : Θ t + m * π + m * π = Θ t + m * (2 * π) := by ring
      simp only [coil, e, coil_add_pi, h, e', cyl_add_int_mul_two_pi])
    (fun _ => deriv_coil_curve_ne_zero ha hΘ)
    fun _ _ _ _ he => ⟨Subsingleton.elim _ _, exists_of_coil_eq ha hm h he⟩

@[simp] theorem coilKnot_apply (i : Fin 1) (t : ℝ) : coilKnot ha hm hΘ h i t = coil a Θ t := rfl

end

variable {m : ℤ} (hm : Odd m) {Θ Θ' : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ)
  (h : ∀ t, Θ (t + π) = Θ t + m * π)

/-- **Coils with the same number of turns are isotopic.** -/
theorem isotopicB_coilKnot {a a' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (hΘ' : ContDiff ℝ ∞ Θ') (h' : ∀ t, Θ' (t + π) = Θ' t + m * π) :
    (coilKnot ha hm hΘ h).IsotopicB (coilKnot ha' hm hΘ' h') := by
  have hσ : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨fun u => coilKnot (a := (1 - smoothTransition u) * a + smoothTransition u * a')
    (Θ := fun t => (1 - smoothTransition u) * Θ t + smoothTransition u * Θ' t)
    ((convex_Icc (0 : ℝ) 1) ha ha' (sub_nonneg.2 (smoothTransition.le_one u))
      (smoothTransition.nonneg u) (by ring)) hm
    ((contDiff_const.mul hΘ).add (contDiff_const.mul hΘ')) (fun t => by rw [h, h']; ring),
    fun i => ?_, ?_, ?_⟩
  · have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 := hσ.comp contDiff_fst
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        ((1 - smoothTransition p.1) * a + smoothTransition p.1 * a', p.2) :=
      (((contDiff_const.sub hu).mul contDiff_const).add (hu.mul contDiff_const)).prodMk contDiff_snd
    exact Link.contMDiff_prod_of_contDiff (contDiff_cyl
      ((contDiff_coilRadius.comp ha).prodMk (contDiff_coilHeight.comp ha))
      (((contDiff_const.sub hu).mul (hΘ.comp contDiff_snd)).add (hu.mul (hΘ'.comp contDiff_snd))))
  · refine Link.ext fun i t => ?_
    simp [coil, smoothTransition.zero]
  · refine Link.ext fun i t => ?_
    simp [coil, smoothTransition.one]

/-- **Coils are torus knots.** -/
theorem isotopicB_torusKnot_of_coil (hg : Int.gcd 2 m = 1) :
    (coilKnot (left_mem_Icc.2 zero_le_one) hm hΘ h).toSphere.IsotopicB (torusKnot 2 m hg) := by
  have h1 : (coilKnot (right_mem_Icc.2 zero_le_one) hm (Θ := fun t => m * t)
      (contDiff_const.mul contDiff_id) fun t => by ring).toSphere = torusKnot 2 m hg := by
    refine Link.ext fun i t => Subtype.ext ?_
    have e : (torusKnot 2 m hg i t : EuclideanSpace ℝ (Fin 4)) =
        torusPoint (1 / √2) (1 / √2) (m * t) (2 * t) := by
      show torusCurve 2 m 0 t = _
      simp [torusCurve, hg]
    rw [e, ← stereoInv_cyl_track]
    show (stereoInv (coil 1 (fun t => m * t) t) : EuclideanSpace ℝ (Fin 4)) = _
    simp [coil, coilRadius, coilHeight, trackRadius, trackHeight, trackU_zero, trackV_zero,
      div_eq_mul_inv]
  rw [← h1]
  exact Link.IsotopicB.toSphere (isotopicB_coilKnot hm hΘ h _ _ _ _)

end FurtherProofs.HaydenSundberg

end
