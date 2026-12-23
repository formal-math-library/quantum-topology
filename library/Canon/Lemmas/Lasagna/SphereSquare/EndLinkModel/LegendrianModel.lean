/-
A Legendrian link isotopic to the standard model of an end link.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.Meridians
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.StandardLink

/-!
# A Legendrian representative of the standard end link

At the time `v = 1` the curves below are those of the standard link.  As `v` decreases to `0`
the meridians shrink to flying saucers around the bundle of strands and the space is deformed by
`contactDeform (1 - v)`; at `v = 0` all components are Legendrian.

## Main definitions

* `Lasagna.EndLinkModel.stageCurve`: the curves at the time `v`.
* `Lasagna.EndLinkModel.legendrianModel`: the link at the time `0`.

## Main results

* `Lasagna.EndLinkModel.isLegendrian_legendrianModel`: it is Legendrian.
* `Lasagna.EndLinkModel.isotopicB_legendrianModel`: it is isotopic to the standard link.
-/

open scoped Manifold ContDiff Real
open Knot
open Real (smoothTransition)

noncomputable section

namespace Lasagna.EndLinkModel

/-! ### Curves in page coordinates -/

/-- An immersed curve of page coordinates gives an immersed curve. -/
theorem deriv_pagePoint_curve_ne_zero {τ : ℝ → ℝ} {w : ℝ → ℂ} {τ' θ : ℝ} {w' : ℂ}
    (hτ : HasDerivAt τ τ' θ) (hw : HasDerivAt w w' θ) (hlt : ∀ s, ‖w s‖ < 1)
    (h : τ' ≠ 0 ∨ w' ≠ 0) : deriv (fun s => pagePoint (τ s) (w s)) θ ≠ 0 := by
  refine deriv_pagePoint_ne_zero (a := fun s => (w s).re) (b := fun s => (w s).im) hτ
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hw)
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hw) hlt (h.imp_right fun h' => ?_)
  by_contra! hc
  exact h' (Complex.ext hc.1 hc.2)

/-- The deformed curve of page coordinates is Legendrian where the contact expression vanishes. -/
theorem contact_eq_of_pagePoint {τ : ℝ → ℝ} {w : ℝ → ℂ} {τ' θ : ℝ} {w' : ℂ}
    (hτ : HasDerivAt τ τ' θ) (hw : HasDerivAt w w' θ) (hlt : ∀ s, ‖w s‖ < 1)
    (h : (w θ).re * w'.im - (w θ).im * w'.re +
      (1 - 3 * ((w θ).re ^ 2 + (w θ).im ^ 2)) * τ' = 0) :
    deriv (fun s => contactDeform 1 (pagePoint (τ s) (w s))) θ 2 =
      contactDeform 1 (pagePoint (τ θ) (w θ)) 1 *
        deriv (fun s => contactDeform 1 (pagePoint (τ s) (w s))) θ 0 := by
  have := deriv_contact_pagePoint (a := fun s => (w s).re) (b := fun s => (w s).im) hτ
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hw)
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hw) hlt
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, h, mul_zero] at this
  exact sub_eq_zero.1 this

/-! ### The stages -/

/-- The size of the meridians. -/
def meridianSize (k₂ : ℕ) : ℝ := 1 / ((k₂ : ℝ) + 1)

/-- The size is positive and at most one. -/
theorem meridianSize_mem (k₂ : ℕ) : 0 < meridianSize k₂ ∧ meridianSize k₂ ≤ 1 :=
  ⟨by unfold meridianSize; positivity,
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩

variable {k₁ k₂ : ℕ} (σ : Fin k₁ ⊕ Fin k₂ → Bool)

/-- The angle along a component at the time `v`. -/
def stageAngle (v : ℝ) : Fin k₁ ⊕ Fin k₂ → ℝ → ℝ
  | .inl a, θ => signOf (σ (.inl a)) * θ
  | .inr b, θ =>
    meridianAngle (meridianSize k₂) (meridianCentre b) v (signOf (σ (.inr b)) * θ)

/-- The page coordinate along a component at the time `v`. -/
def stagePage (v : ℝ) : Fin k₁ ⊕ Fin k₂ → ℝ → ℂ
  | .inl a, _ =>
    ⟨strandRadius * Real.cos (strandPhase k₂ a), strandRadius * Real.sin (strandPhase k₂ a)⟩
  | .inr b, θ => meridianPage (meridianSize k₂) (19 / 20) v (signOf (σ (.inr b)) * θ)

/-- The curve of a component at the time `v`. -/
def stageCurve (v : ℝ) (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  contactDeform (1 - v) (pagePoint (stageAngle σ v j θ) (stagePage σ v j θ))

/-- The page coordinates stay in the disc. -/
theorem norm_stagePage_lt (v : ℝ) (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) : ‖stagePage σ v j θ‖ < 1 := by
  rcases j with a | b
  · exact norm_torusMap_lt (abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) strandRadius_pos.1,
      strandRadius_pos.2.trans_le (by norm_num)⟩) _
  · exact norm_meridianPage_lt (meridianSize_mem k₂).1 (meridianSize_mem k₂).2 (by norm_num)
      (by norm_num) _ _

/-- A signed angle after one period. -/
theorem signOf_mul_add_two_pi (c : Bool) (θ : ℝ) :
    ∃ k : ℤ, signOf c * (θ + 2 * π) = signOf c * θ + k * (2 * π) := by
  cases c
  · exact ⟨-1, by simp [signOf]; exact add_comm _ _⟩
  · exact ⟨1, by simp [signOf]⟩

/-- The curves have period `2π`. -/
theorem stageCurve_periodic (v : ℝ) (j : Fin k₁ ⊕ Fin k₂) :
    Function.Periodic (stageCurve σ v j) (2 * π) := by
  intro θ
  rcases j with a | b
  · obtain ⟨k, hk⟩ := signOf_mul_add_two_pi (σ (.inl a)) θ
    simp only [stageCurve, stageAngle, stagePage, hk, pagePoint_add_int_mul]
  · obtain ⟨k, hk⟩ := signOf_mul_add_two_pi (σ (.inr b)) θ
    have hc := Real.cos_periodic.int_mul k (signOf (σ (.inr b)) * θ)
    have hs := Real.sin_periodic.int_mul k (signOf (σ (.inr b)) * θ)
    simp only [stageCurve, stageAngle, stagePage, hk, meridianAngle, meridianPage, meridianLog,
      meridianSlope, hc, hs]

/-- The slope is far from the pole of the logarithm. -/
theorem one_sub_meridianSlope_pos {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 1) (u θ : ℝ) :
    0 < 1 - meridianSlope ℓ u θ / 3 := by
  linarith [(abs_le.1 (abs_meridianSlope_le hℓ hℓ' u θ)).2]

/-- The curves depend smoothly on the time and the parameter. -/
theorem contDiff_stageCurve (j : Fin k₁ ⊕ Fin k₂) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => stageCurve σ p.1 j p.2 := by
  refine contDiff_contactDeform (contDiff_const.sub contDiff_fst)
    (contDiff_pagePoint ?_ ?_ fun p => norm_stagePage_lt σ _ _ _)
  · rcases j with a | b
    · exact contDiff_const.mul contDiff_snd
    · have : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
      unfold stageAngle meridianAngle flatStage
      fun_prop
  · rcases j with a | b
    · exact contDiff_const
    · obtain ⟨hℓ, hℓ'⟩ := meridianSize_mem k₂
      set ℓ := meridianSize k₂
      set x : ℝ × ℝ → ℝ := fun p => signOf (σ (.inr b)) * p.2
      have hx : ContDiff ℝ ∞ x := contDiff_const.mul contDiff_snd
      have hst : ∀ c : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition (4 * p.1 - c) := fun c =>
        Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
      have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => flatStage p.1 :=
        Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)
      have hcos := Real.contDiff_cos.comp hx
      have hsin := Real.contDiff_sin.comp hx
      have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ => meridianSlope ℓ p.1 (x p) := by
        unfold meridianSlope
        fun_prop
      have hS : ContDiff ℝ ∞ fun p : ℝ × ℝ => slopeLog (meridianSlope ℓ p.1 (x p)) := by
        unfold slopeLog
        exact (((contDiff_const.sub (hy.div_const 3)).log fun p =>
          (one_sub_meridianSlope_pos hℓ.le hℓ' _ _).ne').neg).div_const 2
      have hre : ContDiff ℝ ∞ fun p : ℝ × ℝ => (meridianLog ℓ p.1 (x p)).re :=
        ((contDiff_const.sub (hst 1)).mul hS).add (((hst 1).mul contDiff_const).mul hcos)
      have him : ContDiff ℝ ∞ fun p : ℝ × ℝ => (meridianLog ℓ p.1 (x p)).im :=
        ((contDiff_const.sub (hst 1)).mul (contDiff_const.sub (contDiff_const.mul
          (((contDiff_const.sub hf).mul (hsin.pow 3)).add (hf.mul hsin))))).sub
          (((hst 1).mul contDiff_const).mul hsin)
      have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => meridianLog ℓ p.1 (x p) :=
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp (hre.prodMk him)
      have hC : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          (⟨Real.cos (x p), -Real.sin (x p)⟩ : ℂ) :=
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp (hcos.prodMk hsin.neg)
      have hE := Complex.contDiff_exp.comp hZ
      have hl := Complex.ofRealCLM.contDiff.comp (hst 2)
      have hg := Complex.ofRealCLM.contDiff.comp (hst 3)
      exact (((contDiff_const.sub hg).mul contDiff_const).mul
        (((contDiff_const.sub hl).mul hE).add (hl.mul (contDiff_const.add hZ)))).add
        ((hg.mul contDiff_const).mul hC)

/-- The curves are smooth at each time. -/
theorem contDiff_stageCurve_slice (v : ℝ) (j : Fin k₁ ⊕ Fin k₂) :
    ContDiff ℝ ∞ (stageCurve σ v j) := by
  have h : ContDiff ℝ ∞ fun θ : ℝ => (v, θ) := contDiff_const.prodMk contDiff_id
  have h2 := (contDiff_stageCurve σ j).comp h
  simp only [Function.comp_def] at h2
  exact h2

/-- The velocities of a component in page coordinates. -/
theorem exists_hasDerivAt_stage (v : ℝ) (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) :
    ∃ (τ' : ℝ) (w' : ℂ), HasDerivAt (stageAngle σ v j) τ' θ ∧
      HasDerivAt (stagePage σ v j) w' θ ∧ (τ' ≠ 0 ∨ w' ≠ 0) ∧
      (v = 0 → (stagePage σ v j θ).re * w'.im - (stagePage σ v j θ).im * w'.re +
        (1 - 3 * ((stagePage σ v j θ).re ^ 2 + (stagePage σ v j θ).im ^ 2)) * τ' = 0) := by
  rcases j with a | b
  · refine ⟨_, 0, ((hasDerivAt_id θ).const_mul _).congr_deriv (mul_one _), hasDerivAt_const _ _,
      Or.inl ?_, fun _ => ?_⟩
    · rcases signOf_eq (σ (.inl a)) with e | e <;> simp [e]
    · simp only [stagePage, Complex.zero_im, Complex.zero_re, mul_zero, sub_self, zero_add]
      linear_combination (-3 * signOf (σ (.inl a)) * strandRadius ^ 2) *
        Real.sin_sq_add_cos_sq (strandPhase k₂ a) - 3 * signOf (σ (.inl a)) * strandRadius_sq
  · obtain ⟨hℓ, hℓ'⟩ := meridianSize_mem k₂
    set c := signOf (σ (.inr b)) with hc
    have hc0 : c ≠ 0 := by rcases signOf_eq (σ (.inr b)) with e | e <;> simp [c, e]
    have hx : HasDerivAt (fun s : ℝ => c * s) c θ :=
      ((hasDerivAt_id θ).const_mul c).congr_deriv (mul_one c)
    have hA : DifferentiableAt ℝ (meridianAngle (meridianSize k₂) (meridianCentre b) v)
        (c * θ) := by
      unfold meridianAngle
      fun_prop
    have hP := hasDerivAt_meridianPage (ρ := 19 / 20)
      (hasDerivAt_meridianLog hℓ.le hℓ' v (c * θ))
    refine ⟨_, _, hA.hasDerivAt.comp θ hx, hP.scomp θ hx, ?_, ?_⟩
    · refine (meridian_immersed (ρ := 19 / 20) hℓ hℓ' (by norm_num) (meridianCentre b) v
        (c * θ)).imp
        (fun h => mul_ne_zero h hc0) fun h => ?_
      exact smul_ne_zero hc0 (hP.deriv ▸ h)
    · rintro rfl
      have h := meridian_contact (ρ := 19 / 20) hℓ hℓ' (meridianCentre b) (c * θ)
      rw [hP.deriv] at h
      simp only [stagePage, ← hc, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      linear_combination c * h

/-- The curves are immersed for times up to one. -/
theorem deriv_stageCurve_ne_zero {v : ℝ} (hv : v ≤ 1) (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) :
    deriv (stageCurve σ v j) θ ≠ 0 := by
  obtain ⟨τ', w', hτ, hw, hne, -⟩ := exists_hasDerivAt_stage σ v j θ
  refine deriv_contactDeform_ne_zero (sub_nonneg.2 hv) ?_
    (deriv_pagePoint_curve_ne_zero hτ hw (norm_stagePage_lt σ v j) hne)
  exact differentiableAt_of_deriv_ne_zero
    (deriv_pagePoint_curve_ne_zero hτ hw (norm_stagePage_lt σ v j) hne)

/-- The page of a strand at radius `1/√3`, as a multiple of an exponential. -/
theorem stagePage_inl (v : ℝ) (a : Fin k₁) (θ : ℝ) :
    stagePage σ v (.inl a) θ =
      strandRadius * Complex.exp ((strandPhase k₂ a : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [stagePage, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The pages of different meridians are different. -/
theorem meridianCentre_sub {b b' : Fin k₂} {x x' : ℝ} {k : ℤ} (hx : |x| ≤ meridianSize k₂)
    (hx' : |x'| ≤ meridianSize k₂)
    (h : meridianCentre b + x = meridianCentre b' + x' + k * (2 * π)) : b = b' ∧ k = 0 := by
  have hn : (0 : ℝ) < (k₂ : ℝ) + 1 := by positivity
  set m : ℤ := (b : ℤ) - (b' : ℤ) - k * ((k₂ : ℤ) + 1) with hm
  have e : (m : ℝ) * (2 * π) = (x' - x) * ((k₂ : ℝ) + 1) := by
    have h' : meridianCentre b * ((k₂ : ℝ) + 1) + x * ((k₂ : ℝ) + 1) =
        meridianCentre b' * ((k₂ : ℝ) + 1) + x' * ((k₂ : ℝ) + 1) +
          k * (2 * π) * ((k₂ : ℝ) + 1) := by linear_combination ((k₂ : ℝ) + 1) * h
    simp only [meridianCentre, div_mul_cancel₀ _ hn.ne'] at h'
    rw [hm]
    push_cast
    linear_combination h'
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |(m : ℝ) * (2 * π)| ≤ 2 := by
      rw [e, abs_mul, abs_of_pos hn]
      have h3 : |x' - x| ≤ 2 * meridianSize k₂ := (abs_sub _ _).trans (by linarith)
      refine (mul_le_mul_of_nonneg_right h3 hn.le).trans (le_of_eq ?_)
      rw [meridianSize]
      field_simp
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
    nlinarith [Real.pi_gt_three]
  have hk : k = 0 := by
    by_contra hk
    have := Int.one_le_abs hk
    have hb := b.isLt
    have hb' := b'.isLt
    rcases abs_cases k with ⟨e1, -⟩ | ⟨e1, -⟩ <;> nlinarith
  refine ⟨Fin.ext ?_, hk⟩
  subst hk
  omega

/-- The curves are disjoint and embedded for times up to one. -/
theorem stageCurve_injective {v : ℝ} (hv : v ≤ 1) (i j : Fin k₁ ⊕ Fin k₂) (s t : ℝ)
    (h : stageCurve σ v i s = stageCurve σ v j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hu : (0 : ℝ) ≤ 1 - v := by linarith
  have h' := congrArg (contactUndeform (1 - v)) h
  simp only [stageCurve, contactUndeform_contactDeform hu] at h'
  obtain ⟨hℓ, hℓ'⟩ := meridianSize_mem k₂
  have hρ : strandRadius < 19 / 20 := strandRadius_pos.2.trans_le (by norm_num)
  have hα : ∀ a : Fin k₁, |strandPhase k₂ a| ≤ meridianSize k₂ / 2000 := fun a => by
    obtain ⟨h0, h1⟩ := strandPhase_mem (k₂ := k₂) a
    rw [abs_of_pos h0, meridianSize, div_div]
    refine h1.le.trans (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith [(Nat.cast_nonneg k₂ : (0 : ℝ) ≤ k₂)]
  obtain ⟨⟨k, hk⟩, hw⟩ := (pagePoint_eq_iff (norm_stagePage_lt σ v i s)
    (norm_stagePage_lt σ v j t)).1 h'
  rcases i with a | b <;> rcases j with a' | b'
  · exact standardCurve_injective σ (.inl a) (.inl a') s t
      ((pagePoint_eq_iff (norm_stagePage_lt σ v (.inl a) s)
        (norm_stagePage_lt σ v (.inl a') t)).2 ⟨⟨k, hk⟩, hw⟩)
  · rw [stagePage_inl] at hw
    exact absurd hw.symm (meridian_ne_bundle hℓ hℓ' hρ _ _ (hα a))
  · rw [stagePage_inl] at hw
    exact absurd hw (meridian_ne_bundle hℓ hℓ' hρ _ _ (hα a'))
  · simp only [stageAngle, stagePage, meridianAngle, add_assoc] at hk hw
    have hx : ∀ θ, |(1 - flatStage v) * meridianSize k₂ * Real.cos θ| ≤ meridianSize k₂ :=
      fun θ => by
      have e0 : 0 ≤ 1 - flatStage v := sub_nonneg.2 (smoothTransition.le_one _)
      have e1 : 1 - flatStage v ≤ 1 := sub_le_self _ (smoothTransition.nonneg _)
      rw [abs_mul, abs_of_nonneg (mul_nonneg e0 hℓ.le)]
      exact (mul_le_of_le_one_right (mul_nonneg e0 hℓ.le) (Real.abs_cos_le_one θ)).trans
        (mul_le_of_le_one_left hℓ.le e1)
    obtain ⟨hb, hk0⟩ := meridianCentre_sub (k := k) (hx _) (hx _)
      (hk.trans (add_assoc _ _ _).symm)
    subst hb hk0
    refine ⟨rfl, ?_⟩
    obtain ⟨l, hl⟩ := meridian_injective hℓ hℓ' (by norm_num) (meridianCentre b)
      (by rw [meridianAngle, meridianAngle, hk]; push_cast; ring) hw
    rcases signOf_eq (σ (.inr b)) with e | e <;> rw [e] at hl
    · exact ⟨l, by linarith⟩
    · exact ⟨-l, by push_cast; linarith⟩

/-- At the time one the curves are those of the standard link. -/
theorem stageCurve_one (j : Fin k₁ ⊕ Fin k₂) (θ : ℝ) :
    stageCurve σ 1 j θ = standardCurve σ j θ := by
  rw [stageCurve, sub_self, contactDeform_zero]
  rcases j with a | b
  · rfl
  · have h : ∀ c : ℝ, c ≤ 3 → smoothTransition (4 * 1 - c) = 1 := fun c hc =>
      smoothTransition.one_of_one_le (by linarith)
    have h0 : flatStage 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
    have h3 : growStage 1 = 1 := h 3 le_rfl
    simp only [stageAngle, stagePage, meridianAngle, meridianPage, h0, h3, standardCurve,
      componentPath, componentRadius, torusMap, Sum.elim_inr, Real.cos_neg, Real.sin_neg,
      sub_self, zero_mul, add_zero, Complex.ofReal_one, zero_add, one_mul]
    congr 1
    apply Complex.ext <;> simp

/-! ### The Legendrian link -/

/-- The link at the time `1 - u`, for `u` clamped to `[0, 1]`. -/
def stageLink (u : ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k₁ + k₂) :=
  Link.ofContDiff (fun i => stageCurve σ (1 - smoothTransition u) (finSumFinEquiv.symm i))
    (fun i => contDiff_stageCurve_slice σ _ _)
    (fun i => stageCurve_periodic σ _ _)
    (fun i t => deriv_stageCurve_ne_zero σ (sub_le_self _ (smoothTransition.nonneg u)) _ t)
    (fun i j s t h => by
      obtain ⟨h1, h2⟩ := stageCurve_injective σ (sub_le_self _ (smoothTransition.nonneg u)) _ _
        s t h
      exact ⟨finSumFinEquiv.symm.injective h1, h2⟩)

/-- **The Legendrian model of an end link.** -/
def legendrianModel : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k₁ + k₂) := stageLink σ 1

/-- The curves of the Legendrian model. -/
theorem legendrianModel_apply (i : Fin (k₁ + k₂)) :
    legendrianModel σ i = stageCurve σ 0 (finSumFinEquiv.symm i) := by
  funext t
  simp [legendrianModel, stageLink, Real.smoothTransition.one]

/-- **The model is Legendrian.** -/
theorem isLegendrian_legendrianModel : (legendrianModel σ).IsLegendrian := by
  intro i t
  obtain ⟨τ', w', hτ, hw, -, h⟩ := exists_hasDerivAt_stage σ 0 (finSumFinEquiv.symm i) t
  rw [legendrianModel_apply]
  have := contact_eq_of_pagePoint hτ hw (norm_stagePage_lt σ 0 _) (h rfl)
  rw [show stageCurve σ 0 (finSumFinEquiv.symm i) = fun s =>
      contactDeform 1 (pagePoint (stageAngle σ 0 (finSumFinEquiv.symm i) s)
        (stagePage σ 0 (finSumFinEquiv.symm i) s)) from funext fun s => by simp [stageCurve]]
  exact this

/-- **The standard link is isotopic to the Legendrian model.** -/
theorem isotopicB_legendrianModel :
    (standardFramed k₁ k₂ σ).toLink.IsotopicB (legendrianModel σ) := by
  refine ⟨stageLink σ, fun i => Link.contMDiff_prod_iff_contDiff.2 ?_, ?_, rfl⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - smoothTransition p.1, p.2) :=
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk contDiff_snd
    have h2 := (contDiff_stageCurve σ (finSumFinEquiv.symm i)).comp h
    simp only [Function.comp_def] at h2
    simpa [stageLink] using h2
  · ext i t : 2
    simp [stageLink, stageCurve_one, standardFramed]

end Lasagna.EndLinkModel
