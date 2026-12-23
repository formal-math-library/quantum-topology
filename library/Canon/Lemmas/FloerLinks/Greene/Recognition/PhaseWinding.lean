/-
Windings of closed curves on the circle from their phases.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.Linking
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Windings from phases

A closed curve on the circle is known from one period.  If it is the phase of `exp (θ i) g` with
`g` in the right half plane it winds as `θ` does, and along a piece in one closed half plane its
lift changes by the difference of the arc cosines of the real parts.

## Main results

* `FloerLinks.Greene.hasWinding_of_Icc`: a lift over one period gives the winding.
* `FloerLinks.Greene.hasWinding_of_re_pos`: the comparison with a given angle.
* `FloerLinks.Greene.lift_sub_of_im_sign`: the change of a lift in a half plane.
-/

open Set
open scoped Real ComplexConjugate

noncomputable section

namespace FloerLinks.Greene

/-- A lift over one period gives the winding. -/
theorem hasWinding_of_Icc {f : ℝ → Circle} (hf : Continuous f) (hper : f (2 * π) = f 0)
    {l : ℝ → ℝ} (hl : Continuous l) (hle : ∀ t ∈ Icc (0 : ℝ) (2 * π), Circle.exp (l t) = f t)
    {d : ℤ} (hd : l (2 * π) = l 0 + d * (2 * π)) : HasWinding f d := by
  obtain ⟨e, L, hLc, hL, hL2⟩ := exists_hasWinding hf hper
  have : PreconnectedSpace (Icc (0 : ℝ) (2 * π)) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add
    (f := fun t : Icc (0 : ℝ) (2 * π) => L t) (g := fun t => l t) (hLc.comp continuous_subtype_val)
    (hl.comp continuous_subtype_val) fun t => (hL t).trans (hle t t.2).symm
  refine ⟨L, hLc, hL, ?_⟩
  have h0 : L 0 = l 0 + m * (2 * π) := hm ⟨0, le_rfl, by positivity⟩
  have h1 : L (2 * π) = l (2 * π) + m * (2 * π) := hm ⟨2 * π, by positivity, le_rfl⟩
  rw [h1, h0, hd]
  ring

/-- The phase of `c` winds as the angle `θ` does if `c exp (-θ i)` has positive real part. -/
theorem hasWinding_of_re_pos {f : ℝ → Circle} (hf : Continuous f) (hper : f (2 * π) = f 0)
    {c : ℝ → ℂ} (hc : Continuous c) (hcper : c (2 * π) = c 0)
    (hfc : ∀ t ∈ Icc (0 : ℝ) (2 * π), (f t : ℂ) * ‖c t‖ = c t)
    {θ : ℝ → ℝ} (hθ : Continuous θ) {d : ℤ} (hd : θ (2 * π) = θ 0 + d * (2 * π))
    (hpos : ∀ t ∈ Icc (0 : ℝ) (2 * π), 0 < (c t * Complex.exp (-(θ t : ℂ) * Complex.I)).re) :
    HasWinding f d := by
  set g : ℝ → ℂ := fun t => c t * Complex.exp (-(θ t : ℂ) * Complex.I) with hg
  have hπ : (0 : ℝ) ≤ 2 * π := by positivity
  set q : ℝ → ℝ := fun t => (projIcc 0 (2 * π) hπ t : ℝ) with hq
  have hqc : Continuous q := continuous_subtype_val.comp continuous_projIcc
  have hqm : ∀ t, q t ∈ Icc (0 : ℝ) (2 * π) := fun t => (projIcc 0 (2 * π) hπ t).2
  have hqe : ∀ t ∈ Icc (0 : ℝ) (2 * π), q t = t := fun t ht => by
    simp only [q, projIcc_of_mem hπ ht]
  refine hasWinding_of_Icc hf hper (l := fun t => θ (q t) + Complex.arg (g (q t))) ?_
    (fun t ht => ?_) ?_
  · refine (hθ.comp hqc).add (continuous_iff_continuousAt.2 fun t => ?_)
    refine ContinuousAt.comp (g := Complex.arg) (f := fun t => g (q t))
      (Complex.continuousAt_arg (Or.inl (hpos _ (hqm t)))) ?_
    exact ((hc.mul (show Continuous fun t : ℝ => Complex.exp (-(θ t : ℂ) * Complex.I) by
      fun_prop)).comp hqc).continuousAt
  · simp only [hqe t ht]
    apply Circle.ext
    have hp := hpos t ht
    have hn : (‖g t‖ : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => ?_)
      rw [hg] at h
      simp only at h
      rw [h] at hp
      simp at hp
    have hnorm : ‖g t‖ = ‖c t‖ := by
      simp only [g, norm_mul]
      rw [show -(θ t : ℂ) * Complex.I = ((-θ t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    refine mul_right_cancel₀ hn ?_
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, mul_assoc,
      mul_comm (Complex.exp _) (‖g t‖ : ℂ), Complex.norm_mul_exp_arg_mul_I, hnorm, hfc t ht, hg]
    simp only
    rw [mul_comm (c t), ← mul_assoc, ← Complex.exp_add,
      show (θ t : ℂ) * Complex.I + -(θ t : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_mul]
  · have e : g (2 * π) = g 0 := by
      simp only [g, hcper, hd]
      push_cast
      rw [show -((θ 0 : ℂ) + d * (2 * π)) * Complex.I =
        -(θ 0 : ℂ) * Complex.I + ((-d : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [hqe _ ⟨hπ, le_rfl⟩, hqe _ ⟨le_rfl, hπ⟩, e, hd]
    ring

/-- A unit complex number in the closed half plane of sign `σ` is the exponential of
`σ` times the arc cosine of its real part. -/
theorem exp_mul_arccos_re (z : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 ≤ σ * (z : ℂ).im) :
    Circle.exp (σ * Real.arccos (z : ℂ).re) = z := by
  have hs : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := z.normSq_coe
    rw [Complex.normSq_apply] at this
    linarith
  have hr : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := abs_le.1
    ((Complex.abs_re_le_norm (z : ℂ)).trans_eq z.norm_coe)
  apply Circle.ext
  rw [Circle.coe_exp]
  rcases hσ with rfl | rfl
  · rw [one_mul] at h ⊢
    refine Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hr.1 hr.2]) ?_
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos,
      show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith, Real.sqrt_sq h]
  · rw [neg_one_mul] at h ⊢
    refine Complex.ext (by
      rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arccos hr.1 hr.2]) ?_
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos,
      show 1 - (z : ℂ).re ^ 2 = (-(z : ℂ).im) ^ 2 by linarith, Real.sqrt_sq h, neg_neg]

/-- **The change of a lift along a piece in one closed half plane.** -/
theorem lift_sub_of_im_sign {f : ℝ → Circle} (hf : Continuous f) {l : ℝ → ℝ} (hl : Continuous l)
    (hle : ∀ t, Circle.exp (l t) = f t) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p q : ℝ} (hpq : p ≤ q)
    (h : ∀ t ∈ Icc p q, 0 ≤ σ * (f t : ℂ).im) :
    l q - l p = σ * (Real.arccos (f q : ℂ).re - Real.arccos (f p : ℂ).re) := by
  have : PreconnectedSpace (Icc p q) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨m, hm⟩ := Circle.exists_int_forall_eq_add (f := fun t : Icc p q => l t)
    (g := fun t => σ * Real.arccos (f t : ℂ).re) (hl.comp continuous_subtype_val) (by fun_prop)
    fun t => (hle t).trans (exp_mul_arccos_re _ hσ (h t t.2)).symm
  have h1 := hm ⟨p, le_rfl, hpq⟩
  have h2 := hm ⟨q, hpq, le_rfl⟩
  simp only at h1 h2
  rw [h1, h2]
  ring

end FloerLinks.Greene

end
