/-
The linking numbers of a crossing circle with the components of the link.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Kirby.CrossingCircle.Box
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.MeridianLinking

/-!
# The linking numbers of a crossing circle

In a box of a link of Euclidean space the crossing circle is pushed off the two strands through
round circles of the disc `u = 0`: first over `z = -1`, then over `z = 1`, then to a point.  The
Gauss linking integral with a component jumps by `4π` at each strand of it, with opposite signs,
as the box has the same orientation at both and the strands run in opposite directions.  So the
circle links the component through `z = -1` once, that through `z = 1` minus once, and the link
zero times in all.

## Main results

* `Kirby.CrossingCircle.IsBox.linkingNumber_circle`: the linking numbers of the crossing circle.
* `Kirby.CrossingCircle.IsBox.sum_linkingNumber_circle`: their sum vanishes.
-/

open Set Function GaussLinking
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.CrossingCircle

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The circle of centre `x` and radius `r` of the disc at height `0`. -/
private def ringPoint (x r t : ℝ) : ℝ × ℂ :=
  (0, (x : ℂ) + r * Complex.exp (t * Complex.I))

private theorem ringPoint_mem_window {x r : ℝ} (t : ℝ) (h : |x| + |r| < 5) :
    ringPoint x r t ∈ window := by
  refine ⟨by simp [ringPoint], lt_of_le_of_lt (norm_add_le _ _) ?_⟩
  simpa [Complex.norm_exp_ofReal_mul_I]

private theorem abs_sub_of_ringPoint_eq {x r t c : ℝ} (h : (ringPoint x r t).2 = (c : ℂ)) :
    |c - x| = |r| := by
  have h1 : (r : ℂ) * Complex.exp (t * Complex.I) = ((c - x : ℝ) : ℂ) := by
    push_cast
    simp only [ringPoint] at h
    linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at h2
  exact h2.symm

private theorem sign_mul_of_pos {p x : ℝ} (hp : 0 < p) : Real.sign (p * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hp h)]
  · simp
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hp h)]

/-- The determinant of the derivative of a map of `ℝ × ℂ` into space at a point. -/
private def frameDet (Φ : ℝ × ℂ → E) (q : ℝ × ℂ) : ℝ :=
  det3 (Knot.coords3 (fderiv ℝ Φ q (1, 0))) (Knot.coords3 (fderiv ℝ Φ q (0, 1)))
    (Knot.coords3 (fderiv ℝ Φ q (0, Complex.I)))

variable {n : ℕ} {L : Knot.Link (𝓡 3) E n} {a b : Fin n} {Φ : ℝ × ℂ → E}

namespace IsBox

variable (h : IsBox L a b Φ)
include h

private theorem contDiffOn_two : ContDiffOn ℝ 2 Φ window :=
  (contMDiffOn_iff_contDiffOn.1 h.contMDiffOn).of_le ENat.LEInfty.out

private theorem frameDet_ne_zero {q : ℝ × ℂ} (hq : q ∈ window) : frameDet Φ q ≠ 0 := by
  refine Knot.det3_fderiv_ne_zero ?_
  have hb := (h.bijective q hq).1
  rwa [mfderiv_eq_fderiv] at hb

/-- A box has the same orientation at both strands. -/
private theorem sign_frameDet {y : ℝ} (hy : |y| ≤ 1) :
    Real.sign (frameDet Φ (0, (y : ℂ))) = Real.sign (frameDet Φ (0, 0)) := by
  set f : ℝ → ℝ := fun y => frameDet Φ (0, (y : ℂ))
  have hw : ∀ y ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), (y : ℂ)) ∈ window := fun y hy =>
    ⟨by simp, by simpa using (abs_le.2 hy).trans_lt (by norm_num)⟩
  have hc : ContinuousOn f (Icc (-1) 1) := by
    have hf : ContinuousOn (fun y : ℝ => fderiv ℝ Φ (0, (y : ℂ))) (Icc (-1) 1) :=
      (h.contDiffOn_two.continuousOn_fderiv_of_isOpen isOpen_window (by norm_num)).comp
        (by fun_prop) hw
    have hd : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        det3 p.1 p.2.1 p.2.2 := by
      simp only [det3]
      fun_prop
    exact hd.comp_continuousOn ((Knot.coords3.continuous.comp_continuousOn
      (hf.clm_apply continuousOn_const)).prodMk ((Knot.coords3.continuous.comp_continuousOn
      (hf.clm_apply continuousOn_const)).prodMk (Knot.coords3.continuous.comp_continuousOn
      (hf.clm_apply continuousOn_const))))
  have h0 : f 0 = frameDet Φ (0, 0) := by simp [f]
  have hne : ∀ y ∈ Icc (-1 : ℝ) 1, f y ≠ 0 := fun y hy => h.frameDet_ne_zero (hw y hy)
  rw [← h0]
  have hy' : y ∈ Icc (-1 : ℝ) 1 := abs_le.1 hy
  have hI : uIcc y 0 ⊆ Icc (-1) 1 := uIcc_subset_Icc hy' ⟨by norm_num, by norm_num⟩
  by_contra hs
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ uIcc y 0, f z = 0 := by
    refine intermediate_value_uIcc (hc.mono hI) ?_
    rcases lt_or_gt_of_ne (hne y hy') with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne 0 ⟨by norm_num, by norm_num⟩) with h2 | h2
    · exact absurd ((Real.sign_of_neg h1).trans (Real.sign_of_neg h2).symm) hs
    · exact mem_uIcc.2 (.inl ⟨h1.le, h2.le⟩)
    · exact mem_uIcc.2 (.inr ⟨h2.le, h1.le⟩)
    · exact absurd ((Real.sign_of_pos h1).trans (Real.sign_of_pos h2).symm) hs
  exact hne z (hI hz) hz0

/-- The component `k`, in coordinates, as a constant family. -/
private def compFamily (_h : IsBox L a b Φ) (k : Fin n) : ℝ → ℝ → ℝ × ℝ × ℝ :=
  fun _ s => Knot.coords3 (L k s)

/-- The family of the circles of centres `x u` and radii `r u`, in coordinates. -/
private def ringFamily (_h : IsBox L a b Φ) (x r : ℝ → ℝ) : ℝ → ℝ → ℝ × ℝ × ℝ :=
  fun u t => Knot.coords3 (Φ (ringPoint (x u) (r u) t))

private theorem contDiff_compFamily (k : Fin n) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => h.compFamily k p.1 p.2) :=
  Knot.coords3.contDiff.comp (((L.contDiff k).of_le ENat.LEInfty.out).comp contDiff_snd)

private theorem compFamily_periodic (k : Fin n) (u s : ℝ) :
    h.compFamily k u (s + 2 * Real.pi) = h.compFamily k u s :=
  congrArg Knot.coords3 (L.periodic k s)

private theorem contDiff_ringFamily {x r : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hr : ContDiff ℝ 2 r)
    (hw : ∀ u, |x u| + |r u| < 5) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => h.ringFamily x r p.1 p.2) := by
  refine Knot.coords3.contDiff.comp (h.contDiffOn_two.comp_contDiff ?_
    fun p => ringPoint_mem_window p.2 (hw p.1))
  exact contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp (hx.comp contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp (hr.comp contDiff_fst)).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp))

private theorem ringFamily_periodic (x r : ℝ → ℝ) (u t : ℝ) :
    h.ringFamily x r u (t + 2 * Real.pi) = h.ringFamily x r u t := by
  simp only [ringFamily, ringPoint]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Where the component meets a circle of the family. -/
private theorem cases_of_eq {x r : ℝ → ℝ} {k : Fin n} {u s t : ℝ} (hw : |x u| + |r u| < 5)
    (e : h.compFamily k u s = h.ringFamily x r u t) :
    L k s = Φ (ringPoint (x u) (r u) t) ∧
      (k = b ∧ (ringPoint (x u) (r u) t).2 = 1 ∨ k = a ∧ (ringPoint (x u) (r u) t).2 = -1) :=
  ⟨Knot.coords3_injective e,
    h.inter k s _ (ringPoint_mem_window t hw) (Knot.coords3_injective e)⟩

/-- The linking integral does not change along circles that miss both strands. -/
private theorem eq_of_miss {x r : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hr : ContDiff ℝ 2 r)
    (hw : ∀ u, |x u| + |r u| < 5) {u u' : ℝ}
    (hmiss : ∀ v ∈ uIcc u u', |1 - x v| ≠ |r v| ∧ |-1 - x v| ≠ |r v|) (k : Fin n) :
    gaussLinking (2 * Real.pi) (h.compFamily k u) (h.ringFamily x r u) =
      gaussLinking (2 * Real.pi) (h.compFamily k u') (h.ringFamily x r u') := by
  refine gaussLinking_eq_of_disjoint_on_uIcc (h.contDiff_compFamily k)
    (h.contDiff_ringFamily hx hr hw) (h.compFamily_periodic k) (h.ringFamily_periodic x r)
    fun v hv s t e => ?_
  rcases (h.cases_of_eq (hw v) e).2 with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact (hmiss v hv).1 (abs_sub_of_ringPoint_eq (c := 1) (by rw [h2]; simp))
  · exact (hmiss v hv).2 (abs_sub_of_ringPoint_eq (c := -1) (by rw [h2]; simp))

/-- The jump where the circles pass over the strand `z = c` of the component `j`, which runs with
speed `ρ` in the direction of `u`. -/
private theorem jump {x r : ℝ → ℝ} (hx : ContDiff ℝ 2 x) (hr : ContDiff ℝ 2 r)
    (hw : ∀ u, |x u| + |r u| < 5) {c c' s₀ ρ : ℝ} {j j' : Fin n}
    (hjc : ∀ k s, ∀ p ∈ window, L k s = Φ p → (k = j ∧ p.2 = (c : ℂ)) ∨ (k = j' ∧ p.2 = (c' : ℂ)))
    (hseg : ∀ u, |u| < 2 → Φ (u, (c : ℂ)) = L j (s₀ + ρ * u))
    (hc : c - x 0 = -r 0) (hr0 : r 0 ≠ 0) (hρ : ρ ≠ 0) (hd : deriv x 0 - deriv r 0 ≠ 0)
    (honly : ∀ u ∈ Icc (-1 : ℝ) 1, |c - x u| = |r u| → u = 0)
    (hmiss : ∀ u ∈ Icc (-1 : ℝ) 1, |c' - x u| ≠ |r u|) (k : Fin n) :
    gaussLinking (2 * Real.pi) (h.compFamily k 1) (h.ringFamily x r 1) -
      gaussLinking (2 * Real.pi) (h.compFamily k (-1)) (h.ringFamily x r (-1)) =
      if k = j then 4 * Real.pi *
        Real.sign (-(ρ⁻¹ * r 0 * (deriv x 0 - deriv r 0)) * frameDet Φ (0, (c : ℂ))) else 0 := by
  have hmiss' : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ t, (ringPoint (x u) (r u) t).2 ≠ (c' : ℂ) :=
    fun u hu t e => hmiss u hu (abs_sub_of_ringPoint_eq e)
  by_cases hk : k = j
  swap
  · rw [if_neg hk, sub_eq_zero]
    refine gaussLinking_eq_of_disjoint_on_uIcc (h.contDiff_compFamily k)
      (h.contDiff_ringFamily hx hr hw) (h.compFamily_periodic k) (h.ringFamily_periodic x r)
      fun v hv s t e => ?_
    rw [uIcc_comm, uIcc_of_le (by norm_num)] at hv
    rcases hjc k s _ (ringPoint_mem_window t (hw v)) (Knot.coords3_injective e) with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hk h1
    · exact hmiss' v hv t h2
  subst hk
  rw [if_pos rfl]
  have hπ : Complex.exp ((Real.pi : ℝ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hpt : ringPoint (x 0) (r 0) Real.pi = (0, (c : ℂ)) := by
    have : (c : ℂ) = (x 0 : ℂ) - r 0 := by
      rw [← Complex.ofReal_sub]
      congr 1
      linarith
    simp [ringPoint, this, hπ, sub_eq_add_neg]
  have hsc : |(0 : ℝ)| < 2 := by simp
  have hwc : ((0 : ℝ), (c : ℂ)) ∈ window := hpt ▸ ringPoint_mem_window _ (hw 0)
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (0, (c : ℂ))) (0, (c : ℂ)) :=
    ((h.contDiffOn_two.differentiableOn (by norm_num)).differentiableAt
      (isOpen_window.mem_nhds hwc)).hasFDerivAt
  set P := fun v => Knot.coords3 (fderiv ℝ Φ (0, (c : ℂ)) v)
  have key : ∀ (γ : ℝ → ℝ × ℂ) (v : ℝ × ℂ) (t : ℝ), γ t = (0, (c : ℂ)) → HasDerivAt γ v t →
      HasDerivAt (fun t => Knot.coords3 (Φ (γ t))) (P v) t := fun γ v t e hγ =>
    Knot.coords3.hasFDerivAt.comp_hasDerivAt t
      (HasFDerivAt.comp_hasDerivAt t (e ▸ hΦ) hγ)
  -- the three velocities
  have dA : deriv (h.compFamily k 0) s₀ = ρ⁻¹ • P (1, 0) := by
    have hev : h.compFamily k 0 =ᶠ[nhds s₀]
        fun s => Knot.coords3 (Φ ((s - s₀) * ρ⁻¹, (c : ℂ))) := by
      have hcont : Continuous fun s : ℝ => |(s - s₀) * ρ⁻¹| := by fun_prop
      filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
        (show |(s₀ - s₀) * ρ⁻¹| < 2 by simp)] with s hs
      show Knot.coords3 (L k s) = _
      rw [hseg _ hs]
      congr 2
      field_simp
      ring
    have hγ : HasDerivAt (fun s : ℝ => ((s - s₀) * ρ⁻¹, (c : ℂ))) (ρ⁻¹, 0) s₀ :=
      ((((hasDerivAt_id' s₀).sub_const s₀).mul_const ρ⁻¹).congr_deriv (one_mul _)).prodMk
        (hasDerivAt_const _ _)
    rw [hev.deriv_eq, (key _ _ s₀ (by simp) hγ).deriv]
    rw [show ((ρ⁻¹ : ℝ), (0 : ℂ)) = ρ⁻¹ • ((1 : ℝ), (0 : ℂ)) by simp]
    simp only [P, map_smul]
  have dB : deriv (h.ringFamily x r 0) Real.pi = (-r 0) • P (0, Complex.I) := by
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.exp (Real.pi * Complex.I) * Complex.I) Real.pi := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := Real.pi)).mul_const Complex.I).cexp
    refine (key (fun t => ringPoint (x 0) (r 0) t) _ Real.pi hpt ((hasDerivAt_const _ _).prodMk
      ((hexp.const_mul ((r 0 : ℂ))).const_add ((x 0 : ℂ))))).deriv.trans ?_
    rw [hπ, show ((0 : ℝ), (r 0 : ℂ) * (-1 * Complex.I)) = (-r 0) • ((0 : ℝ), Complex.I) by
      simp [Complex.real_smul]]
    simp only [P, map_smul]
  have dW : deriv (fun v => h.ringFamily x r v Real.pi) 0 =
      (deriv x 0 - deriv r 0) • P (0, 1) := by
    refine (key (fun v => ringPoint (x v) (r v) Real.pi) _ 0 hpt ((hasDerivAt_const _ _).prodMk
      (((hx.differentiable (by norm_num) 0).hasDerivAt.ofReal_comp).add
        (((hr.differentiable (by norm_num) 0).hasDerivAt.ofReal_comp).mul_const _)))).deriv.trans ?_
    rw [hπ, show ((0 : ℝ), ((deriv x 0 : ℝ) : ℂ) + ((deriv r 0 : ℝ) : ℂ) * -1) =
      (deriv x 0 - deriv r 0) • ((0 : ℝ), (1 : ℂ)) by simp [Complex.real_smul, sub_eq_add_neg]]
    simp only [P, map_smul]
  have dV : deriv (fun v => h.compFamily k v s₀) 0 = 0 := by simp [compFamily]
  have hdet : det3 (deriv (h.compFamily k 0) s₀) (deriv (h.ringFamily x r 0) Real.pi)
      (deriv (fun v => h.compFamily k v s₀) 0 - deriv (fun v => h.ringFamily x r v Real.pi) 0) =
      -(ρ⁻¹ * r 0 * (deriv x 0 - deriv r 0)) * frameDet Φ (0, (c : ℂ)) := by
    rw [dA, dB, dW, dV]
    simp only [det3, frameDet, P, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero, smul_eq_mul]
    ring
  have hne0 : -(ρ⁻¹ * r 0 * (deriv x 0 - deriv r 0)) * frameDet Φ (0, (c : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero hρ) hr0) hd))
      (h.frameDet_ne_zero hwc)
  rw [← hdet]
  have hs0 : L k s₀ = Φ (0, (c : ℂ)) := by rw [hseg 0 hsc, mul_zero, add_zero]
  refine gaussLinking_jump (by positivity) (by norm_num) one_pos (h.contDiff_compFamily k)
    (h.contDiff_ringFamily hx hr hw) (h.compFamily_periodic k) (h.ringFamily_periodic x r)
    (by simp [compFamily, ringFamily, hpt, hs0]) (fun u hu s t e => ?_) (hdet ▸ hne0)
  have e' := Knot.coords3_injective e
  rcases hjc k s _ (ringPoint_mem_window t (hw u)) e' with ⟨-, h2⟩ | ⟨-, h2⟩
  swap
  · exact absurd h2 (hmiss' u hu t)
  have hu0 : u = 0 := honly u hu (abs_sub_of_ringPoint_eq h2)
  subst hu0
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨-, m, hm⟩ := L.injective' k k s s₀ (e'.trans ((congrArg Φ
      (Prod.ext rfl h2 : ringPoint (x 0) (r 0) t = (0, (c : ℂ)))).trans hs0.symm))
    exact ⟨m, by linarith⟩
  · have h3 : Complex.exp (t * Complex.I) = Complex.exp ((Real.pi : ℝ) * Complex.I) := by
      rw [hπ]
      have h4 : (r 0 : ℂ) * Complex.exp (t * Complex.I) = (r 0 : ℂ) * -1 := by
        have : (c : ℂ) = (x 0 : ℂ) - r 0 := by
          rw [← Complex.ofReal_sub]
          congr 1
          linarith
        simp only [ringPoint] at h2
        linear_combination h2 + this
      exact mul_left_cancel₀ (by exact_mod_cast hr0) h4
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨m, ?_⟩
    have := congrArg Complex.im hm
    simp at this
    linarith

/-- The linking integral of a component with the crossing circle. -/
theorem linkingIntegral_circle :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ k, Knot.linkingIntegral (L k)
      (fun t => Φ (0, 3 * Complex.exp (t * Complex.I))) =
      4 * Real.pi * (σ * ((if k = a then 1 else 0) - if k = b then 1 else 0) : ℤ) := by
  obtain ⟨sb, rb, hrb, hb⟩ := h.segment_one
  obtain ⟨sa, ra, hra, ha⟩ := h.segment_neg_one
  obtain ⟨σ, hσ, hσs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ Real.sign (frameDet Φ (0, 0)) = σ := by
    rcases lt_or_gt_of_ne (h.frameDet_ne_zero (q := (0, 0)) ⟨by simp, by simp⟩) with h1 | h1
    · exact ⟨-1, .inr rfl, by simp [Real.sign_of_neg h1]⟩
    · exact ⟨1, .inl rfl, by simp [Real.sign_of_pos h1]⟩
  refine ⟨σ, hσ, fun k => ?_⟩
  -- the shift of the first family
  set s := Real.sin 1 / 2 with hs
  have hs0 : 0 < s := by
    have := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
    positivity
  have hs1 : s ≤ 1 / 2 := by have := Real.sin_le_one 1; linarith
  have hsin : ∀ u, |Real.sin u| ≤ 1 := Real.abs_sin_le_one
  have hmono : ∀ u ∈ Icc (-1 : ℝ) 1, Real.sin u = 0 → u = 0 := fun u hu e =>
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_gt_three, hu.1])
      (by linarith [Real.pi_gt_three, hu.2])).1 e
  -- passing over `z = -1`
  set x₁ : ℝ → ℝ := fun u => 1 + Real.sin u / 2
  have hx₁ : ContDiff ℝ 2 x₁ := contDiff_const.add (Real.contDiff_sin.div_const 2)
  have hb₁ : ∀ u, |x₁ u - 1| ≤ 1 / 2 := fun u => by
    have := hsin u
    rw [abs_le] at this ⊢
    constructor <;> simp only [x₁] <;> linarith
  have J₁ := h.jump (c := -1) (c' := 1) (j := a) (j' := b) (s₀ := sa) (ρ := ra) hx₁
    (r := fun _ => (2 : ℝ)) contDiff_const
    (fun u => by have := abs_le.1 (hb₁ u); rw [abs_of_pos (by linarith : (0 : ℝ) < x₁ u)]; norm_num; linarith)
    (fun k s p hp e => by simpa using (h.inter k s p hp e).symm)
    (by simpa using ha) (by norm_num [x₁]) (by norm_num) hra.ne'
    (by simp [x₁])
    (fun u hu e => hmono u hu (by
      have := abs_le.1 (hb₁ u)
      rw [abs_of_nonpos (by linarith), abs_two] at e
      simp only [x₁] at e
      linarith))
    (fun u _ e => by rw [abs_sub_comm, abs_two] at e; linarith [hb₁ u])
    k
  -- passing over `z = 1`
  set r₂ : ℝ → ℝ := fun u => s - s * Real.sin u / 2
  have hr₂ : ContDiff ℝ 2 r₂ :=
    contDiff_const.sub ((contDiff_const.mul Real.contDiff_sin).div_const 2)
  have hb₂ : ∀ u, 0 < r₂ u ∧ r₂ u ≤ 1 := fun u => by
    have := abs_le.1 (hsin u)
    constructor <;> simp only [r₂] <;> nlinarith
  have J₂ := h.jump (c := 1) (c' := -1) (j := b) (j' := a) (s₀ := sb) (ρ := -rb)
    (x := fun _ => 1 + s) contDiff_const hr₂
    (fun u => by rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + s), abs_of_pos (hb₂ u).1]
                 linarith [(hb₂ u).2])
    (fun k s p hp e => by simpa using h.inter k s p hp e)
    (by simpa [sub_eq_add_neg] using hb) (by simp [r₂]) (hb₂ 0).1.ne' (neg_ne_zero.2 hrb.ne')
    (by simp [r₂, hs0.ne'])
    (fun u hu e => hmono u hu (by
      rw [abs_of_pos (hb₂ u).1, abs_of_nonpos (by linarith)] at e
      simp only [r₂] at e
      exact (mul_eq_zero.1 (by linarith : s * Real.sin u = 0)).resolve_left hs0.ne'))
    (fun u _ e => by
      rw [abs_of_pos (hb₂ u).1, abs_of_nonpos (by linarith)] at e
      linarith [(hb₂ u).2])
    k
  -- from the crossing circle to the first family
  have hw : ∀ u, 0 ≤ (1 + Real.sin u) / 2 ∧ (1 + Real.sin u) / 2 ≤ 1 := fun u => by
    have := abs_le.1 (hsin u)
    constructor <;> linarith
  have hsu : ContDiff ℝ 2 fun u : ℝ => (1 + Real.sin u) / 2 :=
    (contDiff_const.add Real.contDiff_sin).div_const 2
  have E₀ := h.eq_of_miss (x := fun u => (1 + Real.sin u) / 2 * (1 - s))
    (r := fun u => 3 - (1 + Real.sin u) / 2) (hsu.mul contDiff_const) (contDiff_const.sub hsu)
    (fun u => by
      have := hw u
      rw [abs_of_nonneg (by nlinarith), abs_of_pos (by linarith)]
      nlinarith)
    (u := -(Real.pi / 2)) (u' := Real.pi / 2) (fun v _ => by
      have := hw v
      set w := (1 + Real.sin v) / 2
      constructor <;> intro e <;> rw [abs_of_pos (by linarith : (0 : ℝ) < 3 - w)] at e
      · rw [abs_of_nonneg (by nlinarith)] at e
        nlinarith
      · rw [abs_of_nonpos (by nlinarith)] at e
        nlinarith) k
  -- between the two families
  have E₁ := h.eq_of_miss (x := fun _ => 1 + s)
    (r := fun u => 2 + (1 + Real.sin u) / 2 * (r₂ (-1) - 2)) contDiff_const
    (contDiff_const.add (hsu.mul contDiff_const))
    (fun u => by
      have := hw u
      have := hb₂ (-1)
      rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + s), abs_of_nonneg (by nlinarith)]
      nlinarith)
    (u := -(Real.pi / 2)) (u' := Real.pi / 2) (fun v _ => by
      have := hw v
      have := hb₂ (-1)
      have h3 : s < r₂ (-1) := by simp [r₂, Real.sin_neg]; nlinarith
      set w := (1 + Real.sin v) / 2
      have hr : r₂ (-1) ≤ 2 + w * (r₂ (-1) - 2) := by nlinarith
      have hr' : 2 + w * (r₂ (-1) - 2) ≤ 2 := by nlinarith
      constructor <;> intro e <;>
        rw [abs_of_pos (by linarith : (0 : ℝ) < 2 + w * (r₂ (-1) - 2)),
          abs_of_nonpos (by linarith)] at e <;> linarith) k
  -- to a point
  have E₂ := h.eq_of_miss (x := fun _ => 1 + s)
    (r := fun u => (1 - (1 + Real.sin u) / 2) * r₂ 1) contDiff_const
    ((contDiff_const.sub hsu).mul contDiff_const)
    (fun u => by
      have := hw u
      have := hb₂ 1
      rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + s), abs_of_nonneg (by nlinarith)]
      nlinarith)
    (u := -(Real.pi / 2)) (u' := Real.pi / 2) (fun v _ => by
      have := hw v
      have := hb₂ 1
      have h3 : r₂ 1 < s := by simp [r₂]; nlinarith
      set w := (1 + Real.sin v) / 2
      constructor <;> intro e <;>
        rw [abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ (1 - w) * r₂ 1),
          abs_of_nonpos (by linarith)] at e <;> nlinarith) k
  -- assembly
  set gl := fun x r : ℝ =>
    gaussLinking (2 * Real.pi) (fun t => Knot.coords3 (L k t))
      (fun t => Knot.coords3 (Φ (ringPoint x r t)))
  have hI : Knot.linkingIntegral (L k) (fun t => Φ (0, 3 * Complex.exp (t * Complex.I))) =
      gl 0 3 := by
    simp [gl, Knot.linkingIntegral, ringPoint]
  have hpt : gl (1 + s) 0 = 0 := by
    have := Knot.linkingIntegral_const_right (L k) (Φ (0, ((1 + s : ℝ) : ℂ)))
    simpa [gl, Knot.linkingIntegral, ringPoint] using this
  have hgl : ∀ x r u, gaussLinking (2 * Real.pi) (h.compFamily k u) (h.ringFamily x r u) =
      gl (x u) (r u) := fun _ _ _ => rfl
  simp only [hgl] at E₀ E₁ E₂ J₁ J₂
  have e₀ : gl 0 3 = gl (1 - s) 2 := by
    norm_num [Real.sin_neg] at E₀
    exact E₀
  have e₁ : gl (1 + s) 2 = gl (1 + s) (r₂ (-1)) := by
    simpa [Real.sin_neg] using E₁
  have e₂ : gl (1 + s) (r₂ 1) = gl (1 + s) 0 := by
    simpa [Real.sin_neg] using E₂
  have hd₁ : deriv x₁ 0 = 1 / 2 := by simp [x₁]
  have hd₂ : deriv r₂ 0 = -s / 2 := by simp [r₂, neg_div]
  have j₁ : gl (1 + s) 2 - gl (1 - s) 2 =
      if k = a then 4 * Real.pi * (-σ : ℝ) else 0 := by
    have hsgn : Real.sign (-(ra⁻¹ * 2 * (deriv x₁ 0 - deriv (fun _ : ℝ => (2 : ℝ)) 0)) *
        frameDet Φ (0, ((-1 : ℝ) : ℂ))) = -σ := by
      rw [hd₁, deriv_const, show -(ra⁻¹ * 2 * (1 / 2 - 0)) * frameDet Φ (0, ((-1 : ℝ) : ℂ)) =
        -(ra⁻¹ * frameDet Φ (0, ((-1 : ℝ) : ℂ))) by ring, Real.sign_neg]
      rw [sign_mul_of_pos (inv_pos.2 hra), h.sign_frameDet (by simp), hσs]
    rw [hsgn] at J₁
    simpa [x₁, Real.sin_neg, neg_div, ← sub_eq_add_neg, ← hs] using J₁
  have j₂ : gl (1 + s) (r₂ 1) - gl (1 + s) (r₂ (-1)) =
      if k = b then 4 * Real.pi * (σ : ℝ) else 0 := by
    have hsgn : Real.sign (-((-rb)⁻¹ * r₂ 0 * (deriv (fun _ : ℝ => 1 + s) 0 - deriv r₂ 0)) *
        frameDet Φ (0, ((1 : ℝ) : ℂ))) = σ := by
      rw [hd₂, deriv_const, show -((-rb)⁻¹ * r₂ 0 * (0 - -s / 2)) *
        frameDet Φ (0, ((1 : ℝ) : ℂ)) =
          (rb⁻¹ * r₂ 0 * (s / 2)) * frameDet Φ (0, ((1 : ℝ) : ℂ)) by rw [inv_neg]; ring]
      rw [sign_mul_of_pos (by have := (hb₂ 0).1; positivity), h.sign_frameDet (by simp), hσs]
    rw [hsgn] at J₂
    simpa using J₂
  rw [hI]
  push_cast
  split_ifs at j₁ j₂ ⊢ with h1 h2 h2 <;> linarith

/-- **The crossing circle links the two strands oppositely.** -/
theorem linkingNumber_circle {K : Knot.Link (𝓡 3) E (n + 1)}
    (hK : ∀ k t, K k.castSucc t = L k t)
    (hc : ∀ t : ℝ, K (Fin.last n) t = Φ (0, 3 * Complex.exp (t * Complex.I))) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ k, K.linkingNumber k.castSucc (Fin.last n) =
      σ * ((if k = a then 1 else 0) - if k = b then 1 else 0) := by
  obtain ⟨σ, hσ, hl⟩ := h.linkingIntegral_circle
  refine ⟨σ, hσ, fun k => ?_⟩
  rw [K.linkingNumber_of_ne (Fin.castSucc_lt_last k).ne, show K k.castSucc = L k from funext (hK k),
    show K (Fin.last n) = fun t : ℝ => Φ (0, 3 * Complex.exp (t * Complex.I)) from funext hc, hl k,
    mul_div_cancel_left₀ _ (by positivity), round_intCast]

/-- The crossing circle links the link zero times in all. -/
theorem sum_linkingNumber_circle {K : Knot.Link (𝓡 3) E (n + 1)}
    (hK : ∀ k t, K k.castSucc t = L k t)
    (hc : ∀ t : ℝ, K (Fin.last n) t = Φ (0, 3 * Complex.exp (t * Complex.I))) :
    ∑ k : Fin n, K.linkingNumber k.castSucc (Fin.last n) = 0 := by
  obtain ⟨σ, -, hl⟩ := h.linkingNumber_circle hK hc
  simp [hl, ← Finset.mul_sum, Finset.sum_sub_distrib]

end IsBox

end Kirby.CrossingCircle

end
