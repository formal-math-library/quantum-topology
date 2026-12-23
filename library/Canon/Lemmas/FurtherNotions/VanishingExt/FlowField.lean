/-
Flows that multiply the values of a holomorphic function by a given complex number.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Flows that multiply the values of a holomorphic function

Let `f` be a holomorphic function on a ball with `‖f‖ ^ (1 - κ) ≤ C ‖df‖`, where `κ > 0`.  For every
complex number `ζ` there is a flow that multiplies the values of `f` by `exp (ζ t)` and moves a
point `b` by at most a constant times `‖f b‖ ^ κ`.

## Main results

* `FurtherNotions.VanishingExt.exists_flow_off_zeros`: the flow of a vector field that is smooth off the
  zeros of a function.
* `FurtherNotions.VanishingExt.exists_flow_mul`: the flows that multiply the values of `f`.
-/

open Set Filter Topology Metric
open scoped ContDiff NNReal ComplexConjugate

namespace FurtherNotions.VanishingExt

/-! ### Flows off the zeros of a function

Let `w` be a vector field of compact support on a finite-dimensional space, smooth off the zeros of
a smooth function `g ≥ 0` and zero on them, along which `g` changes at most exponentially:
`|dg (w)| ≤ c g`. Then a solution never reaches a zero of `g`, so `w` has a global flow, which is
smooth off the zeros of `g`. -/

section OffZeros

/-- A function on the line with `G' + c G ≥ 0` decreases at most exponentially. -/
theorem exp_mul_le_of_deriv_add_nonneg {G G' : ℝ → ℝ} {c : ℝ} (hG : ∀ t, HasDerivAt G (G' t) t)
    (h : ∀ t, 0 ≤ c * G t + G' t) {s t : ℝ} (hst : s ≤ t) :
    Real.exp (-(c * (t - s))) * G s ≤ G t := by
  have h1 : Monotone fun t => Real.exp (c * t) * G t :=
    monotone_of_hasDerivAt_nonneg (f' := fun t => Real.exp (c * t) * (c * G t + G' t))
      (fun t => by
        refine (((hasDerivAt_id t).const_mul c).exp.mul (hG t)).congr_deriv ?_
        simp only [id, mul_one]
        ring)
      fun t => mul_nonneg (Real.exp_pos _).le (h t)
  have h2 := mul_le_mul_of_nonneg_left (h1 hst) (Real.exp_pos (-(c * t))).le
  simp only [← mul_assoc, ← Real.exp_add] at h2
  rw [neg_add_cancel, Real.exp_zero, one_mul] at h2
  rwa [show -(c * (t - s)) = -(c * t) + c * s by ring]

/-- A function on the line whose derivative is at most `c` times its value changes at most
exponentially. -/
theorem exp_mul_le_of_abs_deriv_le {G G' : ℝ → ℝ} {c : ℝ} (hG : ∀ t, HasDerivAt G (G' t) t)
    (h : ∀ t, |G' t| ≤ c * G t) (s t : ℝ) : Real.exp (-(c * |t - s|)) * G s ≤ G t := by
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact exp_mul_le_of_deriv_add_nonneg hG (fun t => by linarith [(abs_le.1 (h t)).1]) hst
  · rw [abs_of_nonpos (sub_nonpos.2 hst)]
    have h1 := exp_mul_le_of_deriv_add_nonneg (G := G ∘ Neg.neg) (G' := fun t => -G' (-t)) (c := c)
      (fun t => by simpa using (hG (-t)).scomp t (hasDerivAt_neg t))
      (fun t => by
        have := (abs_le.1 (h (-t))).2
        simp only [Function.comp_apply]
        linarith) (neg_le_neg hst)
    simp only [Function.comp_apply, neg_neg] at h1
    convert h1 using 4
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The flow off the zeros of a function.** -/
theorem exists_flow_off_zeros {w : E → E} {g : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hw : HasCompactSupport w) (hg : ContDiff ℝ ∞ g) (hg0 : ∀ b, 0 ≤ g b)
    (hsm : ∀ b, g b ≠ 0 → ContDiffAt ℝ ∞ w b) (hw0 : ∀ b, g b = 0 → w b = 0)
    (hgw : ∀ b, |fderiv ℝ g b (w b)| ≤ c * g b) :
    ∃ Θ : ℝ → E → E, (∀ b, Θ 0 b = b) ∧ (∀ s t b, Θ (s + t) b = Θ s (Θ t b)) ∧
      (∀ t b, HasDerivAt (fun s => Θ s b) (w (Θ t b)) t) ∧
      (∀ t b, w b = 0 → Θ t b = b) ∧
      (∀ t b, Real.exp (-(c * |t|)) * g b ≤ g (Θ t b)) ∧
      ∀ t b, g b ≠ 0 → ContDiffAt ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) (t, b) := by
  -- the fields cut off near the zeros
  let l : ℕ → E → ℝ := fun k b => Real.smoothTransition (Real.exp k * g b - 1)
  have hl : ∀ k, ContDiff ℝ ∞ (l k) := fun k =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hg).sub contDiff_const)
  have hl0 : ∀ k b, 0 ≤ l k b := fun k b => Real.smoothTransition.nonneg _
  have hl1 : ∀ k b, l k b ≤ 1 := fun k b => Real.smoothTransition.le_one _
  have hle : ∀ (k : ℕ) b, 2 * Real.exp (-k) ≤ g b → l k b = 1 := fun k b h => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos (k : ℝ)).le
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    linarith
  have hwk : ∀ k, ContDiff ℝ ∞ fun b => l k b • w b := fun k => by
    refine contDiff_iff_contDiffAt.2 fun b => ?_
    by_cases hb : g b = 0
    · have h1 : ∀ᶠ a in 𝓝 b, l k a • w a = 0 := by
        have h2 : ∀ᶠ a in 𝓝 b, Real.exp k * g a < 1 := by
          have h3 : Continuous fun a => Real.exp k * g a := continuous_const.mul hg.continuous
          exact h3.continuousAt.eventually_lt continuousAt_const (by simp [hb])
        filter_upwards [h2] with a ha
        rw [show l k a = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · exact (hl k).contDiffAt.smul (hsm b hb)
  have hsk : ∀ k, HasCompactSupport fun b => l k b • w b := fun k => hw.smul_left
  choose Θ hΘc hΘ0 hΘd hΘa hΘz using fun k => SmoothFlow.exists_contDiff_flow (hwk k) (hsk k)
  -- the function changes at most exponentially
  have hbd : ∀ k t b, Real.exp (-(c * |t|)) * g b ≤ g (Θ k t b) := fun k t b => by
    have h1 := exp_mul_le_of_abs_deriv_le (G := fun s => g (Θ k s b))
      (G' := fun s => fderiv ℝ g (Θ k s b) (l k (Θ k s b) • w (Θ k s b))) (c := c)
      (fun s => ((hg.differentiable (by simp)) (Θ k s b)).hasFDerivAt.comp_hasDerivAt s (hΘd k s b))
      (fun s => by
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (hl0 k _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hl1 k _)).trans (hgw _)) 0 t
    simpa [hΘ0] using h1
  let P : ℕ → ℝ → E → Prop := fun k t b => 2 * Real.exp (-k) * Real.exp (c * |t|) ≤ g b
  have hP : ∀ {k t b}, P k t b → ∀ s, |s| ≤ |t| → ∀ k', 2 * Real.exp (-k) ≤ g (Θ k' s b) :=
    fun {k t b} h s hs k' => by
      refine le_trans ?_ (hbd k' s b)
      have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(c * |s|))).le
      refine le_trans ?_ h1
      rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
      nlinarith
  -- the flows agree where they are not cut off
  have hcomp : ∀ {k k' t b}, k ≤ k' → P k t b → Θ k' t b = Θ k t b := by
    intro k k' t b hk h
    obtain ⟨K, -, hK, -⟩ :=
      SmoothFlow.exists_lipschitzWith_bound ((hwk k').of_le (by simp)) (hsk k')
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hΘ0, hΘ0]
    have ht' : 0 < |t| := abs_pos.2 ht
    have hkk : Real.exp (-(k' : ℝ)) ≤ Real.exp (-(k : ℝ)) :=
      Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hk))
    refine ODE_solution_unique_of_mem_Icc (v := fun _ b => l k' b • w b) (s := fun _ => univ)
      (K := K) (a := -|t|) (b := |t|) (t₀ := 0) (f := fun s => Θ k' s b) (g := fun s => Θ k s b)
      (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, ht'⟩
      (fun s _ => (hΘd k' s b).continuousAt.continuousWithinAt) (fun s _ => hΘd k' s b)
      (fun _ _ => mem_univ _) (fun s _ => (hΘd k s b).continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun _ _ => mem_univ _) (by simp only [hΘ0]) ⟨neg_abs_le t, le_abs_self t⟩
    have hs' : |s| ≤ |t| := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    have h1 := hP h s hs' k
    have h2 := hΘd k s b
    rw [hle k _ h1] at h2
    rwa [hle k' _ (by linarith)]
  have hmono : ∀ {k t t' b}, |t'| ≤ |t| → P k t b → P k t' b := fun {k t t' b} h hk =>
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hc))
      (by positivity)) hk
  have hex : ∀ t b, g b ≠ 0 → ∃ k : ℕ, 2 * Real.exp (-k) * Real.exp (c * |t|) < g b := by
    intro t b hb
    have h1 : Tendsto (fun k : ℕ => 2 * Real.exp (-k) * Real.exp (c * |t|)) atTop
        (𝓝 (2 * 0 * Real.exp (c * |t|))) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
        2).mul_const _
    rw [mul_zero, zero_mul] at h1
    exact (h1.eventually (gt_mem_nhds ((hg0 b).lt_of_ne' hb))).exists
  choose! N hN using hex
  -- a point where `g` vanishes is fixed
  have hfix : ∀ k t b, w b = 0 → Θ k t b = b := fun k t b hb => hΘz k t b (by simp [hb])
  have heq : ∀ {k t b}, g b ≠ 0 → P k t b → Θ (N t b) t b = Θ k t b := fun {k t b} hb hk => by
    rcases le_total k (N t b) with h | h
    · exact hcomp h hk
    · exact (hcomp h (hN t b hb).le).symm
  have hloc : ∀ t b, g b ≠ 0 → ∀ᶠ p : ℝ × E in 𝓝 (t, b), g p.2 ≠ 0 ∧ P (N t b) p.1 p.2 := by
    intro t b hb
    have h1 : Continuous fun p : ℝ × E => 2 * Real.exp (-(N t b : ℝ)) * Real.exp (c * |p.1|) := by
      fun_prop
    have h2 : Continuous fun p : ℝ × E => g p.2 := hg.continuous.comp continuous_snd
    filter_upwards [h1.continuousAt.eventually_lt h2.continuousAt (hN t b hb)] with p hp
    exact ⟨(lt_trans (by positivity) hp).ne', hp.le⟩
  refine ⟨fun t b => Θ (N t b) t b, fun b => hΘ0 _ b, fun s t b => ?_, fun t b => ?_,
    fun t b hb => hfix _ t b hb, fun t b => hbd _ t b, fun t b hb => ?_⟩
  · by_cases hb : g b = 0
    · simp only [hfix _ _ b (hw0 b hb)]
    · have h0 := (hN (|s| + |t|) b hb).le
      set K := N (|s| + |t|) b
      have habs : |(|s| + |t|)| = |s| + |t| := abs_of_nonneg (by positivity)
      have h1 : P K t b := hmono (by rw [habs]; linarith [abs_nonneg s]) h0
      have h2 : P K (s + t) b := hmono (by rw [habs]; exact abs_add_le s t) h0
      have h3 : P K s (Θ K t b) := by
        refine le_trans ?_ (hbd K t b)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le)
        rw [habs, mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      have h4 : g (Θ K t b) ≠ 0 := (lt_of_lt_of_le (by positivity) h3).ne'
      simp only [heq hb h1, heq hb h2, heq h4 h3, hΘa]
  · by_cases hb : g b = 0
    · simp only [hfix _ _ b (hw0 b hb), hw0 b hb]
      exact hasDerivAt_const t b
    · have h1 : ∀ᶠ s in 𝓝 t, Θ (N s b) s b = Θ (N t b) s b :=
        ((Continuous.prodMk_left b).tendsto t).eventually (hloc t b hb) |>.mono
          fun s hs => heq hs.1 hs.2
      refine HasDerivAt.congr_of_eventuallyEq ?_ h1
      have h2 := hΘd (N t b) t b
      rwa [hle _ _ (hP (hN t b hb).le t le_rfl _), one_smul] at h2
  · exact (hΘc (N t b)).contDiffAt.congr_of_eventuallyEq
      ((hloc t b hb).mono fun p hp => heq hp.1 hp.2)

end OffZeros

/-! ### The flows of a holomorphic function

Off the zeros of `f` there is a smooth vector field `v` with `df (v) = f` and
`‖v‖ ≤ C' ‖f‖ / ‖df‖ ≤ C'' ‖f‖ ^ κ`. For a complex number `ζ` the flow of `ζ v`, cut off near the
edge of the ball, multiplies `f` by `exp (ζ t)`, and a point `b` moves by at most a constant times
`‖f b‖ ^ κ`; so the flow is continuous at the zeros of `f` too. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable (E) in
/-- A linear form takes the value one on a vector that depends smoothly on it and whose norm is at
most a constant divided by the norm of the form. -/
theorem exists_smooth_preimage_one :
    ∃ (u : (E →L[ℂ] ℂ) → E) (C : ℝ), 0 ≤ C ∧ (∀ l : E →L[ℂ] ℂ, l ≠ 0 → l (u l) = 1) ∧
      (∀ l, ‖u l‖ * ‖l‖ ≤ C) ∧ ∀ l, l ≠ 0 → ContDiffAt ℝ ∞ u l := by
  let e := Module.finBasis ℂ E
  obtain ⟨C, hC0, hC⟩ := e.exists_opNorm_le (F := ℂ)
  let N : (E →L[ℂ] ℂ) → ℝ := fun l => ∑ i, ‖l (e i)‖ ^ 2
  have hN0 : ∀ l, 0 ≤ N l := fun l => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ∀ l i, ‖l (e i)‖ ≤ Real.sqrt (N l) := fun l i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖l (e i)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have hl : ∀ l, ‖l‖ ≤ C * Real.sqrt (N l) := fun l => hC (Real.sqrt_nonneg _) (hle l)
  have hN : ∀ l, l ≠ 0 → N l ≠ 0 := fun l h0 h => h0 (norm_le_zero_iff.1 (by simpa [h] using hl l))
  let u : (E →L[ℂ] ℂ) → E := fun l => ((N l)⁻¹ : ℝ) • ∑ i, conj (l (e i)) • e i
  have hev : ∀ i, ContDiff ℝ ∞ fun l : E →L[ℂ] ℂ => l (e i) := fun i =>
    ((ContinuousLinearMap.apply ℂ ℂ (e i)).restrictScalars ℝ).contDiff
  refine ⟨u, C * ∑ i, ‖e i‖, by positivity, fun l h => ?_, fun l => ?_, fun l h => ?_⟩
  · have h1 : l (∑ i, conj (l (e i)) • e i) = (N l : ℂ) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, N, Complex.ofReal_sum, Complex.conj_mul',
        Complex.ofReal_pow]
    have h2 : l (u l) = ((N l)⁻¹ : ℝ) • l (∑ i, conj (l (e i)) • e i) := by
      simp only [u]
      exact map_real_smul l l.continuous _ _
    rw [h2, h1, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hN l h),
      Complex.ofReal_one]
  · have h1 : ‖∑ i, conj (l (e i)) • e i‖ ≤ Real.sqrt (N l) * ∑ i, ‖e i‖ := by
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hle l i) (norm_nonneg _)
    rcases eq_or_ne l 0 with rfl | h
    · simp only [norm_zero, mul_zero]
      positivity
    have h2 : ‖u l‖ ≤ (N l)⁻¹ * (Real.sqrt (N l) * ∑ i, ‖e i‖) := by
      simp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hN0 l))]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (hN0 l))
    refine (mul_le_mul h2 (hl l) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have h3 := Real.mul_self_sqrt (hN0 l)
    have h4 := hN l h
    field_simp
    linear_combination (∑ i, ‖e i‖) * h3
  · have h1 : ContDiff ℝ ∞ N := ContDiff.sum fun i _ => (hev i).norm_sq ℝ
    have h2 : ContDiff ℝ ∞ fun l : E →L[ℂ] ℂ => ∑ i, conj (l (e i)) • e i :=
      ContDiff.sum fun i _ => (Complex.conjCLE.contDiff.comp (hev i)).smul contDiff_const
    exact (h1.contDiffAt.inv (hN l h)).smul h2.contDiffAt

omit [FiniteDimensional ℂ E] in
/-- A curve whose speed is at most the derivative of `B` moves by at most the change of `B`. -/
theorem norm_sub_le_of_norm_deriv_le {γ γ' : ℝ → E} {B B' : ℝ → ℝ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hB : ∀ t, HasDerivAt B (B' t) t)
    (h : ∀ t, ‖γ' t‖ ≤ B' t) (s t : ℝ) : ‖γ t - γ s‖ ≤ |B t - B s| := by
  have h1 : ∀ s t, s ≤ t → ‖γ t - γ s‖ ≤ B t - B s := fun s t hst =>
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := s) (b := t)
      (f := fun u => γ u - γ s) (f' := γ') (B := fun u => B u - B s) (B' := B')
      (fun u _ => ((hγ u).sub_const _).continuousAt.continuousWithinAt)
      (fun u _ => ((hγ u).sub_const _).hasDerivWithinAt) (by simp) (fun u => (hB u).sub_const _)
      (fun u _ => h u) ⟨hst, le_rfl⟩
  rcases le_total s t with hst | hst
  · exact (h1 s t hst).trans (le_abs_self _)
  · rw [norm_sub_rev, abs_sub_comm]
    exact (h1 t s hst).trans (le_abs_self _)

/-- **The flow that multiplies the values of a holomorphic function.** Where
`‖f‖ ^ (1 - κ) ≤ C ‖df‖`, there is for every `ζ` of norm at most one a flow that multiplies `f` by
`exp (ζ t)`; a point moves by at most a constant times `‖f‖ ^ κ`. -/
theorem exists_flow_mul {f : E → ℂ} {x : E} {r C κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hf : AnalyticOnNhd ℂ f (ball x r))
    (h : ∀ b ∈ ball x r, ‖f b‖ ^ (1 - κ) ≤ C * ‖fderiv ℂ f b‖) :
    ∃ K, 0 ≤ K ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ e : ℝ → ℝ, e 0 = 0 →
      (∀ t, HasDerivAt e (Real.exp (κ * ζ.re * t)) t) →
      ∃ Θ : ℝ → E → E, (Continuous fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ b, Θ 0 b = b) ∧
        (∀ s t b, Θ (s + t) b = Θ s (Θ t b)) ∧
        (∀ t, ∀ b ∈ ball x (r / 4), ‖Θ t b - b‖ ≤ K * |e t| * ‖f b‖ ^ κ) ∧
        ∀ t b, ‖b - x‖ + K * |e t| * ‖f b‖ ^ κ < r / 4 →
          f (Θ t b) = Complex.exp (ζ * t) * f b := by
  obtain ⟨u, C₁, hC₁, hu1, huC, hus⟩ := exists_smooth_preimage_one E
  -- cut-off functions
  let χ₁ : ContDiffBump x := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let F : E → ℂ := fun b => χ₁ b • f b
  have hχ : ∀ {b}, χ b ≠ 0 → b ∈ ball x (r / 2) := fun {b} hb => by
    rw [← χ.support_eq]
    exact hb
  have hF : ∀ {b}, b ∈ ball x (r / 2) → F =ᶠ[𝓝 b] f := fun {b} hb => by
    filter_upwards [isOpen_ball.mem_nhds hb] with a ha
    simp only [F, χ₁.one_of_mem_closedBall (ball_subset_closedBall ha), one_smul]
  have hfr : ∀ b ∈ ball x r, ContDiffAt ℝ ∞ f b := fun b hb =>
    (hf b hb).contDiffAt.restrict_scalars ℝ
  have hFc : ContDiff ℝ ∞ F := by
    refine contDiff_iff_contDiffAt.2 fun b => ?_
    by_cases hb : b ∈ ball x r
    · exact χ₁.contDiffAt.smul (hfr b hb)
    · have h1 : χ₁ =ᶠ[𝓝 b] 0 := by
        rw [← notMem_tsupport_iff_eventuallyEq, χ₁.tsupport_eq]
        simp only [mem_closedBall, mem_ball, not_le, not_lt, χ₁] at hb ⊢
        linarith
      refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h1] with a ha
      simp [F, ha]
  have hF0 : ∀ {b}, b ∈ ball x (r / 2) → F b = f b := fun hb => (hF hb).eq_of_nhds
  have hfd : ∀ {b}, b ∈ ball x r → f b ≠ 0 → fderiv ℂ f b ≠ 0 := fun {b} hb h0 h1 => by
    have h2 := h b hb
    rw [h1, norm_zero, mul_zero] at h2
    exact absurd h2 (not_le.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _))
  have hr2 : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  refine ⟨|C| * C₁, by positivity, fun ζ hζ e he0 he => ?_⟩
  set K := |C| * C₁ with hK
  -- the vector field
  let w : E → E := fun b => χ b • ((ζ * f b) • u (fderiv ℂ f b))
  have hw0 : ∀ b, F b = 0 → w b = 0 := fun b hb => by
    by_cases hb' : χ b = 0
    · simp [w, hb']
    · rw [hF0 (hχ hb')] at hb
      simp [w, hb]
  have hFw : ∀ b, fderiv ℝ F b (w b) = (χ b : ℂ) * ζ * F b := fun b => by
    by_cases hb' : χ b = 0
    · simp [w, hb']
    have hb := hχ hb'
    rw [(hF hb).fderiv_eq, hF0 hb, ((hf b (hr2 hb)).differentiableAt.fderiv_restrictScalars ℝ)]
    by_cases h0 : f b = 0
    · simp [w, h0]
    · simp only [w, map_smul, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul,
        hu1 _ (hfd (hr2 hb) h0), Complex.real_smul]
      ring
  have hwn : ∀ b, ‖w b‖ ≤ K * ‖F b‖ ^ κ * χ b := fun b => by
    by_cases hb' : χ b = 0
    · simp [w, hb']
    have hb := hχ hb'
    rw [hF0 hb, mul_comm]
    simp only [w]
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    refine mul_le_mul_of_nonneg_left ?_ χ.nonneg
    rw [norm_smul, norm_mul]
    have h1 : ‖f b‖ ≤ ‖f b‖ ^ κ * (|C| * ‖fderiv ℂ f b‖) := by
      rcases eq_or_ne (f b) 0 with h0 | h0
      · rw [h0, norm_zero]
        positivity
      · calc ‖f b‖ = ‖f b‖ ^ κ * ‖f b‖ ^ (1 - κ) := by
              rw [← Real.rpow_add (norm_pos_iff.2 h0), add_sub_cancel, Real.rpow_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left ((h b (hr2 hb)).trans
              (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) (by positivity)
    calc ‖ζ‖ * ‖f b‖ * ‖u (fderiv ℂ f b)‖
        ≤ 1 * (‖f b‖ ^ κ * (|C| * ‖fderiv ℂ f b‖)) * ‖u (fderiv ℂ f b)‖ := by gcongr
      _ = ‖f b‖ ^ κ * |C| * (‖u (fderiv ℂ f b)‖ * ‖fderiv ℂ f b‖) := by ring
      _ ≤ ‖f b‖ ^ κ * |C| * C₁ := mul_le_mul_of_nonneg_left (huC _) (by positivity)
      _ = K * ‖f b‖ ^ κ := by rw [hK]; ring
  have hws : ∀ b, ‖F b‖ ^ 2 ≠ 0 → ContDiffAt ℝ ∞ w b := fun b hb => by
    have hb' : F b ≠ 0 := by simpa using hb
    have hbr : b ∈ ball x r := by
      by_contra hbr
      refine hb' (by
        simp only [F]
        rw [χ₁.zero_of_le_dist (le_trans (by simp only [χ₁]; linarith) (not_lt.1 hbr)), zero_smul])
    have hfb : f b ≠ 0 := fun h0 => hb' (by simp [F, h0])
    have h1 : ContDiffAt ℝ ∞ (fun a => fderiv ℂ f a) b :=
      (hf b hbr).fderiv.contDiffAt.restrict_scalars ℝ
    exact χ.contDiffAt.smul ((contDiffAt_const.mul (hfr b hbr)).smul
      ((hus _ (hfd hbr hfb)).comp b h1))
  obtain ⟨Θ, hΘ0, hΘa, hΘd, hΘz, -, hΘs⟩ := exists_flow_off_zeros (w := w)
    (g := fun b => ‖F b‖ ^ 2) (c := 2) zero_le_two χ.hasCompactSupport.smul_right (hFc.norm_sq ℝ)
    (fun b => sq_nonneg _) hws (fun b hb => hw0 b (by simpa using hb)) (fun b => by
      have h1 := ((hFc.differentiable (by simp)) b).hasFDerivAt.norm_sq
      rw [h1.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, hFw,
        innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
      rw [abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg, sq]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
      exact mul_le_one₀ χ.le_one (norm_nonneg _) hζ)
  have hem : Monotone e := monotone_of_hasDerivAt_nonneg he fun t => (Real.exp_pos _).le
  have hea : ∀ {s t}, s ∈ uIcc 0 t → |e s| ≤ |e t| := fun {s t} hs => by
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      have h1 := hem hs.1
      have h2 := hem hs.2
      rw [he0] at h1
      rwa [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    · rw [uIcc_of_ge ht] at hs
      have h1 := hem hs.1
      have h2 := hem hs.2
      rw [he0] at h2
      rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      exact neg_le_neg h1
  -- the value of `F` along a curve
  have hcur : ∀ b, ∃ τ : ℝ → ℝ, (∀ t, τ t = ∫ s in (0 : ℝ)..t, χ (Θ s b)) ∧
      (∀ t, HasDerivAt τ (χ (Θ t b)) t) ∧ ∀ t, F (Θ t b) = Complex.exp (ζ * τ t) * F b := by
    intro b
    have hc : Continuous fun t => χ (Θ t b) :=
      χ.continuous.comp (continuous_iff_continuousAt.2 fun t => (hΘd t b).continuousAt)
    have hτ : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, χ (Θ s b)) (χ (Θ t b)) t := fun t =>
      (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine ⟨_, fun t => rfl, hτ, fun t => ?_⟩
    set τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, χ (Θ s b) with hτdef
    have h1 : ∀ t, HasDerivAt (fun t => Complex.exp (-(ζ * τ t)) * F (Θ t b)) 0 t := fun t => by
      have h2 : HasDerivAt (fun t => F (Θ t b)) ((χ (Θ t b) : ℂ) * ζ * F (Θ t b)) t := by
        rw [← hFw]
        exact ((hFc.differentiable (by simp)) (Θ t b)).hasFDerivAt.comp_hasDerivAt t (hΘd t b)
      refine ((((hτ t).ofReal_comp.const_mul ζ).neg.cexp).mul h2).congr_deriv ?_
      ring
    have h3 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    have h4 : τ 0 = 0 := intervalIntegral.integral_same
    simp only [h4, hΘ0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at h3
    rw [← h3, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hdisp : ∀ t b, ‖Θ t b - b‖ ≤ K * |e t| * ‖F b‖ ^ κ := fun t b => by
    obtain ⟨τ, hτ0, hτ, hFτ⟩ := hcur b
    have h1 : τ 0 = 0 := by rw [hτ0, intervalIntegral.integral_same]
    have h2 := norm_sub_le_of_norm_deriv_le (γ := fun t => Θ t b)
      (B := fun t => K * ‖F b‖ ^ κ * e (τ t)) (fun t => hΘd t b)
      (fun t => ((he (τ t)).comp t (hτ t)).const_mul _) (fun t => by
        refine (hwn _).trans (le_of_eq ?_)
        have h3 : ‖F (Θ t b)‖ = Real.exp (ζ.re * τ t) * ‖F b‖ := by
          rw [hFτ, norm_mul, Complex.norm_exp]
          simp
        rw [h3, Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
        ring_nf) 0 t
    simp only [hΘ0, h1, he0, mul_zero, sub_zero] at h2
    refine h2.trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity), mul_right_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hea ?_) (by positivity))
      (by positivity)
    have h4 : Monotone τ := monotone_of_hasDerivAt_nonneg hτ fun t => χ.nonneg
    have h5 : Monotone fun t => t - τ t := monotone_of_hasDerivAt_nonneg
      (fun t => (hasDerivAt_id t).sub (hτ t)) fun t => sub_nonneg.2 χ.le_one
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht]
      have h6 := h4 ht
      have h7 := h5 ht
      simp only [h1] at h6 h7
      exact ⟨h6, by linarith⟩
    · rw [uIcc_of_ge ht]
      have h6 := h4 ht
      have h7 := h5 ht
      simp only [h1] at h6 h7
      exact ⟨by linarith, h6⟩
  have hr4 : ball x (r / 4) ⊆ ball x (r / 2) := ball_subset_ball (by linarith)
  refine ⟨Θ, continuous_iff_continuousAt.2 fun ⟨t, b⟩ => ?_, hΘ0, hΘa, fun t b hb => ?_,
    fun t b hb => ?_⟩
  · by_cases hb : F b = 0
    · have h1 : Continuous fun p : ℝ × E => ‖p.2 - b‖ + K * |e p.1| * ‖F p.2‖ ^ κ := by
        have h2 : Continuous e := continuous_iff_continuousAt.2 fun t => (he t).continuousAt
        have h3 : Continuous F := hFc.continuous
        exact ((continuous_snd.sub continuous_const).norm).add
          ((continuous_const.mul (h2.comp continuous_fst).abs).mul
            ((h3.comp continuous_snd).norm.rpow_const fun _ => Or.inr hκ.le))
      have h2 := h1.tendsto (t, b)
      simp only [sub_self, norm_zero, hb, Real.zero_rpow hκ.ne', mul_zero, add_zero] at h2
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) h2)
      simp only [hΘz t b (hw0 b hb)]
      rw [← sub_add_sub_cancel, add_comm]
      exact (norm_add_le _ _).trans (add_le_add_right (hdisp _ _) _)
    · exact (hΘs t b (by simpa using hb)).continuousAt
  · rw [← hF0 (hr4 hb)]
    exact hdisp t b
  · have hb' : b ∈ ball x (r / 4) :=
      mem_ball_iff_norm.2 (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hb)
    obtain ⟨τ, hτ0, -, hFτ⟩ := hcur b
    have h1 : ∀ s ∈ uIcc 0 t, Θ s b ∈ ball x (r / 4) := fun s hs => by
      rw [mem_ball_iff_norm, ← sub_add_sub_cancel (Θ s b) b x]
      refine lt_of_le_of_lt ((norm_add_le _ _).trans ?_) hb
      rw [add_comm]
      refine add_le_add_right ((hdisp s b).trans ?_) _
      rw [hF0 (hr4 hb')]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hea hs) (by positivity))
        (by positivity)
    have h2 : τ t = t := by
      rw [hτ0, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs =>
        χ.one_of_mem_closedBall (ball_subset_closedBall (h1 s hs))]
      simp
    have h3 := hFτ t
    rwa [h2, hF0 (hr4 (h1 t right_mem_uIcc)), hF0 (hr4 hb')] at h3

end FurtherNotions.VanishingExt
