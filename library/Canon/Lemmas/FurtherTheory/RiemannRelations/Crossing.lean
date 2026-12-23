/-
The integral of the dual form of a loop along a loop that crosses it once.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.DualForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Loops which cross once

Let a loop `γ` cross a loop `δ` in one point, with independent tangents.  Take a weak solution along
`δ` which is a dipole with poles on the two sides of the crossing point and is one next to the rest
of `γ`.  Its logarithm along `γ` changes by `2 π i`, so the imaginary part of the integral of the
dual form of `δ` along `γ` is `-π`.

## Main results

* `log_crossing`: the change of the logarithm of `(z - a) / (z - b)`.
* `IsDualForm.im_eq_neg_pi_of_crossing`.
-/

open Set Filter Metric StableMappingClass.Moduli RiemannSurface CurveField.Complex Complex
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

/-- The argument in the upper half plane. -/
theorem arg_mem_Ioo_of_im_pos {z : ℂ} (h : 0 < z.im) : 0 < arg z ∧ arg z < π := by
  refine ⟨(arg_nonneg_iff.2 h.le).lt_of_ne fun h0 => ?_, (arg_le_pi z).lt_of_ne fun h0 => ?_⟩
  · exact h.ne' (arg_eq_zero_iff.1 h0.symm).2
  · exact h.ne' (arg_eq_pi_iff.1 h0).2

/-- The logarithms of `1 - w` and `1 - 1 / w` off the real axis. -/
theorem log_one_sub_sub_log_one_sub_inv {w : ℂ} (hw : w.im ≠ 0) :
    log (1 - w) - log (1 - w⁻¹) = log (-w) := by
  have hw0 : w ≠ 0 := fun h => hw (by simp [h])
  have hw1 : 1 - w ≠ 0 := fun h => hw (by rw [← sub_eq_zero.1 h, one_im])
  have h1 : 1 - w⁻¹ = (1 - w) / (-w) := by field_simp; ring
  have h2 : 1 - w⁻¹ ≠ 0 := h1 ▸ div_ne_zero hw1 (neg_ne_zero.2 hw0)
  have hexp : exp (log (1 - w) - log (1 - w⁻¹)) = exp (log (-w)) := by
    rw [exp_sub, exp_log hw1, exp_log h2, exp_log (neg_ne_zero.2 hw0), h1]
    field_simp
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hexp
  have him := congrArg im hn
  simp only [sub_im, log_im, add_im, mul_im, intCast_re, intCast_im, mul_re, ofReal_re, ofReal_im,
    I_re, I_im, re_ofNat, im_ofNat] at him
  have hinv : (1 - w⁻¹).im = w.im / normSq w := by simp [inv_im, neg_div]
  have hpos : 0 < normSq w := normSq_pos.2 hw0
  have key : (n : ℝ) < 1 ∧ (-1 : ℝ) < n := by
    rcases hw.lt_or_gt with h | h
    · have e1 := arg_mem_Ioo_of_im_pos (z := 1 - w) (by simpa using h)
      have e2 := arg_neg_iff.2 (show (1 - w⁻¹).im < 0 by
        rw [hinv]; exact div_neg_of_neg_of_pos h hpos)
      have e3 := neg_pi_lt_arg (1 - w⁻¹)
      have e4 := arg_mem_Ioo_of_im_pos (z := -w) (by simpa using h)
      constructor <;> nlinarith [Real.pi_pos]
    · have e1 := arg_neg_iff.2 (show (1 - w).im < 0 by simpa using h)
      have e2 := arg_mem_Ioo_of_im_pos (z := 1 - w⁻¹) (by rw [hinv]; exact div_pos h hpos)
      have e3 := neg_pi_lt_arg (1 - w)
      have e4 := arg_neg_iff.2 (show (-w).im < 0 by simpa using h)
      have e5 := neg_pi_lt_arg (-w)
      constructor <;> nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast key.1
    have h2 : -1 < n := by exact_mod_cast key.2
    omega
  simpa [hn0] using hn

/-- A quotient of numbers in the right half plane. -/
theorem log_div_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    log (x / y) = log x - log y := by
  have hx0 : x ≠ 0 := fun h => hx.ne' (by simp [h])
  have hy0 : y ≠ 0 := fun h => hy.ne' (by simp [h])
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  rw [← log_exp (x := log x - log y), exp_sub, exp_log hx0, exp_log hy0] <;>
    simp only [sub_im, log_im] <;> linarith [Real.pi_pos]

/-- The change of the logarithm of `(z - a) / (z - b)` across the segment from `a` to `b`. -/
theorem log_crossing {a b z z' : ℂ} (hz : ‖a‖ < ‖z‖ ∧ ‖b‖ < ‖z‖) (hz' : ‖a‖ < ‖z'‖ ∧ ‖b‖ < ‖z'‖)
    (h1 : 0 < (conj z * a).im) (h2 : (conj z * b).im < 0) (h3 : (conj z' * a).im < 0)
    (h4 : 0 < (conj z' * b).im) :
    (log (1 - z / a) - log (1 - z / b) - log ((z - a) / (z - b))) -
      (log (1 - z' / a) - log (1 - z' / b) - log ((z' - a) / (z' - b))) = 2 * π * I := by
  have ha0 : a ≠ 0 := fun h => h1.ne' (by simp [h])
  have hb0 : b ≠ 0 := fun h => h2.ne (by simp [h])
  have him : ∀ {x y : ℂ}, y ≠ 0 → (-(x / y)).im = (conj x * y).im / normSq y := fun {x y} _ => by
    simp only [neg_im, div_im, mul_im, conj_re, conj_im]
    ring
  have hre : ∀ {x y : ℂ}, ‖y‖ < ‖x‖ → 0 < (1 - y / x).re := fun {x y} h => by
    have h0 : 0 < ‖x‖ := (norm_nonneg y).trans_lt h
    have h5 := (re_le_norm (y / x)).trans_lt (by rwa [norm_div, div_lt_one h0])
    rw [sub_re, one_re]
    linarith
  have key : ∀ {x : ℂ}, ‖a‖ < ‖x‖ → ‖b‖ < ‖x‖ → (x / a).im ≠ 0 → (x / b).im ≠ 0 →
      log (1 - x / a) - log (1 - x / b) - log ((x - a) / (x - b)) =
        log (-(x / a)) - log (-(x / b)) := fun {x} hxa hxb ha hb => by
    have hx0 : x ≠ 0 := norm_pos_iff.1 ((norm_nonneg a).trans_lt hxa)
    have e1 : (x - a) / (x - b) = (1 - a / x) / (1 - b / x) := by
      rw [one_sub_div hx0, one_sub_div hx0, div_div_div_cancel_right₀ hx0]
    rw [e1, log_div_of_re_pos (hre hxa) (hre hxb), ← log_one_sub_sub_log_one_sub_inv ha,
      ← log_one_sub_sub_log_one_sub_inv hb, inv_div, inv_div]
    ring
  have hna := normSq_pos.2 ha0
  have hnb := normSq_pos.2 hb0
  have p1 : 0 < (-(z / a)).im := by rw [him ha0]; exact div_pos h1 hna
  have p2 : (-(z / b)).im < 0 := by rw [him hb0]; exact div_neg_of_neg_of_pos h2 hnb
  have p3 : (-(z' / a)).im < 0 := by rw [him ha0]; exact div_neg_of_neg_of_pos h3 hna
  have p4 : 0 < (-(z' / b)).im := by rw [him hb0]; exact div_pos h4 hnb
  have hne : ∀ {x : ℂ}, (-x).im ≠ 0 → x.im ≠ 0 := fun {x} h h' => h (by simp [h'])
  rw [key hz.1 hz.2 (hne p1.ne') (hne p2.ne), key hz'.1 hz'.2 (hne p3.ne) (hne p4.ne')]
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((norm_nonneg a).trans_lt hz.1)
  have hz0' : z' ≠ 0 := norm_pos_iff.1 ((norm_nonneg a).trans_lt hz'.1)
  have hexp : exp (log (-(z / a)) - log (-(z / b)) - (log (-(z' / a)) - log (-(z' / b)))) = 1 := by
    rw [exp_sub, exp_sub, exp_sub, exp_log (neg_ne_zero.2 (div_ne_zero hz0 ha0)),
      exp_log (neg_ne_zero.2 (div_ne_zero hz0 hb0)), exp_log (neg_ne_zero.2 (div_ne_zero hz0' ha0)),
      exp_log (neg_ne_zero.2 (div_ne_zero hz0' hb0))]
    field_simp
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hexp
  have hi := congrArg im hn
  simp only [sub_im, log_im, mul_im, intCast_re, intCast_im, mul_re, ofReal_re, ofReal_im,
    I_re, I_im, re_ofNat, im_ofNat] at hi
  have e1 := arg_mem_Ioo_of_im_pos p1
  have e2 := arg_neg_iff.2 p2
  have e2' := neg_pi_lt_arg (-(z / b))
  have e3 := arg_neg_iff.2 p3
  have e3' := neg_pi_lt_arg (-(z' / a))
  have e4 := arg_mem_Ioo_of_im_pos p4
  have hpi := Real.pi_pos
  have k1 : (0 : ℝ) < n := by
    by_contra h
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hpi.le
    nlinarith
  have k2 : (n : ℝ) < 2 := by
    by_contra h
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hpi.le
    nlinarith
  have hn1 : n = 1 := by
    have h5 : 0 < n := by exact_mod_cast k1
    have h6 : n < 2 := by exact_mod_cast k2
    omega
  rw [hn, hn1, Int.cast_one, one_mul]

/-- A quotient off the real axis, or zero, keeps away from the branch cut. -/
theorem one_sub_div_mem_slitPlane {w a : ℂ} (h : w ≠ 0 → (conj w * a).im ≠ 0) :
    1 - w / a ∈ slitPlane := by
  by_cases hw : w = 0
  · simp [hw]
  · refine mem_slitPlane_iff.2 (Or.inr fun h' => h hw ?_)
    have ha : a ≠ 0 := fun ha => h hw (by simp [ha])
    have h1 : (1 - w / a).im = (conj w * a).im / normSq a := by
      simp only [sub_im, one_im, div_im, mul_im, conj_re, conj_im]
      ring
    rw [h1, div_eq_zero_iff] at h'
    exact h'.resolve_right (normSq_pos.2 ha).ne'

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A primitive along a loop changes by the same amount over every period. -/
theorem IsPrimitiveAlong.add_one_sub {θ : atlas ℂ X → ℂ → ℂ} {γ : ℝ → X} {Φ : ℝ → ℂ}
    (hΦ : IsPrimitiveAlong θ γ Φ) (hθ : θ ∈ holomorphicOneForms X) (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (t : ℝ) : Φ (t + 1) - Φ t = Φ 1 - Φ 0 := by
  have h : IsPrimitiveAlong θ γ fun x => Φ (x + 1) := by
    have h1 := hΦ.comp (continuous_add_const (1 : ℝ))
    rwa [show γ ∘ (fun x => x + 1) = γ from funext hp] at h1
  have h2 := h.sub_eq_sub hΦ hθ hγ 0 t
  simp only [zero_add] at h2
  linear_combination h2

/-- Next to a crossing point with independent tangents, the points of two curves lie on the same
side of each other as the tangents. -/
theorem eventually_im_pos {y z : ℝ → ℂ} {α β : ℂ} {s₀ t₀ : ℝ} (hz : HasDerivAt z α s₀)
    (hy : HasDerivAt y β t₀) (h : 0 < (conj α * β).im) :
    ∃ ε > 0, ∀ s t, |s| ≤ ε → |t| ≤ ε → s ≠ 0 → t ≠ 0 →
      0 < s * t * (conj (z (s₀ + s) - z s₀) * (y (t₀ + t) - y t₀)).im := by
  have hc : Continuous fun p : ℂ × ℂ => (conj p.1 * p.2).im :=
    continuous_im.comp ((continuous_conj.comp continuous_fst).mul continuous_snd)
  have hlim := (hc.tendsto (α, β)).comp
    (nhds_prod_eq (x := α) (y := β) ▸ hz.tendsto_slope_zero.prodMap hy.tendsto_slope_zero)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hlim.eventually_const_lt h)
  obtain ⟨ε, hε, hεP⟩ := nhds_basis_closedBall.eventually_iff.1
    ((eventually_nhdsWithin_iff.1 hP).and (eventually_nhdsWithin_iff.1 hQ))
  refine ⟨ε, hε, fun s t hs ht hs0 ht0 => ?_⟩
  have h1 := hPQ ((hεP (mem_closedBall_zero_iff.2 hs)).1 hs0)
    ((hεP (mem_closedBall_zero_iff.2 ht)).2 ht0)
  simp only [Function.comp_apply, Prod.map] at h1
  have h2 : (conj (z (s₀ + s) - z s₀) * (y (t₀ + t) - y t₀)).im =
      s * t * (conj (s⁻¹ • (z (s₀ + s) - z s₀)) * t⁻¹ • (y (t₀ + t) - y t₀)).im := by
    rw [real_smul, real_smul, map_mul, conj_ofReal, mul_mul_mul_comm, ← ofReal_mul, im_ofReal_mul]
    field_simp
  rw [h2, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 (mul_ne_zero hs0 ht0)) h1

/-- Next to a point with tangent `α` a curve stays between two multiples of the linear curve. -/
theorem eventually_norm_sub_mem {z : ℝ → ℂ} {α : ℂ} {s₀ : ℝ} (hz : HasDerivAt z α s₀)
    (hα : α ≠ 0) :
    ∃ ε > 0, ∀ s, |s| ≤ ε → 3 / 4 * ‖α‖ * |s| ≤ ‖z (s₀ + s) - z s₀‖ ∧
      ‖z (s₀ + s) - z s₀‖ ≤ 5 / 4 * ‖α‖ * |s| := by
  have h := (hasDerivAt_iff_isLittleO_nhds_zero.1 hz).def
    (show 0 < ‖α‖ / 4 by have := norm_pos_iff.2 hα; positivity)
  obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨ε, hε, fun s hs => ?_⟩
  have h1 := h (mem_closedBall_zero_iff.2 hs)
  rw [Real.norm_eq_abs] at h1
  have h2 : ‖s • α‖ = ‖α‖ * |s| := by rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have h3 := norm_sub_norm_le (s • α) (s • α - (z (s₀ + s) - z s₀))
  have h4 := norm_sub_norm_le (z (s₀ + s) - z s₀) (z (s₀ + s) - z s₀ - s • α)
  rw [sub_sub_cancel] at h3 h4
  rw [norm_sub_rev] at h3
  constructor <;> linarith

variable [CompactSpace X] [ConnectedSpace X]

/-- **Loops which cross once.** Let `γ` and `δ` meet in one point, where the tangent of `δ` points
to the left of that of `γ`.  Then the integral along `γ` of the dual form of `δ` has imaginary part
`-π`. -/
theorem IsDualForm.im_eq_neg_pi_of_crossing {η : atlas ℂ X → ℂ → ℂ} {γ δ : ℝ → X}
    (hη : IsDualForm η δ) (hδ : Continuous δ) (hδ1 : Function.Periodic δ 1)
    (hδp : ∀ θ ∈ holomorphicOneForms X, ∃ Φ, IsPrimitiveAlong θ δ Φ)
    (hγ : Continuous γ) (hγ1 : Function.Periodic γ 1) {s₀ t₀ : ℝ} (h0 : γ s₀ = δ t₀)
    (hst : ∀ s t, γ s = δ t → (∃ m : ℤ, s = s₀ + m) ∧ ∃ n : ℤ, t = t₀ + n)
    {e : atlas ℂ X} (he : γ s₀ ∈ e.1.source) {α β : ℂ}
    (hα : HasDerivAt (fun s => e.1 (γ s)) α s₀) (hβ : HasDerivAt (fun t => e.1 (δ t)) β t₀)
    (hαβ : 0 < (conj α * β).im) {Ψ : ℝ → ℂ} (hΨ : IsPrimitiveAlong η γ Ψ) :
    (Ψ 1 - Ψ 0).im = -π := by
  classical
  set c := e.1 (γ s₀) with hc
  set z : ℝ → ℂ := fun s => e.1 (γ s)
  set y : ℝ → ℂ := fun t => e.1 (δ t)
  have hyc : y t₀ = c := by simp only [y, ← h0, hc]
  have hα0 : α ≠ 0 := fun h => hαβ.ne' (by simp [h])
  have hαp := norm_pos_iff.2 hα0
  obtain ⟨ε₁, hε₁, hpos⟩ := eventually_im_pos hα hβ hαβ
  obtain ⟨ε₂, hε₂, hnorm⟩ := eventually_norm_sub_mem hα hα0
  obtain ⟨ε₃, hε₃, hsrc⟩ := nhds_basis_closedBall.eventually_iff.1
    (hγ.continuousAt.eventually (e.1.open_source.mem_nhds he))
  set s₁ := min (min ε₁ ε₂) (min ε₃ (1 / 4)) with hs₁
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁1 : s₁ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hs₁2 : s₁ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hs₁3 : s₁ ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hs₁4 : s₁ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hzs : ∀ s, |s| ≤ s₁ → γ (s₀ + s) ∈ e.1.source := fun s hs => hsrc (by
    rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left]
    exact hs.trans hs₁3)
  -- the part of `γ` away from the crossing point
  set K := γ '' Icc (s₀ + s₁) (s₀ + (1 - s₁)) with hK
  have hKc : IsClosed K := (isCompact_Icc.image hγ).isClosed
  have hqK : γ s₀ ∉ K := by
    rintro ⟨s, hs, hsq⟩
    obtain ⟨⟨m, hm⟩, -⟩ := hst s t₀ (hsq.trans h0)
    have h1 : (0 : ℝ) < m := by linarith [hs.1]
    have h2 : (m : ℝ) < 1 := by linarith [hs.2]
    have h3 : 0 < m := by exact_mod_cast h1
    have h4 : m < 1 := by exact_mod_cast h2
    omega
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := nhds_basis_closedBall.mem_iff.1
    ((e.1.isOpen_inter_preimage_symm hKc.isOpen_compl).mem_nhds
      (show c ∈ e.1.target ∩ e.1.symm ⁻¹' Kᶜ from
        ⟨e.1.map_source he, by rw [mem_preimage, hc, e.1.left_inv he]; exact hqK⟩))
  set r := min (ρ₀ / 12) (s₁ * ‖α‖ / 2) with hr
  have hr0 : 0 < r := by positivity
  have h12 : closedBall c (12 * r) ⊆ e.1.target ∩ e.1.symm ⁻¹' Kᶜ :=
    (closedBall_subset_closedBall (by linarith [min_le_left (ρ₀ / 12) (s₁ * ‖α‖ / 2)])).trans hball₀
  set ρ := 2 * r / ‖α‖ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ‖α‖ * ρ = 2 * r := by rw [hρ]; field_simp
  have hρs : ρ ≤ s₁ := by
    rw [hρ, div_le_iff₀ hαp]
    linarith [min_le_right (ρ₀ / 12) (s₁ * ‖α‖ / 2)]
  -- the end points of the dipole
  have hδe : δ t₀ ∈ e.1.source := h0 ▸ he
  have hyr : ∀ᶠ t in 𝓝 (0 : ℝ), δ (t₀ + t) ∈ e.1.source ∧ y (t₀ + t) ∈ ball c r := by
    have h1 : Tendsto (fun t => δ (t₀ + t)) (𝓝 0) (𝓝 (δ t₀)) := by
      simpa [Function.comp_def] using (hδ.comp (continuous_const_add t₀)).tendsto 0
    exact (h1.eventually (e.1.open_source.mem_nhds hδe)).and
      (((e.1.continuousAt hδe).tendsto.comp h1).eventually
        (show ball c r ∈ 𝓝 (y t₀) from hyc ▸ ball_mem_nhds c hr0))
  obtain ⟨ε₄, hε₄, hδs⟩ := nhds_basis_closedBall.eventually_iff.1 hyr
  set ε := min (min ε₁ ε₄) (1 / 4) with hε
  have hε0 : 0 < ε := by positivity
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεε₄ : ε ≤ ε₄ := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 / 4 := min_le_right _ _
  have hyb : ∀ t, |t| ≤ ε → δ (t₀ + t) ∈ e.1.source ∧ y (t₀ + t) ∈ ball c r := fun t ht =>
    hδs (mem_closedBall_zero_iff.2 (ht.trans hεε₄))
  obtain ⟨has, ha⟩ := hyb ε (abs_of_pos hε0).le
  obtain ⟨hbs, hb⟩ := hyb (-ε) (by rw [abs_neg, abs_of_pos hε0])
  set a := y (t₀ + ε)
  set b := y (t₀ + -ε)
  obtain ⟨f₀, σ₀, hf₀, hσ₀, hfd, A, hAc, hfA, hA0, hAl⟩ :=
    exists_dipole_exp e hr0 (h12.trans inter_subset_left) ha hb
  -- the rest of `δ`
  set p : ℝ → ℝ := fun x => max (t₀ + ε) (min (t₀ + -ε + 1) x)
  have hpc : Continuous p := continuous_const.max (continuous_const.min continuous_id)
  have hC : IsClosed (range γ) := by
    rw [← hγ1.image_Icc zero_lt_one 0]
    exact (isCompact_Icc.image hγ).isClosed
  have hp1 : p (t₀ + ε) = t₀ + ε := max_eq_left (min_le_right _ _)
  have hp2 : p (t₀ + -ε + 1) = t₀ + -ε + 1 := by
    simp only [p, min_self]
    exact max_eq_right (by linarith)
  have hd : ∀ x, (δ ∘ p) x ∉ range γ := by
    rintro x ⟨s, hs⟩
    obtain ⟨-, n, hn⟩ := hst s _ hs
    have h1 : t₀ + ε ≤ p x := le_max_left _ _
    have h2 : p x ≤ t₀ + -ε + 1 := max_le (by linarith) (min_le_left _ _)
    have h3 : (0 : ℝ) < n := by linarith
    have h4 : (n : ℝ) < 1 := by linarith
    have h5 : 0 < n := by exact_mod_cast h3
    have h6 : n < 1 := by exact_mod_cast h4
    omega
  obtain ⟨f₁, σ₁, hf₁, hσ₁, hf₁1⟩ :=
    exists_isWeakSolution_of_curve (hδ.comp hpc) hC hd (t₀ + ε) (t₀ + -ε + 1)
  have hf : IsWeakSolution (0 : X →₀ ℤ) (f₀ * f₁) (σ₀ + σ₁) := by
    have h1 := hf₀.mul hf₁
    rwa [show e.1.symm a = δ (t₀ + ε) from e.1.left_inv has,
      show e.1.symm b = δ (t₀ + -ε) from e.1.left_inv hbs, Function.comp_apply, Function.comp_apply,
      hp1, hp2, hδ1, sub_add_sub_cancel, sub_self] at h1
  have hσ : ∀ θ ∈ holomorphicOneForms X, ∀ Φ, IsPrimitiveAlong θ δ Φ →
      formPairing (σ₀ + σ₁) θ = π * (Φ 1 - Φ 0) := fun θ hθ Φ hΦ => by
    obtain ⟨G, hG⟩ := ((hθ e e).1.mono (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by linarith : 5 * r ≤ 12 * r)).trans
        (h12.trans inter_subset_left)))).isExactOn_ball
    have hI : ∀ t ∈ Icc (t₀ + -ε) (t₀ + ε), δ t ∈ e.1.source ∧ e.1 (δ t) ∈ ball c (5 * r) :=
      fun t ht => by
        have h1 := hyb (t - t₀) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rw [add_sub_cancel] at h1
        exact ⟨h1.1, ball_subset_ball (by linarith) h1.2⟩
    have h1 := hΦ.sub_eq_of_mem_ball hθ hδ e hG isPreconnected_Icc hI
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith : t₀ + -ε ≤ t₀ + ε))
    have h2 := hΦ.add_one_sub hθ hδ hδ1 (t₀ + -ε)
    have h3 := hσ₁ θ hθ _ (hΦ.comp hpc)
    rw [Function.comp_apply, Function.comp_apply, hp1, hp2] at h3
    rw [formPairing_add_left hf₀.mem hf₁.mem hθ, hσ₀ θ hθ G hG, h3, ← h2, ← h1]
    ring
  obtain ⟨u, hu, hu'⟩ := hη.exists_eq_add_dbar hδp hf.mem hσ
  have hf₁γ : ∀ s, f₁ =ᶠ[𝓝 (γ s)] 1 := fun s => hf₁1 _ (mem_range_self s)
  -- where the dipole is a quotient
  have hzc : ∀ s, |s| ≤ ρ → z (s₀ + s) ∈ ball c (3 * r) := fun s hs => by
    rw [mem_ball, dist_eq_norm]
    have h1 := (hnorm s (hs.trans (hρs.trans hs₁2))).2
    have h2 : 5 / 4 * ‖α‖ * |s| ≤ 5 / 4 * (‖α‖ * ρ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hαp.le) (by norm_num)
    linarith
  have hside : ∀ s, |s| ≤ s₁ → s ≠ 0 →
      0 < s * (conj (z (s₀ + s) - c) * (a - c)).im ∧
        s * (conj (z (s₀ + s) - c) * (b - c)).im < 0 := fun s hs hs0 => by
    have h1 := hpos s ε (hs.trans hs₁1) ((abs_of_pos hε0).le.trans hεε₁) hs0 hε0.ne'
    have h2 := hpos s (-ε) (hs.trans hs₁1) (by rwa [abs_neg, abs_of_pos hε0]) hs0
      (neg_ne_zero.2 hε0.ne')
    change 0 < s * ε * (conj (z (s₀ + s) - c) * (a - y t₀)).im at h1
    change 0 < s * -ε * (conj (z (s₀ + s) - c) * (b - y t₀)).im at h2
    rw [hyc] at h1 h2
    constructor
    · rw [mul_right_comm] at h1
      exact pos_of_mul_pos_left h1 hε0.le
    · rw [mul_neg, neg_mul, mul_right_comm, neg_pos] at h2
      exact neg_of_mul_neg_left h2 hε0.le
  have hac : a - c ≠ 0 := fun h => by simpa [h] using (hside s₁ (abs_of_pos hs₁0).le hs₁0.ne').1
  have hbc : b - c ≠ 0 := fun h => by simpa [h] using (hside s₁ (abs_of_pos hs₁0).le hs₁0.ne').2
  have hslit : ∀ s, |s| ≤ s₁ → 1 - (z (s₀ + s) - c) / (a - c) ∈ slitPlane ∧
      1 - (z (s₀ + s) - c) / (b - c) ∈ slitPlane := fun s hs => by
    have h1 : z (s₀ + s) - c ≠ 0 → s ≠ 0 := fun h h' => h (by simp [h', z, hc])
    refine ⟨one_sub_div_mem_slitPlane fun h h' => ?_, one_sub_div_mem_slitPlane fun h h' => ?_⟩
    · exact (hside s hs (h1 h)).1.ne' (by rw [h', mul_zero])
    · exact (hside s hs (h1 h)).2.ne (by rw [h', mul_zero])
  have hzb : ∀ s, |s| ≤ s₁ → z (s₀ + s) - b ≠ 0 := fun s hs h => by
    refine slitPlane_ne_zero (hslit s hs).2 ?_
    rw [one_sub_div hbc, sub_sub_sub_cancel_right, ← neg_sub, h, neg_zero, zero_div]
  have hfa : ∀ s, |s| ≤ ρ → f₀ (γ (s₀ + s)) = (z (s₀ + s) - a) / (z (s₀ + s) - b) := fun s hs => by
    rw [← hfd _ (ball_subset_closedBall (hzc s hs))]
    exact congrArg f₀ (e.1.left_inv (hzs s (hs.trans hρs))).symm
  set J₁ : ℝ → ℂ := fun s => log (1 - (z s - c) / (a - c)) - log (1 - (z s - c) / (b - c)) +
    log ((a - c) / (b - c))
  have hI₁ : ∀ s ∈ Icc (s₀ - ρ) (s₀ + ρ), ∃ x, |x| ≤ ρ ∧ s = s₀ + x := fun s hs =>
    ⟨s - s₀, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring⟩
  have h₁ := log_sub_log_eq hf hη.1 hu hu' hγ hΨ (J := J₁) (s := s₀ - ρ) (t := s₀ + ρ) (by linarith)
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  rotate_left
  · obtain ⟨x, hx, rfl⟩ := hI₁ s hs
    have hzx : ContinuousAt z (s₀ + x) :=
      (e.1.continuousAt (hzs x (hx.trans hρs))).comp hγ.continuousAt
    exact (((continuousAt_const.sub ((hzx.sub continuousAt_const).div_const _)).clog
      (hslit x (hx.trans hρs)).1).sub ((continuousAt_const.sub
        ((hzx.sub continuousAt_const).div_const _)).clog (hslit x (hx.trans hρs)).2)
          |>.add continuousAt_const).continuousWithinAt
  · obtain ⟨x, hx, rfl⟩ := hI₁ s hs
    have hex := e.1.continuousAt (hzs x (hx.trans hρs))
    refine ContinuousAt.mul ?_ (continuousAt_const.congr (hf₁γ _).symm)
    refine ContinuousAt.congr (f := fun w => (e.1 w - a) / (e.1 w - b))
      ((hex.sub continuousAt_const).div (hex.sub continuousAt_const) (hzb x (hx.trans hρs))) ?_
    filter_upwards [e.1.open_source.mem_nhds (hzs x (hx.trans hρs)),
      hex.eventually (isOpen_ball.mem_nhds (hzc x hx))] with w hw hw'
    rw [← hfd _ (ball_subset_closedBall hw'), e.1.left_inv hw]
  · obtain ⟨x, hx, rfl⟩ := hI₁ s hs
    obtain ⟨h1, h2⟩ := hslit x (hx.trans hρs)
    rw [Pi.mul_apply, (hf₁γ _).self_of_nhds, Pi.one_apply, mul_one, hfa x hx]
    simp only [J₁]
    rw [exp_add, exp_sub, exp_log (slitPlane_ne_zero h1), exp_log (slitPlane_ne_zero h2),
      exp_log (div_ne_zero hac hbc), one_sub_div hac, one_sub_div hbc, div_div_div_eq,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    have h3 := hzb x (hx.trans hρs)
    have h4 : b - z (s₀ + x) ≠ 0 := fun h => h3 (by rw [← neg_sub, h, neg_zero])
    field_simp
    ring
  -- where the dipole has the logarithm `A`
  have hfar : ∀ s, |s| ≤ s₁ → ρ ≤ |s| → z (s₀ + s) ∉ closedBall c r := fun s hs hs' h => by
    rw [mem_closedBall, dist_eq_norm] at h
    have h1 := (hnorm s (hs.trans hs₁2)).1
    have h2 : 3 / 4 * (‖α‖ * ρ) ≤ 3 / 4 * ‖α‖ * |s| := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' hαp.le) (by norm_num)
    change 3 / 4 * ‖α‖ * |s| ≤ ‖z (s₀ + s) - c‖ at h1
    linarith
  have hD : IsClosed (e.1.symm '' closedBall c r) :=
    ((isCompact_closedBall c r).image_of_continuousOn (e.1.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by linarith)).trans (h12.trans inter_subset_left)))).isClosed
  have hout : ∀ s ∈ Icc (s₀ + ρ) (s₀ + (1 - ρ)), γ s ∉ e.1.symm '' closedBall c r := by
    rintro s hs ⟨w, hw, hws⟩
    have hw12 := h12 (closedBall_subset_closedBall (by linarith) hw)
    have hew : e.1 (γ s) = w := by rw [← hws, e.1.right_inv hw12.1]
    by_cases h1 : s ≤ s₀ + s₁
    · refine hfar (s - s₀) (abs_le.2 ⟨by linarith [hs.1], by linarith⟩)
        ((by linarith [hs.1] : ρ ≤ s - s₀).trans (le_abs_self _)) ?_
      rw [add_sub_cancel]
      exact (congrArg (· ∈ closedBall c r) hew).mpr hw
    by_cases h2 : s₀ + (1 - s₁) ≤ s
    · refine hfar (s - 1 - s₀) (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩)
        ((by linarith [hs.2] : ρ ≤ -(s - 1 - s₀)).trans (neg_le_abs _)) ?_
      rw [add_sub_cancel]
      exact (congrArg (· ∈ closedBall c r) ((congrArg e.1 (hγ1.sub_eq s)).trans hew)).mpr hw
    · exact hw12.2 (hws ▸ mem_image_of_mem γ ⟨by linarith, by linarith⟩)
  have hAγ : ∀ s ∈ Icc (s₀ + ρ) (s₀ + (1 - ρ)), ContinuousAt A (γ s) ∧
      f₀ =ᶠ[𝓝 (γ s)] fun w => exp (A w) := fun s hs => by
    have h1 : (e.1.symm '' ball c r)ᶜ ∈ 𝓝 (γ s) :=
      mem_of_superset (hD.isOpen_compl.mem_nhds (hout s hs))
        (compl_subset_compl.2 (image_mono ball_subset_closedBall))
    exact ⟨hAc.continuousAt h1, by filter_upwards [h1] with w hw using hfA w hw⟩
  have h₂ := log_sub_log_eq hf hη.1 hu hu' hγ hΨ (J := fun s => A (γ s)) (s := s₀ + ρ)
    (t := s₀ + (1 - ρ)) (by linarith)
    (fun s hs => ((hAγ s hs).1.comp hγ.continuousAt).continuousWithinAt)
    (fun s hs => ((hAγ s hs).1.cexp.congr (hAγ s hs).2.symm).mul
      (continuousAt_const.congr (hf₁γ _).symm))
    fun s hs => by
      rw [Pi.mul_apply, (hf₁γ _).self_of_nhds, Pi.one_apply, mul_one, (hAγ s hs).2.self_of_nhds]
  -- the total change
  have hend : ∀ s, |s| = ρ → A (γ (s₀ + s)) = log ((z (s₀ + s) - a) / (z (s₀ + s) - b)) ∧
      ‖a - c‖ < ‖z (s₀ + s) - c‖ ∧ ‖b - c‖ < ‖z (s₀ + s) - c‖ := fun s hs => by
    have h1 := hfar s (hs.le.trans hρs) hs.ge
    have h2 : r < ‖z (s₀ + s) - c‖ := by
      rw [← dist_eq_norm]
      exact not_le.1 h1
    have h3 := hAl (z (s₀ + s))
      ⟨ball_subset_closedBall (hzc s hs.le), fun h => h1 (ball_subset_closedBall h)⟩
    rw [show e.1.symm (z (s₀ + s)) = γ (s₀ + s) from e.1.left_inv (hzs s (hs.le.trans hρs))] at h3
    refine ⟨h3, ?_, ?_⟩
    · rw [← dist_eq_norm a c]
      exact (mem_ball.1 ha).trans h2
    · rw [← dist_eq_norm b c]
      exact (mem_ball.1 hb).trans h2
  have hρa : |ρ| = ρ := abs_of_pos hρ0
  have hρb : |-ρ| = ρ := by rw [abs_neg, hρa]
  obtain ⟨e1, n1⟩ := hend ρ hρa
  obtain ⟨e2, n2⟩ := hend (-ρ) hρb
  have g1 := hside ρ (hρa.le.trans hρs) hρ0.ne'
  have g2 := hside (-ρ) (hρb.le.trans hρs) (neg_ne_zero.2 hρ0.ne')
  have hcross := log_crossing n1 n2 (pos_of_mul_pos_right g1.1 hρ0.le)
    (neg_of_mul_neg_right g1.2 hρ0.le) (by nlinarith [g2.1]) (by nlinarith [g2.2])
  simp only [sub_sub_sub_cancel_right] at hcross
  have hγρ : γ (s₀ + (1 - ρ)) = γ (s₀ + -ρ) := by
    rw [show s₀ + (1 - ρ) = s₀ + -ρ + 1 by ring, hγ1]
  have hΨρ := hΨ.add_one_sub hη.1 hγ hγ1 (s₀ + -ρ)
  rw [show s₀ + -ρ + 1 = s₀ + (1 - ρ) by ring] at hΨρ
  simp only [hγρ, e1, e2] at h₂
  simp only [J₁, sub_eq_add_neg s₀ ρ] at h₁
  have hsum : (2 * π * I : ℂ) = -(2 * I * ((Ψ 1 - Ψ 0).im : ℂ)) := by
    rw [← hcross, ← hΨρ]
    simp only [sub_im, ofReal_sub] at h₁ h₂ ⊢
    linear_combination h₁ + h₂
  have h3 : ((Ψ 1 - Ψ 0).im : ℂ) = ((-π : ℝ) : ℂ) := by
    have h4 : (2 * I : ℂ) ≠ 0 := by simp
    refine mul_left_cancel₀ h4 ?_
    push_cast
    linear_combination hsum
  exact_mod_cast h3
end FurtherTheory.RiemannRelations
