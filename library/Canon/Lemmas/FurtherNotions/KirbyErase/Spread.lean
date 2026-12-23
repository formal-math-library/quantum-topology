/-
Diffeomorphisms of the plane that spread a thin ring, and map vertical lines to vertical lines.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Spreading a thin ring

A disc of the plane is scaled, and a thin ring round it becomes wide, by a smooth embedding of the
plane that maps vertical lines to vertical lines.

## Main definitions

* `FurtherNotions.KirbyErase.spread`: the embedding.

## Main results

* `FurtherNotions.KirbyErase.exists_isSpread`
-/

open Set Function Metric Complex RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

/-- The first coordinate is multiplied by a function of its square, the second one by a function of
the square distance from the origin. -/
def spread (k₁ k : ℝ → ℝ) (z : ℂ) : ℂ :=
  ⟨z.re * k₁ (z.re ^ 2), z.im * k (normSq z)⟩

/-- A scale factor: a smooth increasing positive function. -/
structure IsFactor (m : ℝ) (k : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ k
  monotone : Monotone k
  pos : 0 < m
  le : ∀ t, m ≤ k t

variable {m n a b c t : ℝ} {k₁ k : ℝ → ℝ} {z v : ℂ}

/-- A positive constant plus a non-negative multiple of a smooth step is a scale factor. -/
theorem isFactor (hm : 0 < m) (hn : 0 ≤ n) (hab : a < b) :
    IsFactor m fun t => m + n * smoothStep a b t :=
  ⟨contDiff_const.add (contDiff_const.mul (contDiff_smoothStep a b)),
    fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left (monotone_smoothStep hab h) hn), hm,
    fun t => le_add_of_nonneg_right (mul_nonneg hn (smoothStep_nonneg a b t))⟩

/-- Scaling a coordinate by a factor that grows with its square is strictly increasing. -/
theorem IsFactor.strictMono (h : IsFactor m k) (c : ℝ) : StrictMono fun t => t * k (t ^ 2 + c) := by
  intro s t hst
  have hp : ∀ u, 0 < k u := fun u => h.pos.trans_le (h.le u)
  show s * k (s ^ 2 + c) < t * k (t ^ 2 + c)
  rcases le_or_gt 0 s with hs | hs
  · have h1 := h.monotone (show s ^ 2 + c ≤ t ^ 2 + c by nlinarith)
    nlinarith [hp (t ^ 2 + c)]
  · rcases le_or_gt 0 t with ht | ht
    · nlinarith [mul_neg_of_neg_of_pos hs (hp (s ^ 2 + c)), mul_nonneg ht (hp (t ^ 2 + c)).le]
    · have h1 := h.monotone (show t ^ 2 + c ≤ s ^ 2 + c by nlinarith)
      nlinarith [hp (t ^ 2 + c)]

/-- Scaling a coordinate by a factor that grows with its square reaches all real numbers. -/
theorem IsFactor.surjective (h : IsFactor m k) (c : ℝ) :
    Surjective fun t => t * k (t ^ 2 + c) := by
  have hc : Continuous fun t => t * k (t ^ 2 + c) :=
    continuous_id.mul (h.contDiff.continuous.comp ((continuous_pow 2).add continuous_const))
  refine hc.surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono' _ ((Filter.eventually_ge_atTop 0).mono fun t ht => ?_)
      (Filter.tendsto_id.const_mul_atTop h.pos)
    show m * t ≤ t * k (t ^ 2 + c)
    nlinarith [h.le (t ^ 2 + c)]
  · refine Filter.tendsto_atBot_mono' _ ((Filter.eventually_le_atBot 0).mono fun t ht => ?_)
      (Filter.tendsto_id.const_mul_atBot h.pos)
    show t * k (t ^ 2 + c) ≤ m * t
    nlinarith [h.le (t ^ 2 + c)]

/-- The plane is mapped bijectively to itself. -/
theorem bijective_spread (h₁ : IsFactor m k₁) (h : IsFactor m k) : Bijective (spread k₁ k) := by
  constructor
  · intro z w hzw
    have h1 : z.re * k₁ (z.re ^ 2) = w.re * k₁ (w.re ^ 2) := congrArg Complex.re hzw
    have h2 : z.im * k (normSq z) = w.im * k (normSq w) := congrArg Complex.im hzw
    have h3 : z.re = w.re := (h₁.strictMono 0).injective (by simpa using h1)
    refine Complex.ext h3 ((h.strictMono (z.re ^ 2)).injective ?_)
    show z.im * k (z.im ^ 2 + z.re ^ 2) = w.im * k (w.im ^ 2 + z.re ^ 2)
    rw [normSq_apply, normSq_apply, ← h3] at h2
    convert h2 using 3 <;> ring
  · intro w
    obtain ⟨x, hx⟩ := h₁.surjective 0 w.re
    obtain ⟨y, hy⟩ := h.surjective (x ^ 2) w.im
    refine ⟨⟨x, y⟩, Complex.ext (by simpa [spread] using hx) ?_⟩
    show y * k (normSq ⟨x, y⟩) = w.im
    rw [← hy, normSq_apply]
    ring_nf

/-- The map of the plane is smooth. -/
theorem contDiff_spread (h₁ : IsFactor m k₁) (h : IsFactor m k) : ContDiff ℝ ∞ (spread k₁ k) := by
  have h2 : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
    simp only [normSq_eq_norm_sq]
    exact contDiff_id.norm_sq ℝ
  exact equivRealProdCLM.symm.contDiff.comp
    ((reCLM.contDiff.mul (h₁.contDiff.comp (reCLM.contDiff.pow 2))).prodMk
      (imCLM.contDiff.mul (h.contDiff.comp h2)))

/-- The derivative maps vertical vectors to vertical vectors, and is injective. -/
theorem fderiv_spread (h₁ : IsFactor m k₁) (h : IsFactor m k) (z : ℂ) :
    ∃ a > 0, ∃ b > 0, ∃ c, ∀ v, fderiv ℝ (spread k₁ k) z v = ⟨a * v.re, b * v.im + c * v.re⟩ := by
  have hd₁ := (h₁.contDiff.differentiable (by simp) (z.re ^ 2)).hasDerivAt
  have hd := (h.contDiff.differentiable (by simp) (normSq z)).hasDerivAt
  have hn₁ := h₁.monotone.deriv_nonneg (x := z.re ^ 2)
  have hn := h.monotone.deriv_nonneg (x := normSq z)
  have hre : HasFDerivAt (fun w : ℂ => w.re) reCLM z := reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) imCLM z := imCLM.hasFDerivAt
  have hN : HasFDerivAt (fun w : ℂ => normSq w) _ z := (hre.mul hre).add (him.mul him)
  have hA := hre.mul (hd₁.comp_hasFDerivAt z (hre.pow 2))
  have hB := him.mul (hd.comp_hasFDerivAt z hN)
  have hC : HasFDerivAt (spread k₁ k) _ z :=
    equivRealProdCLM.symm.hasFDerivAt.comp z (hA.prodMk hB)
  refine ⟨k₁ (z.re ^ 2) + 2 * z.re ^ 2 * deriv k₁ (z.re ^ 2), ?_,
    k (normSq z) + 2 * z.im ^ 2 * deriv k (normSq z), ?_,
    2 * z.re * z.im * deriv k (normSq z), fun v => ?_⟩
  · have := h₁.pos.trans_le (h₁.le (z.re ^ 2))
    positivity
  · have := h.pos.trans_le (h.le (normSq z))
    positivity
  · rw [hC.fderiv]
    refine Complex.ext ?_ ?_
    · simp
      ring
    · simp
      ring

/-- The norm is multiplied at least by the lower bound `m` of the scale factors. -/
theorem mul_norm_le_norm_spread (h₁ : IsFactor m k₁) (h : IsFactor m k) (z : ℂ) :
    m * ‖z‖ ≤ ‖spread k₁ k z‖ := by
  have hm := h.pos
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  show m ^ 2 * (z.re * z.re + z.im * z.im) ≤ z.re * k₁ (z.re ^ 2) * (z.re * k₁ (z.re ^ 2)) +
    z.im * k (normSq z) * (z.im * k (normSq z))
  have h2 : m ^ 2 ≤ k₁ (z.re ^ 2) ^ 2 := pow_le_pow_left₀ hm.le (h₁.le _) 2
  have h3 : m ^ 2 ≤ k (normSq z) ^ 2 := pow_le_pow_left₀ hm.le (h.le _) 2
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg z.re),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg z.im)]

/-- The map `Ξ` is an embedding of the plane that maps vertical lines to vertical lines, and the
disc of radius `ρ` to the disc of radius `3 / 2`, such that the disc of radius `10` is covered by
the disc of radius `b`, and the points above the graph of `g` or below the graph of `f`, with an
abscissa at most `c`, go above the height `4` or below the height `-4`. -/
structure IsSpread (f g : ℝ → ℝ) (ρ b c : ℝ) (Ξ : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ Ξ
  injective : Injective Ξ
  injective_fderiv : ∀ z, Injective (fderiv ℝ Ξ z)
  fderiv_I : ∀ z, (fderiv ℝ Ξ z I).re = 0 ∧ 0 < (fderiv ℝ Ξ z I).im
  norm_le_iff : ∀ z, ‖Ξ z‖ ≤ 3 / 2 ↔ ‖z‖ ≤ ρ
  norm_lt_iff : ∀ z, ‖Ξ z‖ < 3 / 2 ↔ ‖z‖ < ρ
  exists_eq : ∀ w, ‖w‖ ≤ 10 → ∃ z, ‖z‖ < b ∧ Ξ z = w
  lt_abs_re : ∀ z, b ≤ |z.re| → 10 < |(Ξ z).re|
  im_neg : ∀ z, (Ξ z).im < 0 → z.im < 0
  im_lt : ∀ z, |z.re| ≤ c → z.im < f z.re → (Ξ z).im < -4
  lt_im : ∀ z, |z.re| ≤ c → g z.re < z.im → 4 < (Ξ z).im

/-- **The embedding exists** for two graphs that pass below and above a disc. -/
theorem exists_isSpread {f g : ℝ → ℝ} {ρ b c d : ℝ} (hρ : 0 < ρ) (hb : ρ < b) (hc : b < c)
    (hd : c < d) (hf : ∀ x, |x| ≤ c → f x < 0) (hg : ∀ x, |x| ≤ c → 0 < g x)
    (hfd : ∀ x, d ≤ ‖(x + f x * I : ℂ)‖) (hgd : ∀ x, d ≤ ‖(x + g x * I : ℂ)‖) :
    ∃ Ξ, IsSpread f g ρ b c Ξ := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  set m := 3 / 2 / ρ
  set n := 10 / a + 10 / (b - a) + 4 / (d - c) with hn
  have hm0 : 0 < m := by positivity
  have h1 : 0 < 10 / a := div_pos (by norm_num) (by linarith)
  have h2 : 0 < 10 / (b - a) := div_pos (by norm_num) (by linarith)
  have h3 : 0 < 4 / (d - c) := div_pos (by norm_num) (by linarith)
  have ha2 : ρ ^ 2 < a ^ 2 := by nlinarith
  have hb2 : ρ ^ 2 < b ^ 2 := by nlinarith
  have hk₁ := isFactor hm0 (n := n) (by linarith) ha2
  have hk := isFactor hm0 (n := n) (by linarith) hb2
  set k₁ : ℝ → ℝ := fun t => m + n * smoothStep (ρ ^ 2) (a ^ 2) t
  set k : ℝ → ℝ := fun t => m + n * smoothStep (ρ ^ 2) (b ^ 2) t
  have hmρ : m * ρ = 3 / 2 := div_mul_cancel₀ _ hρ.ne'
  have hnorm := mul_norm_le_norm_spread hk₁ hk
  have heq : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖spread k₁ k z‖ = m * ‖z‖ := fun z hz => by
    have h4 : normSq z ≤ ρ ^ 2 := by
      rw [normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h5 : z.re ^ 2 ≤ ρ ^ 2 := by
      rw [normSq_apply] at h4
      nlinarith [mul_self_nonneg z.im]
    have h6 : spread k₁ k z = m • z := by
      refine Complex.ext ?_ ?_
      · simp [spread, k₁, smoothStep_of_le ha2 h5, mul_comm]
      · simp [spread, k, smoothStep_of_le hb2 h4, mul_comm]
    rw [h6, norm_smul, Real.norm_of_nonneg hm0.le]
  -- outside the disc of radius `b` the second factor is large
  have hfar : ∀ z : ℂ, b ^ 2 ≤ normSq z → (spread k₁ k z).im = z.im * (m + n) := fun z hz => by
    simp [spread, k, smoothStep_of_ge hb2 hz]
  have hwide : ∀ z : ℂ, a ≤ |z.re| → 10 < |(spread k₁ k z).re| := fun z hz => by
    have h4 : a ^ 2 ≤ z.re ^ 2 := by
      rw [← sq_abs z.re]
      exact pow_le_pow_left₀ (by linarith) hz 2
    have h5 : (spread k₁ k z).re = z.re * (m + n) := by simp [spread, k₁, smoothStep_of_ge ha2 h4]
    have h6 : a * (10 / a) = 10 := mul_div_cancel₀ _ (by linarith)
    rw [h5, abs_mul, abs_of_pos (show 0 < m + n by linarith)]
    nlinarith
  have hout : ∀ u : ℝ → ℝ, (∀ x, d ≤ ‖(x + u x * I : ℂ)‖) → ∀ z : ℂ, |z.re| ≤ c →
      |u z.re| ≤ |z.im| → b ^ 2 ≤ normSq z ∧ 4 < |u z.re| * (m + n) := fun u hu z hz huz => by
    have h4 : d ^ 2 ≤ z.re ^ 2 + u z.re ^ 2 := by
      have h5 := pow_le_pow_left₀ (by linarith) (hu z.re) 2
      rwa [Complex.sq_norm, normSq_add_mul_I] at h5
    have h5 := sq_le_sq.2 huz
    have h6 : z.re ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have h7 : d - c ≤ |u z.re| := by
      refine le_of_sq_le_sq ?_ (abs_nonneg _)
      rw [sq_abs]
      nlinarith
    refine ⟨by rw [normSq_apply]; nlinarith, ?_⟩
    have h8 : (d - c) * (4 / (d - c)) = 4 := mul_div_cancel₀ _ (by linarith)
    have h9 : 4 / (d - c) < m + n := by linarith
    calc 4 = (d - c) * (4 / (d - c)) := h8.symm
      _ < (d - c) * (m + n) := mul_lt_mul_of_pos_left h9 (by linarith)
      _ ≤ |u z.re| * (m + n) := mul_le_mul_of_nonneg_right h7 (by linarith)
  refine ⟨spread k₁ k, contDiff_spread hk₁ hk, (bijective_spread hk₁ hk).1, fun z => ?_,
    fun z => ?_, fun z => ⟨fun h4 => ?_, fun h4 => ?_⟩, fun z => ⟨fun h4 => ?_, fun h4 => ?_⟩,
    fun w hw => ?_, fun z hz => hwide z (hab.le.trans hz), fun z hz => ?_, fun z hz hzf => ?_,
    fun z hz hzg => ?_⟩
  · obtain ⟨a, ha, b, hb, c, h⟩ := fderiv_spread hk₁ hk z
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [h] at hv
    have h4 : v.re = 0 := (mul_eq_zero.1 (congrArg Complex.re hv)).resolve_left ha.ne'
    have h5 : b * v.im + c * v.re = 0 := congrArg Complex.im hv
    rw [h4, mul_zero, add_zero] at h5
    exact Complex.ext h4 ((mul_eq_zero.1 h5).resolve_left hb.ne')
  · obtain ⟨a, ha, b, hb, c, h⟩ := fderiv_spread hk₁ hk z
    rw [h]
    simpa using hb
  · by_contra! h5
    nlinarith [hnorm z]
  · rw [heq z h4]
    nlinarith
  · by_contra! h5
    nlinarith [hnorm z]
  · rw [heq z h4.le]
    nlinarith
  · obtain ⟨z, rfl⟩ := (bijective_spread hk₁ hk).2 w
    refine ⟨z, ?_, rfl⟩
    by_contra! h4
    have h5 : b ^ 2 ≤ normSq z := by
      rw [normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (by linarith) h4 2
    rcases le_or_gt a |z.re| with h6 | h6
    · linarith [hwide z h6, abs_re_le_norm (spread k₁ k z)]
    · have h7 : b - a ≤ |z.im| := by
        refine le_of_sq_le_sq ?_ (abs_nonneg _)
        rw [normSq_apply] at h5
        rw [sq_abs]
        nlinarith [abs_lt.1 h6]
      have h8 := (abs_im_le_norm _).trans hw
      rw [hfar z h5, abs_mul, abs_of_pos (show 0 < m + n by linarith)] at h8
      have h10 : (b - a) * (10 / (b - a)) = 10 := mul_div_cancel₀ _ (by linarith)
      nlinarith
  · by_contra! h4
    exact hz.not_ge (mul_nonneg h4 (hm0.le.trans (hk.le _)))
  · have h4 := hf z.re hz
    obtain ⟨h5, h6⟩ := hout f hfd z hz (by
      rw [abs_of_neg h4, abs_of_neg (hzf.trans h4)]
      linarith)
    rw [hfar z h5]
    rw [abs_of_neg h4] at h6
    nlinarith
  · have h4 := hg z.re hz
    obtain ⟨h5, h6⟩ := hout g hgd z hz (by
      rw [abs_of_pos h4, abs_of_pos (h4.trans hzg)]
      linarith)
    rw [hfar z h5]
    rw [abs_of_pos h4] at h6
    nlinarith

end FurtherNotions.KirbyErase

end
