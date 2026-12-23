/-
Coordinates onto the plane of a box in which two graphs bound a lens.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.FloerAnalysis.ISO.SineCoordinates

/-!
# The chart of a lens

Over an interval two graphs cross twice, transversally, and bound a lens between the crossings.
The box over the interval has coordinates onto the plane in which the first graph is the line of
height one and the second a parabola about the lens that is below this line outside and zero far
out.  The real line of these coordinates is a third graph, which misses the first one and is the
second one near the ends of the interval.

## Main results

* `FurtherProofs.BorderedGlue.exists_lensChart`: the coordinates.
-/

open scoped ContDiff Topology
open Set Filter Function FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.BorderedGlue

/-- A profile that is a parabola about the lens, below the line of height one outside and zero far
out. -/
theorem exists_profile : ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ x, x ^ 2 ≤ 36 / 25 → P x = 2 - x ^ 2) ∧
    (∀ x, 1 < x ^ 2 → P x < 1) ∧ ∀ x, 7 / 5 ≤ |x| → P x = 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨6 / 5, 7 / 5, by norm_num, by norm_num⟩
  have hχ0 : ∀ x, 7 / 5 ≤ |x| → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hx)
  refine ⟨fun x => χ x * (2 - x ^ 2), χ.contDiff.mul (contDiff_const.sub (contDiff_id.pow 2)),
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h : |x| ≤ 6 / 5 := by
      rw [← sq_abs] at hx
      nlinarith [abs_nonneg x]
    simp only
    rw [χ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]), one_mul]
  · rcases le_or_gt (7 / 5) |x| with h | h
    · simp [hχ0 x h]
    · have h2 : x ^ 2 < 49 / 25 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      nlinarith [χ.le_one (x := x), χ.nonneg (x := x)]
  · simp [hχ0 x hx]

/-- A function that is positive between two simple zeros and has no other zeros is negative
outside. -/
theorem neg_of_simple_zeros {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, g x = 0 ↔ x = -1 ∨ x = 1)
    (hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < g x) (hl : deriv g (-1) ≠ 0) (hr : deriv g 1 ≠ 0) {x : ℝ}
    (hx : 1 < x ^ 2) : g x < 0 := by
  by_contra hge
  have hx0 : g x ≠ 0 := fun h => by
    rcases (h0 x).1 h with rfl | rfl <;> norm_num at hx
  have hgx : 0 < g x := lt_of_le_of_ne (not_lt.1 hge) hx0.symm
  have hside : ∀ {I : Set ℝ}, I.OrdConnected → x ∈ I → (∀ y ∈ I, g y ≠ 0) → ∀ y ∈ I, 0 < g y :=
    fun {I} hI hxI hne y hy => by
      by_contra hle
      obtain ⟨z, hz, hz0⟩ := hI.isPreconnected.intermediate_value hy hxI hg.continuousOn
        ⟨not_lt.1 hle, hgx.le⟩
      exact hne z hz hz0
  rcases lt_or_ge 1 x with h | h
  · refine hr (IsLocalMin.deriv_eq_zero ?_)
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num)] with y hy
    rw [(h0 1).2 (.inr rfl)]
    rcases lt_trichotomy y 1 with h1 | rfl | h1
    · exact (hpos y ⟨hy, h1⟩).le
    · exact ((h0 1).2 (.inr rfl)).ge
    · refine (hside (I := Ioi 1) ordConnected_Ioi h (fun z hz h' => ?_) y h1).le
      rcases (h0 z).1 h' with rfl | rfl <;> norm_num at hz
  · have h' : x < -1 := by nlinarith
    refine hl (IsLocalMin.deriv_eq_zero ?_)
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 1 by norm_num)] with y hy
    rw [(h0 (-1)).2 (.inl rfl)]
    rcases lt_trichotomy y (-1) with h1 | rfl | h1
    · refine (hside (I := Iio (-1)) ordConnected_Iio h' (fun z hz h'' => ?_) y h1).le
      rcases (h0 z).1 h'' with rfl | rfl <;> norm_num at hz
    · exact ((h0 (-1)).2 (.inl rfl)).ge
    · exact (hpos y ⟨h1, hy⟩).le

/-- Such a function is a positive multiple of the height of the profile over the line. -/
theorem exists_pos_mul_profile {g P : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h0 : ∀ x, g x = 0 ↔ x = -1 ∨ x = 1) (hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < g x)
    (hl : deriv g (-1) ≠ 0) (hr : deriv g 1 ≠ 0) (hP : ContDiff ℝ ∞ P)
    (hP1 : ∀ x, x ^ 2 ≤ 36 / 25 → P x = 2 - x ^ 2) (hP2 : ∀ x, 1 < x ^ 2 → P x < 1) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ x, 0 < r x) ∧ ∀ x, g x = r x * (P x - 1) := by
  have hsign : ∀ x, (x ^ 2 < 1 ∧ 0 < g x ∧ 0 < P x - 1) ∨ (x ^ 2 = 1 ∧ g x = 0 ∧ P x - 1 = 0) ∨
      (1 < x ^ 2 ∧ g x < 0 ∧ P x - 1 < 0) := fun x => by
    rcases lt_trichotomy (x ^ 2) 1 with h | h | h
    · have h1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 h)
      exact .inl ⟨h, hpos x h1, by rw [hP1 x (by linarith)]; linarith⟩
    · refine .inr (.inl ⟨h, (h0 x).2 ?_, by rw [hP1 x (by linarith)]; linarith⟩)
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (one_pow 2).symm)).symm
    · exact .inr (.inr ⟨h, neg_of_simple_zeros hg.continuous h0 hpos hl hr h,
        by linarith [hP2 x h]⟩)
  have hd : ∀ {k : ℝ → ℝ} {x : ℝ}, deriv k x ≠ 0 → fderiv ℝ k x ≠ 0 := fun {k x} hk h =>
    hk (by rw [← fderiv_apply_one_eq_deriv, h]; rfl)
  have hdP : ∀ x, P x - 1 = 0 → deriv (fun x => P x - 1) x ≠ 0 := fun x hx => by
    have h1 : x ^ 2 = 1 := by
      rcases hsign x with h | h | h
      exacts [absurd hx h.2.2.ne', h.1, absurd hx h.2.2.ne]
    have hev : (fun x => P x - 1) =ᶠ[𝓝 x] fun x => 1 - x ^ 2 := by
      filter_upwards [(show Continuous fun y : ℝ => y ^ 2 by fun_prop).continuousAt.eventually_lt
        continuousAt_const (show x ^ 2 < 36 / 25 by rw [h1]; norm_num)] with y hy
      rw [hP1 y hy.le]
      ring
    rw [hev.deriv_eq]
    simp only [deriv_const_sub, deriv_pow_field, ne_eq, neg_eq_zero]
    rintro h
    have : x = 0 := by simpa using h
    simp [this] at h1
  obtain ⟨r, hr, hr0, he⟩ := DefiningQuotient.exists_contDiffOn_pos_mul (f := fun x => P x - 1)
    (g := g) isOpen_univ (hP.sub contDiff_const).contDiffOn hg.contDiffOn
    (fun x _ hx => hd (hdP x hx))
    (fun x _ hx => by
      rcases (h0 x).1 hx with rfl | rfl
      exacts [hd hl, hd hr])
    (fun x _ => by
      rcases hsign x with h | h | h
      · exact iff_of_false (not_lt.2 h.2.2.le) (not_lt.2 h.2.1.le)
      · simp [h.2.1, h.2.2]
      · exact iff_of_true h.2.2 h.2.1)
    fun x _ => by
      rcases hsign x with h | h | h
      · exact iff_of_false h.2.2.ne' h.2.1.ne'
      · exact iff_of_true h.2.2 h.2.1
      · exact iff_of_false h.2.2.ne h.2.1.ne
  exact ⟨r, contDiffOn_univ.1 hr, fun x => hr0 x trivial, fun x => he x trivial⟩

/-- An increasing map of the line onto an interval that has given values at minus one and one. -/
theorem exists_intervalChart {lo a b hi : ℝ} (ha : lo < a) (hab : a < b) (hb : b < hi) :
    ∃ θ ξ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ θ (-1) = a ∧ θ 1 = b ∧
      (∀ x, θ x ∈ Ioo lo hi) ∧ ContDiffOn ℝ ∞ ξ (Ioo lo hi) ∧ (∀ x, ξ (θ x) = x) ∧
      ∀ u ∈ Ioo lo hi, θ (ξ u) = u := by
  set R := (hi - lo) / 2 with hR
  set m := (lo + hi) / 2 with hm
  have hR0 : 0 < R := by linarith
  have hmem : ∀ u ∈ Ioo lo hi, |(u - m) / R| < 1 := fun u hu => by
    rw [abs_div, abs_of_pos hR0, div_lt_one hR0, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  set T : ℝ → ℝ := fun u => stripInverse ((u - m) / R) with hT
  have hTv : ∀ u ∈ Ioo lo hi, m + R * stripValue (T u) = u := fun u hu => by
    rw [hT, stripValue_stripInverse (hmem u hu), mul_div_cancel₀ _ hR0.ne']
    ring
  have hAB : T a < T b := by
    rw [← strictMono_stripValue.lt_iff_lt, ← mul_lt_mul_iff_right₀ hR0]
    linarith [hTv a ⟨ha, hab.trans hb⟩, hTv b ⟨ha.trans hab, hb⟩]
  set α := (T b - T a) / 2 with hα
  set β := (T a + T b) / 2 with hβ
  have hα0 : 0 < α := by linarith
  set θ : ℝ → ℝ := fun x => m + R * stripValue (α * x + β)
  have hθd : ∀ x, HasDerivAt θ (R * (1 / ((1 + (α * x + β) ^ 2) * √(1 + (α * x + β) ^ 2)) * α)) x :=
    fun x => by
      have h := (hasDerivAt_stripValue (α * x + β)).comp x
        (((hasDerivAt_id x).const_mul α).add_const β)
      exact ((h.const_mul R).const_add m).congr_deriv (by simp)
  have hpos : ∀ x, 0 < deriv θ x := fun x => by
    rw [(hθd x).deriv]
    positivity
  have hθm : ∀ x, θ x ∈ Ioo lo hi := fun x => by
    have h := abs_lt.1 (abs_stripValue_lt (α * x + β))
    constructor <;> simp only [θ] <;> nlinarith [h.1, h.2]
  have hξ : ∀ u ∈ Ioo lo hi, θ ((T u - β) / α) = u := fun u hu => by
    simp only [θ]
    rw [mul_div_cancel₀ _ hα0.ne', sub_add_cancel, hTv u hu]
  refine ⟨θ, fun u => (T u - β) / α, contDiff_const.add (contDiff_const.mul
    (contDiff_stripValue.comp ((contDiff_const.mul contDiff_id).add contDiff_const))), hpos, ?_, ?_,
    hθm, fun u hu => ContDiffAt.contDiffWithinAt ?_, fun x => ?_, hξ⟩
  · rw [← hTv a ⟨ha, hab.trans hb⟩]
    simp only [θ]
    congr 3
    ring
  · rw [← hTv b ⟨ha.trans hab, hb⟩]
    simp only [θ]
    congr 3
    ring
  · exact (((contDiffAt_stripInverse (hmem u hu)).comp (f := fun u => (u - m) / R) u
      ((contDiffAt_id.sub contDiffAt_const).div_const R)).sub contDiffAt_const).div_const α
  · exact (strictMono_of_deriv_pos hpos).injective (hξ _ (hθm x))

/-- **The chart of a lens.**  The box over an interval in which the graphs of `q` and `f` cross at
`a` and `b` has coordinates onto the plane, positive for the sign `e`, in which the graph of `q` is
the line of height one, that of `f` a profile and that of a third function `f₀` the real line. -/
theorem exists_lensChart {q f : ℝ → ℝ} {lo a b hi ρ τ e : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (he : e = 1 ∨ e = -1) (hρ : 0 < ρ) (ha : lo < a) (hab : a < b) (hb : b < hi)
    (hq : ContDiffOn ℝ ∞ q (Ioo lo hi)) (hf : ContDiffOn ℝ ∞ f (Ioo lo hi))
    (hqρ : ∀ u ∈ Ioo lo hi, |q u| < ρ) (hfρ : ∀ u ∈ Ioo lo hi, |f u| < ρ)
    (hzero : ∀ u ∈ Ioo lo hi, f u = q u ↔ u = a ∨ u = b) (hda : deriv f a ≠ deriv q a)
    (hdb : deriv f b ≠ deriv q b) (hpos : ∀ u ∈ Ioo a b, 0 < τ * (f u - q u)) :
    ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (P f₀ : ℝ → ℝ), ContDiff ℝ ∞ Ψ ∧ Injective Ψ ∧
      range Ψ = Ioo lo hi ×ˢ Ioo (-ρ) ρ ∧
      (∀ p, ∃ Ψ' : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt Ψ Ψ' p ∧
        0 < e * ((Ψ' (1, 0)).1 * (Ψ' (0, 1)).2 - (Ψ' (1, 0)).2 * (Ψ' (0, 1)).1)) ∧
      (∀ p, (Ψ p).2 = q (Ψ p).1 ↔ p.2 = 1) ∧ (∀ p, (Ψ p).2 = f (Ψ p).1 ↔ p.2 = P p.1) ∧
      (∀ p, (Ψ p).2 = f₀ (Ψ p).1 ↔ p.2 = 0) ∧ ContDiff ℝ ∞ P ∧ HasCompactSupport P ∧
      (∀ x, x ^ 2 ≤ 36 / 25 → P x = 2 - x ^ 2) ∧ (∀ x, 1 < x ^ 2 → P x < 1) ∧
      ContDiffOn ℝ ∞ f₀ (Ioo lo hi) ∧
      (∃ l h, lo < l ∧ h < hi ∧ ∀ u ∈ Ioo lo hi, u ∉ Icc l h → f₀ u = f u) ∧
      ∀ u ∈ Ioo lo hi, |f₀ u| < ρ ∧ τ * (f₀ u - q u) < 0 := by
  obtain ⟨θ, ξ, hθ, hθ0, hθa, hθb, hθm, hξ, hξθ, hθξ⟩ := exists_intervalChart ha hab hb
  have hmono : StrictMono θ := strictMono_of_deriv_pos hθ0
  obtain ⟨P, hP, hP1, hP2, hP0⟩ := exists_profile
  have hττ : τ * τ = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  have hdiv : ∀ {y : ℝ}, |y| < ρ → |y / ρ| < 1 := fun {y} hy => by
    rwa [abs_div, abs_of_pos hρ, div_lt_one hρ]
  -- the two graphs in the coordinates of the line
  set A : ℝ → ℝ := fun x => stripInverse (q (θ x) / ρ) with hA
  set B : ℝ → ℝ := fun x => stripInverse (f (θ x) / ρ) with hB
  have hsm : ∀ {k : ℝ → ℝ}, ContDiffOn ℝ ∞ k (Ioo lo hi) → (∀ u ∈ Ioo lo hi, |k u| < ρ) →
      ContDiff ℝ ∞ fun x => stripInverse (k (θ x) / ρ) := fun {k} hk hkρ =>
    contDiff_iff_contDiffAt.2 fun x => (contDiffAt_stripInverse (hdiv (hkρ _ (hθm x)))).comp
      (f := fun x => k (θ x) / ρ) x (((hk.contDiffAt (isOpen_Ioo.mem_nhds (hθm x))).comp x
        hθ.contDiffAt).div_const ρ)
  have hAs : ContDiff ℝ ∞ A := hsm hq hqρ
  have hBs : ContDiff ℝ ∞ B := hsm hf hfρ
  have hval : ∀ {k : ℝ → ℝ}, (∀ u ∈ Ioo lo hi, |k u| < ρ) → ∀ x,
      ρ * stripValue (stripInverse (k (θ x) / ρ)) = k (θ x) := fun {k} hkρ x => by
    rw [stripValue_stripInverse (hdiv (hkρ _ (hθm x))), mul_div_cancel₀ _ hρ.ne']
  have hAv : ∀ x, ρ * stripValue (A x) = q (θ x) := hval hqρ
  have hBv : ∀ x, ρ * stripValue (B x) = f (θ x) := hval hfρ
  have hlt : ∀ {x y : ℝ}, ρ * stripValue x < ρ * stripValue y ↔ x < y := fun {x y} => by
    rw [mul_lt_mul_iff_right₀ hρ, strictMono_stripValue.lt_iff_lt]
  have heq : ∀ {x y : ℝ}, ρ * stripValue x = ρ * stripValue y ↔ x = y := fun {x y} => by
    rw [mul_right_inj' hρ.ne', strictMono_stripValue.injective.eq_iff]
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hττ
  set g : ℝ → ℝ := fun x => τ * (B x - A x) with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.mul (hBs.sub hAs)
  have h0 : ∀ x, g x = 0 ↔ x = -1 ∨ x = 1 := fun x => by
    rw [hg, mul_eq_zero, or_iff_right hτ0, sub_eq_zero, ← heq, hAv, hBv, hzero _ (hθm x), ← hθa,
      ← hθb, hmono.injective.eq_iff, hmono.injective.eq_iff]
  have hgpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < g x := fun x hx => by
    have h := hpos (θ x) ⟨hθa ▸ hmono hx.1, hθb ▸ hmono hx.2⟩
    rw [← hAv, ← hBv] at h
    rcases hτ with rfl | rfl
    · have : A x < B x := hlt.1 (by linarith)
      simp only [hg]
      linarith
    · have : B x < A x := hlt.1 (by linarith)
      simp only [hg]
      linarith
  have hder : ∀ x, (x = -1 ∨ x = 1) → deriv f (θ x) ≠ deriv q (θ x) → deriv g x ≠ 0 := by
    intro x hx hne hgx
    have hAB : A x = B x := by
      have := (h0 x).2 hx
      rw [hg, mul_eq_zero, or_iff_right hτ0, sub_eq_zero] at this
      exact this.symm
    have hθ' := ((hθ.differentiable (by simp)) x).hasDerivAt
    have key : ∀ {k C : ℝ → ℝ}, ContDiffOn ℝ ∞ k (Ioo lo hi) → ContDiff ℝ ∞ C →
        (∀ x, ρ * stripValue (C x) = k (θ x)) → ρ * (1 / ((1 + C x ^ 2) * √(1 + C x ^ 2)) *
          deriv C x) = deriv k (θ x) * deriv θ x := fun {k C} hk hC he => by
      have h1 := (((hasDerivAt_stripValue (C x)).comp x
        ((hC.differentiable (by simp)) x).hasDerivAt).const_mul ρ)
      have h2 := (((hk.contDiffAt (isOpen_Ioo.mem_nhds (hθm x))).differentiableAt
        (by simp)).hasDerivAt.comp x hθ')
      exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall he))
    have hAd := key hq hAs hAv
    have hBd := key hf hBs hBv
    have hd : deriv A x = deriv B x := by
      have : deriv g x = τ * (deriv B x - deriv A x) :=
        ((((hBs.differentiable (by simp)) x).hasDerivAt.sub
          ((hAs.differentiable (by simp)) x).hasDerivAt).const_mul τ).deriv
      rw [this, mul_eq_zero, or_iff_right hτ0, sub_eq_zero] at hgx
      exact hgx.symm
    rw [hAB, hd, hBd] at hAd
    exact hne (mul_right_cancel₀ (hθ0 x).ne' hAd)
  obtain ⟨r, hr, hr0, hgr⟩ := exists_pos_mul_profile hgs h0 hgpos
    (hder (-1) (.inl rfl) (by rwa [hθa])) (hder 1 (.inr rfl) (by rwa [hθb])) hP hP1 hP2
  set σ := τ * e with hσ
  have hee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hσσ : σ * σ = 1 := by linear_combination e * e * hττ + hee
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσσ
  have hσsq : ∀ x, (σ * x) ^ 2 = x ^ 2 := fun x => by linear_combination x ^ 2 * hσσ
  have hσabs : ∀ x, |σ * x| = |x| := fun x => by
    rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, hσsq]
  -- the fibres
  set F : ℝ → ℝ → ℝ := fun x t => ρ * stripValue (A x + τ * r x * t) with hF
  have hFq : ∀ x t, F x t = q (θ x) ↔ t = 0 := fun x t => by
    rw [← hAv, hF, heq, add_eq_left, mul_eq_zero, or_iff_right (mul_ne_zero hτ0 (hr0 x).ne')]
  have hFf : ∀ x t, F x t = f (θ x) ↔ t = P x - 1 := fun x t => by
    have h1 : B x = A x + τ * r x * (P x - 1) := by
      linear_combination τ * hgr x - (B x - A x) * hττ
    rw [← hBv, hF, heq, h1, add_right_inj, mul_right_inj' (mul_ne_zero hτ0 (hr0 x).ne')]
  have hFi : ∀ x t t', F x t = F x t' ↔ t = t' := fun x t t' => by
    rw [hF, heq, add_right_inj, mul_right_inj' (mul_ne_zero hτ0 (hr0 x).ne')]
  have hFρ : ∀ x t, |F x t| < ρ := fun x t => by
    rw [hF, abs_mul, abs_of_pos hρ]
    exact mul_lt_of_lt_one_right hρ (abs_stripValue_lt _)
  have hFs : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2 := contDiff_const.mul
    (contDiff_stripValue.comp ((hAs.comp contDiff_fst).add ((contDiff_const.mul
      (hr.comp contDiff_fst)).mul contDiff_snd)))
  refine ⟨fun p => (θ (σ * p.1), F (σ * p.1) (p.2 - 1)), fun x => P (σ * x), fun u => F (ξ u) (-1),
    ?_, fun p p' h => ?_, ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_,
    hP.comp (contDiff_const.mul contDiff_id), ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_,
    fun u hu => ⟨hFρ _ _, ?_⟩⟩
  · exact (hθ.comp (contDiff_const.mul contDiff_fst)).prodMk
      (hFs.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : p.1 = p'.1 := mul_left_cancel₀ hσ0 (hmono.injective h1)
    simp only [h3, hFi, sub_left_inj] at h2
    exact Prod.ext h3 h2
  · refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨hθm _, abs_lt.1 (hFρ _ _)⟩
    · have h1 : σ * (σ * ξ p.1) = ξ p.1 := by rw [← mul_assoc, hσσ, one_mul]
      refine ⟨(σ * ξ p.1, (stripInverse (p.2 / ρ) - A (ξ p.1)) / (τ * r (ξ p.1)) + 1),
        Prod.ext ?_ ?_⟩
      · simp only [h1, hθξ _ hp.1]
      · simp only [h1, hF, add_sub_cancel_right]
        rw [mul_div_cancel₀ _ (mul_ne_zero hτ0 (hr0 _).ne'), add_sub_cancel,
          stripValue_stripInverse (hdiv (abs_lt.2 hp.2)), mul_div_cancel₀ _ hρ.ne']
  · have h1 := ((hθ.differentiable (by simp)) (σ * p.1)).hasDerivAt.comp_hasFDerivAt p
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul σ)
    have hI : ContDiff ℝ ∞ fun p : ℝ × ℝ => F (σ * p.1) (p.2 - 1) :=
      hFs.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.sub contDiff_const))
    have h2 := ((hI.differentiable (by simp)) p).hasFDerivAt
    refine ⟨_, h1.prodMk h2, ?_⟩
    have hc : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2 h2 hc
    have h5 := h3.unique (((hasDerivAt_stripValue _).comp p.2 ((((hasDerivAt_id p.2).sub_const
      1).const_mul (τ * r (σ * p.1))).const_add (A (σ * p.1)))).const_mul ρ)
    set w := A (σ * p.1) + τ * r (σ * p.1) * (id p.2 - 1)
    have h6 : 0 < deriv θ (σ * p.1) * (ρ * (1 / ((1 + w ^ 2) * √(1 + w ^ 2)) * r (σ * p.1))) :=
      mul_pos (hθ0 _) (mul_pos hρ (mul_pos (by positivity) (hr0 _)))
    simp only [ContinuousLinearMap.prod_apply, h5, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, mul_one, mul_zero, sub_zero]
    refine h6.trans_eq ?_
    linear_combination -(deriv θ (σ * p.1) * (ρ * (1 / ((1 + w ^ 2) * √(1 + w ^ 2)) *
      r (σ * p.1)))) * hσσ
  · simp only [hFq, sub_eq_zero]
  · simp only [hFf, sub_left_inj]
  · simp only [hξθ, hFi]
    constructor <;> intro h <;> linarith
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(7 / 5 : ℝ)) (b := 7 / 5)) fun x hx => ?_
    refine hP0 _ ?_
    rw [hσabs]
    exact not_lt.1 fun h => hx (abs_le.1 h.le)
  · exact (hP1 _ (by rwa [hσsq])).trans (by rw [hσsq])
  · exact hP2 _ (by rwa [hσsq])
  · exact hFs.comp_contDiffOn (hξ.prodMk contDiffOn_const)
  · refine ⟨θ (-(7 / 5)), θ (7 / 5), (hθm _).1, (hθm _).2, fun u hu hne => ?_⟩
    have h1 : 7 / 5 ≤ |ξ u| := not_lt.1 fun h => hne (by
      have h2 := abs_lt.1 h
      rw [← hθξ u hu]
      exact ⟨hmono.monotone h2.1.le, hmono.monotone h2.2.le⟩)
    conv_rhs => rw [← hθξ u hu]
    rw [hFf, hP0 _ h1, zero_sub]
  · have h1 : q u = ρ * stripValue (A (ξ u)) := by rw [hAv, hθξ u hu]
    rw [h1]
    have h2 := hr0 (ξ u)
    rcases hτ with h | h
    · have := (hlt (x := A (ξ u) + τ * r (ξ u) * -1) (y := A (ξ u))).2 (by rw [h]; linarith)
      rw [h] at this ⊢
      simp only [hF, h]
      linarith
    · have := (hlt (x := A (ξ u)) (y := A (ξ u) + τ * r (ξ u) * -1)).2 (by rw [h]; linarith)
      rw [h] at this ⊢
      simp only [hF, h]
      linarith

end FurtherProofs.BorderedGlue

end
