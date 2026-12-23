/-
Increasing functions used to reparametrise bands.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Reparametrisations of bands

A smooth function with positive derivative on an interval, which rises there by less than a turn,
agrees on each smaller interval with a lift of a diffeomorphism of the circle.  An interval can be
squeezed into a neighbourhood of one of its ends by an increasing function which moves nothing
outside a larger one.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_circleLift`: the lift.
* `FloerTheory.TorsionNonvanishing.exists_squeeze`: the squeeze.
-/

open Set Filter Real
open scoped Topology ContDiff

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- **A lift of a diffeomorphism of the circle with a given arc.** -/
theorem exists_circleLift {v : ℝ → ℝ} {p q a b : ℝ} (hv : ContDiffOn ℝ ∞ v (Ioo p q))
    (hv' : ∀ t ∈ Ioo p q, 0 < deriv v t) (hpa : p < a) (hab : a ≤ b) (hbq : b < q)
    (hlen : b < a + 2 * π) (hrise : v b < v a + 2 * π) :
    ∃ U : ℝ → ℝ, ContDiff ℝ ∞ U ∧ (∀ x, 0 < deriv U x) ∧
      (∀ x, U (x + 2 * π) = U x + 2 * π) ∧ EqOn U v (Icc a b) := by
  set P : ℝ := 2 * π with hP
  have hP0 : 0 < P := two_pi_pos
  -- widen the interval
  obtain ⟨e, he, hea, heb, helen, herise⟩ : ∃ e, 0 < e ∧ p < a - e ∧ b + e < q ∧
      b + e < a - e + P ∧ v (b + e) < v (a - e) + P := by
    have hc : ∀ x, a ≤ x → x ≤ b → ContinuousAt v x := fun x h₁ h₂ =>
      hv.continuousOn.continuousAt (Ioo_mem_nhds (hpa.trans_le h₁) (h₂.trans_lt hbq))
    have hl : ∀ᶠ e in 𝓝 (0 : ℝ), p < a - e ∧ b + e < q ∧ b + e < a - e + P ∧
        v (b + e) < v (a - e) + P := by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
      · exact continuousAt_const.eventually_lt (by fun_prop) (by simpa using hpa)
      · exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hbq)
      · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hlen)
      · exact ContinuousAt.eventually_lt
          ((hc b hab le_rfl).comp_of_eq (by fun_prop) (by simp))
          (((hc a le_rfl hab).comp_of_eq (by fun_prop) (by simp)).add continuousAt_const)
          (by simpa using hrise)
    obtain ⟨e, he, h⟩ := ((hl.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp fun e h => And.intro h.2 h.1
    exact ⟨e, he, h⟩
  -- join the function with its translate
  obtain ⟨h, hh, hh', hhl, hhr⟩ := Real.exists_increasing_join (g := fun t => v (t - P) + P)
    (p' := p + P) (q' := q + P) hv hv'
    ((hv.comp (contDiff_id.sub contDiff_const).contDiffOn fun t ht =>
      show t - P ∈ Ioo p q from ⟨by linarith [ht.1], by linarith [ht.2]⟩).add contDiffOn_const)
    (fun t ht => by
      rw [deriv_add_const, deriv_comp_sub_const]
      exact hv' _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hea (by linarith : a - e ≤ b + e) heb (b := a - e + P) (b₀ := b + e + P) helen (by linarith)
    (by linarith) (by linarith) (by simpa using herise)
  have hshift : ∀ x ∈ Icc (a - e) (b + e), h (x + P) = h x + P := fun x hx => by
    rw [hhl x hx, hhr _ ⟨by linarith [hx.1], by linarith [hx.2]⟩, add_sub_cancel_right]
  set U : ℝ → ℝ := fun x => h (toIcoMod hP0 a x) + toIcoDiv hP0 a x * P with hU
  have hmod : ∀ x, toIcoMod hP0 a x = x - toIcoDiv hP0 a x * P := fun x => by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  -- near every point it is a translate of the join
  have hloc : ∀ x, ∃ k : ℤ, U =ᶠ[𝓝 x] fun y => h (y - k * P) + k * P := by
    intro x
    set k := toIcoDiv hP0 a x with hk
    have hx := toIcoMod_mem_Ico hP0 a x
    rw [hmod x, ← hk] at hx
    refine ⟨k, ?_⟩
    filter_upwards [Ioo_mem_nhds (show x - min e (a + P - (x - k * P)) < x by
        linarith [lt_min he (show 0 < a + P - (x - k * P) by linarith [hx.2])])
      (show x < x + min e (a + P - (x - k * P)) by
        linarith [lt_min he (show 0 < a + P - (x - k * P) by linarith [hx.2])])] with y hy
    have h₁ := min_le_left e (a + P - (x - k * P))
    have h₂ := min_le_right e (a + P - (x - k * P))
    rcases lt_or_ge (y - k * P) a with hlt | hge
    · have hd : toIcoDiv hP0 a y = k - 1 := toIcoDiv_eq_of_sub_zsmul_mem_Ico hP0
        (by rw [zsmul_eq_mul]; push_cast; exact ⟨by linarith [hy.1, hx.1], by linarith⟩)
      simp only [hU, hmod, hd]
      push_cast
      rw [show y - (k - 1) * P = y - k * P + P by ring,
        hshift _ ⟨by linarith [hy.1, hx.1], by linarith⟩]
      ring
    · have hd : toIcoDiv hP0 a y = k := toIcoDiv_eq_of_sub_zsmul_mem_Ico hP0
        (by rw [zsmul_eq_mul]; exact ⟨hge, by linarith [hy.2]⟩)
      simp only [hU, hmod, hd]
  refine ⟨U, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk⟩ := hloc x
    exact ((hh.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
      |>.congr_of_eventuallyEq hk
  · obtain ⟨k, hk⟩ := hloc x
    rw [hk.deriv_eq, deriv_add_const, deriv_comp_sub_const]
    exact hh' _
  · simp only [hU, toIcoMod_add_right, toIcoDiv_add_right]
    push_cast
    ring
  · have hd : toIcoDiv hP0 a x = 0 := toIcoDiv_eq_of_sub_zsmul_mem_Ico hP0
      (by rw [zero_smul, sub_zero]; exact ⟨hx.1, by linarith [hx.2]⟩)
    simp only [hU, hmod, hd]
    simp [hhl x ⟨by linarith [hx.1], by linarith [hx.2]⟩]

/-- **A squeeze.**  An increasing function which moves no point outside `(a, d)`, lowers every
point and takes `c` below `b`. -/
theorem exists_squeeze {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧ (∀ t, t ≤ a → τ t = t) ∧
      (∀ t, d ≤ t → τ t = t) ∧ ∀ t, a ≤ t → t ≤ c → a ≤ τ t ∧ τ t < b := by
  -- a line of small slope through a middle point
  set m : ℝ := (a + b) / 2 with hm
  set κ : ℝ := (b - m) / (2 * (c - a + 1)) with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκb : m + κ * (c - a) < b := by
    have h : κ * (2 * (c - a + 1)) = b - m := div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hid : ∀ t : ℝ, 0 < deriv (fun t : ℝ => t) t := fun t => by simp
  have hline : ∀ t : ℝ, 0 < deriv (fun t => m + κ * (t - a)) t := fun t => by simpa using hκ0
  obtain ⟨f, hf, hf', hfl, hfr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (contDiff_id (𝕜 := ℝ)) (g := fun t => m + κ * (t - a)) (by fun_prop) hid hline
    hab (by nlinarith : a < m + κ * (b - a))
  have hfc : f c = m + κ * (c - a) := hfr c hbc
  obtain ⟨τ, hτ, hτ', hτl, hτr⟩ := RibbonGraphB.exists_smooth_increasing_glue hf
    (contDiff_id (𝕜 := ℝ)) hf' hid hcd (by rw [hfc, id]; linarith)
  refine ⟨τ, hτ, hτ', fun t ht => ?_, fun t ht => hτr t ht, fun t hat htc => ?_⟩
  · rw [hτl t (by linarith), hfl t ht, id]
  · have hmono := (strictMono_of_deriv_pos hf').monotone
    rw [hτl t htc]
    exact ⟨le_of_eq_of_le (hfl a le_rfl).symm (hmono hat), (hmono htc).trans_lt (hfc ▸ hκb)⟩

end FloerTheory.TorsionNonvanishing
