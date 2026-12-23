/-
Periodic functions with one maximum and one minimum on a period.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Compact

/-!
# Periodic functions with two monotone arcs

The height of a knot with one maximum is a periodic function on the line that rises on an arc
`(a, b)` and falls on the complementary arc `(b, a + 2π)`.  This file finds the two arcs for a
periodic function with non-degenerate critical points and one maximum on a period
(`Knot.OneBridge.exists_arcs`) and records what the two arcs give: the derivative vanishes at the
two ends, the critical parameters of a period are the two ends, and two distinct parameters of a
period with the same value lie one on each arc (`Knot.OneBridge.partners_of_arcs`).
-/

open Set

namespace Knot

namespace OneBridge
/-- Maximum principle on an interval: a continuous function with no local maximum inside `(c, d)`
is bounded on `[c, d]` by the larger of its two end values. -/
theorem le_max_of_no_localMax {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ} (hcd : c ≤ d)
    (h : ∀ t ∈ Ioo c d, ¬ IsLocalMax f t) {t : ℝ} (ht : t ∈ Icc c d) :
    f t ≤ max (f c) (f d) := by
  obtain ⟨m, hm, hmax⟩ := (isCompact_Icc : IsCompact (Icc c d)).exists_isMaxOn
    (nonempty_Icc.2 hcd) hf.continuousOn
  have hmt : f t ≤ f m := hmax ht
  by_cases hmc : m = c
  · exact hmt.trans (hmc ▸ le_max_left _ _)
  by_cases hmd : m = d
  · exact hmt.trans (hmd ▸ le_max_right _ _)
  · exfalso
    have hm' : m ∈ Ioo c d := ⟨lt_of_le_of_ne hm.1 (Ne.symm hmc), lt_of_le_of_ne hm.2 hmd⟩
    exact h m hm' (hmax.isLocalMax (Icc_mem_nhds hm'.1 hm'.2))

/-- A continuous function with no local maximum inside `(p, q)` whose least value on `[p, q]` is
taken at `p` has no local minimum inside `(p, q)` either. -/
theorem no_localMin_of_min_left {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ}
    (h : ∀ t ∈ Ioo p q, ¬ IsLocalMax f t) (hp : ∀ t ∈ Icc p q, f p ≤ f t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo p q) : ¬ IsLocalMin f t₀ := by
  intro hmin
  have hle : ∀ t ∈ Icc p t₀, f t ≤ f t₀ := by
    intro t ht
    have := le_max_of_no_localMax hf ht₀.1.le
      (fun s hs => h s ⟨hs.1, hs.2.trans ht₀.2⟩) ht
    rwa [max_eq_right (hp t₀ ⟨ht₀.1.le, ht₀.2.le⟩)] at this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  set u := max ((p + t₀) / 2) (t₀ - ε / 2) with hu
  have hu1 : p < u := lt_of_lt_of_le (by linarith [ht₀.1]) (le_max_left _ _)
  have hu2 : u < t₀ := max_lt (by linarith [ht₀.1]) (by linarith)
  have hu3 : t₀ - ε / 2 ≤ u := le_max_right _ _
  have hfu : f u = f t₀ := by
    refine le_antisymm (hle u ⟨hu1.le, hu2.le⟩) (hball ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine h u ⟨hu1, hu2.trans ht₀.2⟩ ?_
  have hnhds : Ioo p t₀ ∈ nhds u := Ioo_mem_nhds hu1 hu2
  exact Filter.mem_of_superset hnhds fun x hx => by
    show f x ≤ f u
    rw [hfu]
    exact hle x ⟨hx.1.le, hx.2.le⟩

/-- A continuous function with no local maximum inside `(p, q)` whose least value on `[p, q]` is
taken at `q` has no local minimum inside `(p, q)` either. -/
theorem no_localMin_of_min_right {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ}
    (h : ∀ t ∈ Ioo p q, ¬ IsLocalMax f t) (hq : ∀ t ∈ Icc p q, f q ≤ f t) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo p q) : ¬ IsLocalMin f t₀ := by
  intro hmin
  have hle : ∀ t ∈ Icc t₀ q, f t ≤ f t₀ := by
    intro t ht
    have := le_max_of_no_localMax hf ht₀.2.le
      (fun s hs => h s ⟨ht₀.1.trans hs.1, hs.2⟩) ht
    rwa [max_eq_left (hq t₀ ⟨ht₀.1.le, ht₀.2.le⟩)] at this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmin
  set u := min ((t₀ + q) / 2) (t₀ + ε / 2) with hu
  have hu1 : u < q := lt_of_le_of_lt (min_le_left _ _) (by linarith [ht₀.2])
  have hu2 : t₀ < u := lt_min (by linarith [ht₀.2]) (by linarith)
  have hu3 : u ≤ t₀ + ε / 2 := min_le_right _ _
  have hfu : f u = f t₀ := by
    refine le_antisymm (hle u ⟨hu2.le, hu1.le⟩) (hball ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine h u ⟨ht₀.1.trans hu2, hu1⟩ ?_
  have hnhds : Ioo t₀ q ∈ nhds u := Ioo_mem_nhds hu2 hu1
  exact Filter.mem_of_superset hnhds fun x hx => by
    show f x ≤ f u
    rw [hfu]
    exact hle x ⟨hx.1.le, hx.2.le⟩

/-- **Arcs of a periodic Morse function with one maximum.**  Let `z` be a twice continuously
differentiable `2π`-periodic function whose critical points are non-degenerate and all of whose
local maxima lie in one class modulo `2π`.  Then the circle splits into two arcs: there are
`a < b < a + 2π` such that `z` increases strictly (with positive derivative) on `(a, b)` and
decreases strictly (with negative derivative) on `(b, a + 2π)`; `a` and `b` are critical. -/
theorem exists_arcs {z : ℝ → ℝ} (hz : ContDiff ℝ 2 z)
    (hper : Function.Periodic z (2 * Real.pi))
    (hmorse : ∀ t, deriv z t = 0 → deriv (deriv z) t ≠ 0)
    (hmax : ∀ s t, IsLocalMax z s → IsLocalMax z t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ a b : ℝ, a < b ∧ b < a + 2 * Real.pi ∧ (∀ t ∈ Ioo a b, 0 < deriv z t) ∧
      (∀ t ∈ Ioo b (a + 2 * Real.pi), deriv z t < 0) ∧ deriv z a = 0 ∧ deriv z b = 0 := by
  have hcont : Continuous z := hz.continuous
  have hdiff : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hcont' : Continuous (deriv z) := hz.continuous_deriv (by norm_num)
  have hpi : 0 < 2 * Real.pi := by positivity
  obtain ⟨b, -, hb⟩ := (isCompact_Icc : IsCompact (Icc 0 (2 * Real.pi))).exists_isMaxOn
    (nonempty_Icc.2 hpi.le) hcont.continuousOn
  have hbmax : ∀ t, z t ≤ z b := by
    intro t
    obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ hpi t
    rw [hty]
    exact hb ⟨hy.1, hy.2.le⟩
  obtain ⟨a, ha_mem, ha⟩ := (isCompact_Icc : IsCompact (Icc (b - 2 * Real.pi) b)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hcont.continuousOn
  have hamin : ∀ t, z a ≤ z t := by
    intro t
    obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico hpi t (b - 2 * Real.pi)
    rw [hty]
    exact ha ⟨hy.1, by linarith [hy.2]⟩
  have hlt : z a < z b := by
    rcases (hamin b).lt_or_eq with h | h
    · exact h
    · exfalso
      have hconst : z = fun _ => z b := funext fun t => le_antisymm (hbmax t) (h ▸ hamin t)
      have hz' : deriv z = fun _ => 0 := by
        rw [hconst]
        funext t
        simp
      exact hmorse 0 (by rw [hz']) (by rw [hz']; simp)
  have hab : a < b := lt_of_le_of_ne ha_mem.2 fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hba : b - 2 * Real.pi < a := lt_of_le_of_ne ha_mem.1 fun h => by
    rw [← h, hper.sub_eq b] at hlt
    exact lt_irrefl _ hlt
  have hbloc : IsLocalMax z b := Filter.Eventually.of_forall hbmax
  have haloc : IsLocalMin z a := Filter.Eventually.of_forall hamin
  have hper_a : z (a + 2 * Real.pi) = z a := hper a
  -- no local maximum on the two open arcs
  have hnomax1 : ∀ t ∈ Ioo a b, ¬ IsLocalMax z t := by
    intro t ht h
    obtain ⟨k, hk⟩ := hmax t b h hbloc
    have h1 : (-1 : ℝ) < k := by
      by_contra hcon
      have : (k : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi.le
      linarith [ht.1]
    have h2 : (k : ℝ) < 0 := by
      by_contra hcon
      have : 0 ≤ (k : ℝ) * (2 * Real.pi) := mul_nonneg (not_lt.1 hcon) hpi.le
      linarith [ht.2]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (0 : ℤ) := by exact_mod_cast h2
    omega
  have hnomax2 : ∀ t ∈ Ioo b (a + 2 * Real.pi), ¬ IsLocalMax z t := by
    intro t ht h
    obtain ⟨k, hk⟩ := hmax t b h hbloc
    have h1 : (0 : ℝ) < k := by
      by_contra hcon
      have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hpi.le
      linarith [ht.1]
    have h2 : (k : ℝ) < 1 := by
      by_contra hcon
      have : 1 * (2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi.le
      linarith [ht.2]
    have h1' : (0 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hnomin1 : ∀ t ∈ Ioo a b, ¬ IsLocalMin z t := fun t ht =>
    no_localMin_of_min_left hcont hnomax1 (fun s _ => hamin s) ht
  have hnomin2 : ∀ t ∈ Ioo b (a + 2 * Real.pi), ¬ IsLocalMin z t := fun t ht =>
    no_localMin_of_min_right hcont hnomax2 (fun s _ => hper_a ▸ hamin s) ht
  -- the derivative does not vanish on the open arcs
  have hne : ∀ t, ¬ IsLocalMax z t → ¬ IsLocalMin z t → deriv z t ≠ 0 := by
    intro t h1 h2 h0
    rcases lt_or_gt_of_ne (hmorse t h0) with h | h
    · exact h1 (isLocalMax_of_deriv_deriv_neg h h0 hcont.continuousAt)
    · exact h2 (isLocalMin_of_deriv_deriv_pos h h0 hcont.continuousAt)
  have hne1 : ∀ t ∈ Ioo a b, deriv z t ≠ 0 := fun t ht => hne t (hnomax1 t ht) (hnomin1 t ht)
  have hne2 : ∀ t ∈ Ioo b (a + 2 * Real.pi), deriv z t ≠ 0 := fun t ht =>
    hne t (hnomax2 t ht) (hnomin2 t ht)
  refine ⟨a, b, hab, by linarith, ?_, ?_, haloc.deriv_eq_zero, hbloc.deriv_eq_zero⟩
  · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope z hab hcont.continuousOn hdiff.differentiableOn
    have hcpos : 0 < deriv z c := by
      rw [hc']
      exact div_pos (by linarith) (by linarith)
    intro t ht
    by_contra hcon
    have htneg : deriv z t ≤ 0 := not_lt.1 hcon
    have hsub : uIcc t c ⊆ Ioo a b := by
      intro x hx
      rcases le_total t c with h | h
      · rw [uIcc_of_le h] at hx
        exact ⟨ht.1.trans_le hx.1, hx.2.trans_lt hc.2⟩
      · rw [uIcc_of_ge h] at hx
        exact ⟨hc.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
    have hmem : (0 : ℝ) ∈ uIcc (deriv z t) (deriv z c) := by
      rw [uIcc_of_le (htneg.trans hcpos.le)]
      exact ⟨htneg, hcpos.le⟩
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc hcont'.continuousOn hmem
    exact hne1 ξ (hsub hξ) hξ0
  · have hab2 : b < a + 2 * Real.pi := by linarith
    obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope z hab2 hcont.continuousOn hdiff.differentiableOn
    have hcneg : deriv z c < 0 := by
      rw [hc', hper_a]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    intro t ht
    by_contra hcon
    have htpos : 0 ≤ deriv z t := not_lt.1 hcon
    have hsub : uIcc t c ⊆ Ioo b (a + 2 * Real.pi) := by
      intro x hx
      rcases le_total t c with h | h
      · rw [uIcc_of_le h] at hx
        exact ⟨ht.1.trans_le hx.1, hx.2.trans_lt hc.2⟩
      · rw [uIcc_of_ge h] at hx
        exact ⟨hc.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
    have hmem : (0 : ℝ) ∈ uIcc (deriv z t) (deriv z c) := by
      rw [uIcc_of_ge (hcneg.le.trans htpos)]
      exact ⟨hcneg.le, htpos⟩
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc hcont'.continuousOn hmem
    exact hne2 ξ (hsub hξ) hξ0

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := by
  intro t
  have h := deriv_comp_add_const f c t
  rw [← h]
  congr 1
  funext s
  exact hf s

/-- A real number strictly between `0` and `2π` is not an integer multiple of `2π`. -/
theorem ne_int_mul_two_pi {d : ℝ} (h0 : 0 < d) (h1 : d < 2 * Real.pi) (k : ℤ) :
    d ≠ k * (2 * Real.pi) := by
  intro hk
  have hπ := Real.pi_pos
  rw [hk] at h0 h1
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have h2 : 0 < k := by exact_mod_cast hk0
  have h3 : k < 1 := by exact_mod_cast hk1
  omega

/-- Every real number is congruent modulo `2π` to a number of the interval `[a, a + 2π)`. -/
theorem exists_mem_Ico_add_int_mul (a t : ℝ) :
    ∃ t₀ ∈ Ico a (a + 2 * Real.pi), ∃ k : ℤ, t = t₀ + k * (2 * Real.pi) := by
  refine ⟨toIcoMod Real.two_pi_pos a t, toIcoMod_mem_Ico _ a t, toIcoDiv Real.two_pi_pos a t, ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a t
  rw [zsmul_eq_mul] at h
  exact h.symm

/-- A continuously differentiable periodic function that rises on `(a, b)` and falls on
`(b, a + 2π)` has vanishing derivative at `a` and at `b`. -/
theorem deriv_eq_zero_of_arcs {z : ℝ → ℝ} (hz : ContDiff ℝ 1 z)
    (hzp : Function.Periodic z (2 * Real.pi)) {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * Real.pi) (hup : ∀ t ∈ Ioo a b, 0 < deriv z t)
    (hdown : ∀ t ∈ Ioo b (a + 2 * Real.pi), deriv z t < 0) :
    deriv z a = 0 ∧ deriv z b = 0 := by
  have hz'c : Continuous (deriv z) := hz.continuous_deriv le_rfl
  have hnonneg : ∀ t ∈ Icc a b, 0 ≤ deriv z t := by
    have : closure (Ioo a b) ⊆ {t | 0 ≤ deriv z t} :=
      closure_minimal (fun t ht => (hup t ht).le) (isClosed_le continuous_const hz'c)
    rwa [closure_Ioo hab.ne] at this
  have hnonpos : ∀ t ∈ Icc b (a + 2 * Real.pi), deriv z t ≤ 0 := by
    have : closure (Ioo b (a + 2 * Real.pi)) ⊆ {t | deriv z t ≤ 0} :=
      closure_minimal (fun t ht => (hdown t ht).le) (isClosed_le hz'c continuous_const)
    rwa [closure_Ioo hba.ne] at this
  constructor
  · have h1 := hnonneg a (left_mem_Icc.2 hab.le)
    have h2 := hnonpos (a + 2 * Real.pi) (right_mem_Icc.2 hba.le)
    rw [periodic_deriv hzp a] at h2
    exact le_antisymm h2 h1
  · exact le_antisymm (hnonpos b (left_mem_Icc.2 hba.le)) (hnonneg b (right_mem_Icc.2 hab.le))

/-- For a function rising on `(a, b)` and falling on `(b, a + 2π)`, the only parameters of the
period `[a, a + 2π)` at which the derivative vanishes are `a` and `b`. -/
theorem eq_or_eq_of_deriv_eq_zero {z : ℝ → ℝ} {a b : ℝ}
    (hup : ∀ t ∈ Ioo a b, 0 < deriv z t)
    (hdown : ∀ t ∈ Ioo b (a + 2 * Real.pi), deriv z t < 0) {t : ℝ}
    (ht : t ∈ Ico a (a + 2 * Real.pi)) (h : deriv z t = 0) : t = a ∨ t = b := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm h1)
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · exact (hup t ⟨hat, h3⟩).ne' h
  · exact (hdown t ⟨h3, ht.2⟩).ne h

/-- For a continuous periodic function rising on `(a, b)` and falling on `(b, a + 2π)`, two
distinct parameters of the period `[a, a + 2π)` with the same value lie one inside each arc. -/
theorem partners_of_arcs {z : ℝ → ℝ} (hzc : Continuous z)
    (hzp : Function.Periodic z (2 * Real.pi)) {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * Real.pi) (hup : ∀ t ∈ Ioo a b, 0 < deriv z t)
    (hdown : ∀ t ∈ Ioo b (a + 2 * Real.pi), deriv z t < 0) {s t : ℝ}
    (hs : s ∈ Ico a (a + 2 * Real.pi)) (ht : t ∈ Ico a (a + 2 * Real.pi)) (hst : z s = z t)
    (hne : s ≠ t) :
    (t ∈ Ioo a b ∧ s ∈ Ioo b (a + 2 * Real.pi)) ∨ (s ∈ Ioo a b ∧ t ∈ Ioo b (a + 2 * Real.pi)) := by
  have hmono : StrictMonoOn z (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hzc.continuousOn
      (by simpa [interior_Icc] using hup)
  have hanti : StrictAntiOn z (Icc b (a + 2 * Real.pi)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hzc.continuousOn
      (by simpa [interior_Icc] using hdown)
  have hza : z (a + 2 * Real.pi) = z a := hzp a
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hbJ : b ∈ Icc b (a + 2 * Real.pi) := left_mem_Icc.2 hba.le
  have haJ : a + 2 * Real.pi ∈ Icc b (a + 2 * Real.pi) := right_mem_Icc.2 hba.le
  -- a parameter of the rising arc and one strictly inside the falling arc, of equal height
  have key : ∀ p q : ℝ, p ∈ Icc a b → q ∈ Ioo b (a + 2 * Real.pi) → z p = z q → p ∈ Ioo a b := by
    intro p q hp hq hpq
    have hqJ : q ∈ Icc b (a + 2 * Real.pi) := Ioo_subset_Icc_self hq
    refine ⟨lt_of_le_of_ne hp.1 (fun e => ?_), lt_of_le_of_ne hp.2 (fun e => ?_)⟩
    · have h1 := hanti hqJ haJ hq.2
      rw [hza, e, hpq] at h1
      exact lt_irrefl _ h1
    · have h1 := hanti hbJ hqJ hq.1
      rw [← e, hpq] at h1
      exact lt_irrefl _ h1
  rcases le_or_gt s b with hsb | hsb <;> rcases le_or_gt t b with htb | htb
  · exact absurd (hmono.injOn ⟨hs.1, hsb⟩ ⟨ht.1, htb⟩ hst) hne
  · exact Or.inr ⟨key s t ⟨hs.1, hsb⟩ ⟨htb, ht.2⟩ hst, htb, ht.2⟩
  · exact Or.inl ⟨key t s ⟨ht.1, htb⟩ ⟨hsb, hs.2⟩ hst.symm, hsb, hs.2⟩
  · exact absurd (hanti.injOn ⟨hsb.le, hs.2.le⟩ ⟨htb.le, ht.2.le⟩ hst) hne

end OneBridge

end Knot
