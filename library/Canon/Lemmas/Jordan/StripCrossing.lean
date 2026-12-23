/-
A path along a strip meets a connected set that reaches both of its edges.
-/
import Canon.Lemmas.Jordan.Eilenberg
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Crossings in a strip

Two paths in the plane, one from left to right of the other strictly between its bottom and its
top, meet: their difference would be a map of the square to the punctured plane that turns once
around along the edge.  So a compact connected set that reaches both edges of a horizontal strip
separates the left of the strip from its right.

Route: the turn is read off a continuous logarithm of the difference, side by side.

## Main results

* `Jordan.exists_eq_of_crossing`: crossing paths meet.
* `Jordan.inter_nonempty_of_crossing`: a compact connected set across the strip meets each path
  along it.
-/

open Set Function Metric
open scoped Real

namespace Jordan

/-- A continuous angle that never is `c + n * π` stays in one half turn between two such values,
and on it the sign of the sine after `c` is the parity of the half turn. -/
private theorem exists_halfTurn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {c : ℝ} {ε : ℝ}
    (hε : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ε * Real.sin (f t - c)) :
    ∃ n : ℤ, 0 < ε * (-1 : ℝ) ^ n ∧
      ∀ t ∈ Icc (0 : ℝ) 1, c + n * π < f t ∧ f t < c + (n + 1) * π := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set n := ⌊(f 0 - c) / π⌋
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, f t ≠ c + m * π := fun t ht m h => by
    have := hε t ht
    simp [h] at this
  have h1 := Int.floor_le ((f 0 - c) / π)
  have h2 := Int.lt_floor_add_one ((f 0 - c) / π)
  rw [le_div_iff₀ Real.pi_pos] at h1
  rw [div_lt_iff₀ Real.pi_pos] at h2
  have hlo : c + n * π < f 0 :=
    lt_of_le_of_ne (by linarith) fun h => hne 0 h0 n h.symm
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, c + n * π < f t ∧ f t < c + (n + 1) * π := fun t ht => by
    have hsub : uIcc 0 t ⊆ Icc 0 1 := uIcc_subset_Icc h0 ht
    have hiv := intermediate_value_uIcc (hf.mono hsub)
    constructor <;> by_contra! hc
    · obtain ⟨u, hu, hfu⟩ := hiv (Icc_subset_uIcc' ⟨hc, hlo.le⟩)
      exact hne u (hsub hu) n hfu
    · obtain ⟨u, hu, hfu⟩ :=
        hiv (Icc_subset_uIcc ⟨by linarith, hc⟩ : c + (n + 1) * π ∈ uIcc (f 0) (f t))
      exact hne u (hsub hu) (n + 1) (by push_cast; exact hfu)
  refine ⟨n, ?_, hin⟩
  have hs := hε 0 h0
  rw [show f 0 - c = (f 0 - c - n * π) + n * π by ring, Real.sin_add_int_mul_pi, ← mul_assoc] at hs
  obtain ⟨hl, hu⟩ := hin 0 h0
  exact pos_of_mul_pos_left hs
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith)).le

/-- **Crossing paths meet.**  A path `γ` that starts left and ends right of a path `κ`, which
starts below and ends above all of `γ`, meets it. -/
theorem exists_eq_of_crossing {γ κ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hκ : ContinuousOn κ (Icc 0 1)) (hl : ∀ t ∈ Icc (0 : ℝ) 1, (γ 0).re < (κ t).re)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, (κ t).re < (γ 1).re)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, (κ 0).im < (γ s).im)
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).im < (κ 1).im) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = κ t := by
  by_contra! hne
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set F : ℝ × ℝ → ℂ := fun q => γ q.1 - κ q.2
  have hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) :=
    (hγ.comp continuousOn_fst fun q hq => hq.1).sub (hκ.comp continuousOn_snd fun q hq => hq.2)
  obtain ⟨L, hL, hexp⟩ := ContinuousLog.hasLogOn_of_isCompact_convex
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 1).prod (convex_Icc 0 1)) hF
    fun q hq => sub_ne_zero.2 (hne _ hq.1 _ hq.2)
  set A : ℝ × ℝ → ℝ := fun q => (L q).im
  have hA : ContinuousOn A (Icc 0 1 ×ˢ Icc 0 1) := Complex.continuous_im.comp_continuousOn hL
  -- the signs of cosine and sine of the angle are those of the difference
  have hre : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (F q).re = Real.exp (L q).re * Real.cos (A q) := fun q hq => by
    rw [hexp q hq, Complex.exp_re]
  have him : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (F q).im = Real.exp (L q).re * Real.sin (A q) := fun q hq => by
    rw [hexp q hq, Complex.exp_im]
  have h00 : ∀ (a : ℝ → ℝ × ℝ), Continuous a →
      (∀ u ∈ Icc (0 : ℝ) 1, a u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
      ContinuousOn (fun u => A (a u)) (Icc 0 1) := fun a ha hmem =>
    hA.comp ha.continuousOn hmem
  -- along each side the angle stays in a half turn, of known parity
  obtain ⟨a, ha, hal⟩ := exists_halfTurn (c := π / 2) (ε := 1)
    (h00 (fun u => (0, u)) (by fun_prop) fun u hu => ⟨h01, hu⟩) fun u hu => by
      have := hre (0, u) ⟨h01, hu⟩
      have hneg : (F (0, u)).re < 0 := by simpa [F] using hl u hu
      rw [Real.sin_sub_pi_div_two, one_mul]
      nlinarith [Real.exp_pos (L (0, u)).re]
  obtain ⟨c, hc, hcl⟩ := exists_halfTurn (c := π / 2) (ε := -1)
    (h00 (fun u => (1, u)) (by fun_prop) fun u hu => ⟨h11, hu⟩) fun u hu => by
      have := hre (1, u) ⟨h11, hu⟩
      have hpos : 0 < (F (1, u)).re := by simpa [F] using hr u hu
      rw [Real.sin_sub_pi_div_two, neg_one_mul, neg_neg]
      nlinarith [Real.exp_pos (L (1, u)).re]
  obtain ⟨b, hb', hbl⟩ := exists_halfTurn (c := 0) (ε := 1)
    (h00 (fun u => (u, 0)) (by fun_prop) fun u hu => ⟨hu, h01⟩) fun u hu => by
      have := him (u, 0) ⟨hu, h01⟩
      have hpos : 0 < (F (u, 0)).im := by simpa [F] using hb u hu
      rw [sub_zero, one_mul]
      nlinarith [Real.exp_pos (L (u, 0)).re]
  obtain ⟨d, hd, hdl⟩ := exists_halfTurn (c := 0) (ε := -1)
    (h00 (fun u => (u, 1)) (by fun_prop) fun u hu => ⟨hu, h11⟩) fun u hu => by
      have := him (u, 1) ⟨hu, h11⟩
      have hneg : (F (u, 1)).im < 0 := by simpa [F] using ht u hu
      rw [sub_zero, neg_one_mul]
      nlinarith [Real.exp_pos (L (u, 1)).re]
  -- neighbouring half turns overlap, so the four parities cannot be met
  have hev : ∀ {m : ℤ}, 0 < (1 : ℝ) * (-1) ^ m → Even m := fun {m} h => by
    by_contra hm
    rw [(Int.not_even_iff_odd.1 hm).neg_one_zpow] at h
    linarith
  have hodd : ∀ {m : ℤ}, 0 < (-1 : ℝ) * (-1) ^ m → Odd m := fun {m} h => by
    by_contra hm
    rw [(Int.not_odd_iff_even.1 hm).neg_one_zpow] at h
    linarith
  obtain ⟨a', rfl⟩ := hev ha
  obtain ⟨b', rfl⟩ := hev hb'
  obtain ⟨c', rfl⟩ := hodd hc
  obtain ⟨d', rfl⟩ := hodd hd
  have hover : ∀ {x : ℝ} {m k : ℤ}, π / 2 + m * π < x → x < π / 2 + (m + 1) * π →
      0 + k * π < x → x < 0 + (k + 1) * π → m ≤ k ∧ k ≤ m + 1 := fun {x m k} h1 h2 h3 h4 => by
    have e1 : (m : ℝ) < k + 1 := by nlinarith [Real.pi_pos]
    have e2 : (k : ℝ) < m + 2 := by nlinarith [Real.pi_pos]
    norm_cast at e1 e2
    omega
  have := hover (hal 0 h01).1 (hal 0 h01).2 (hbl 0 h01).1 (hbl 0 h01).2
  have := hover (hal 1 h11).1 (hal 1 h11).2 (hdl 0 h01).1 (hdl 0 h01).2
  have := hover (hcl 0 h01).1 (hcl 0 h01).2 (hbl 1 h11).1 (hbl 1 h11).2
  have := hover (hcl 1 h11).1 (hcl 1 h11).2 (hdl 1 h11).1 (hdl 1 h11).2
  omega

/-- **A connected set across a strip separates its ends.**  A compact connected set that reaches
both edges of a strip meets every path inside the strip from its left to its right. -/
theorem inter_nonempty_of_crossing {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {b t : ℝ} {p q : ℂ} (hp : p ∈ K) (hpb : p.im = b)
    (hq : q ∈ K) (hqt : q.im = t) (hstrip : ∀ s ∈ Icc (0 : ℝ) 1, b ≤ (γ s).im ∧ (γ s).im ≤ t)
    (hl : ∀ z ∈ K, (γ 0).re < z.re) (hr : ∀ z ∈ K, z.re < (γ 1).re) :
    (γ '' Icc 0 1 ∩ K).Nonempty := by
  by_contra he
  have hI : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hγ
  have hU : IsOpen ((γ '' Icc (0 : ℝ) 1)ᶜ ∩ {z | (γ 0).re < z.re ∧ z.re < (γ 1).re}) :=
    hI.isClosed.isOpen_compl.inter ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU fun z hz =>
    ⟨fun h => he ⟨z, h, hz⟩, hl z hz, hr z hz⟩
  set V := thickening δ K
  have hball : ∀ z ∈ K, ball z δ ⊆ V := fun z hz => ball_subset_thickening hz δ
  have hV : IsPreconnected V := isPreconnected_of_forall p fun y hy => by
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hy
    refine ⟨K ∪ ball z δ, union_subset (self_subset_thickening hδ K) (hball z hz), .inl hp,
      .inr (mem_ball.2 hyz), ?_⟩
    exact hKc.union z hz (mem_ball_self hδ) (convex_ball z δ).isPreconnected
  have hVc : IsConnected V := ⟨⟨p, self_subset_thickening hδ K hp⟩, hV⟩
  obtain ⟨κ, hκ⟩ := ((IsOpen.isConnected_iff_isPathConnected isOpen_thickening).1 hVc).joinedIn
    (p - (δ / 2 : ℝ) * Complex.I) (hball p hp (by simp [abs_of_pos hδ, hδ]))
    (q + (δ / 2 : ℝ) * Complex.I) (hball q hq (by simp [abs_of_pos hδ, hδ]))
  have hκU : ∀ u, κ u ∈ (γ '' Icc (0 : ℝ) 1)ᶜ ∩ {z | (γ 0).re < z.re ∧ z.re < (γ 1).re} :=
    fun u => hδU (thickening_subset_cthickening δ K (hκ u))
  obtain ⟨s, hs, u, hu, hsu⟩ := exists_eq_of_crossing (κ := κ.extend) hγ
    κ.continuous_extend.continuousOn
    (fun u hu => by rw [κ.extend_apply hu]; exact (hκU _).2.1)
    (fun u hu => by rw [κ.extend_apply hu]; exact (hκU _).2.2)
    (fun s hs => by
      rw [κ.extend_zero]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, hpb, mul_one, zero_mul, add_zero]
      linarith [(hstrip s hs).1])
    (fun s hs => by
      rw [κ.extend_one]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, hqt, mul_one, zero_mul, add_zero]
      linarith [(hstrip s hs).2])
  exact (hκU ⟨u, hu⟩).1 ⟨s, hs, hsu.trans (κ.extend_apply hu)⟩

end Jordan
