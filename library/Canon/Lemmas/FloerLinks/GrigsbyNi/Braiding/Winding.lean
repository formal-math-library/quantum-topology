/-
Winding numbers of the components beside a line.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.PushMap
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Knot.AnnulusWinding
import Canon.Lemmas.Port.Skein.CircleLift

/-!
# How often the components go round the line

The number of turns of a component about the axis of `A × I` does not change under an annular
isotopy.  For the image of a closed braid under the map about the vertical line with `n'` slots
beyond it a component makes one turn for each of these slots in its cycle, so the image can only
be isotopic to a link with `n` turns in all if `n' = n`.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_increment_eq`: the invariance.
* `FloerLinks.GrigsbyNi.Braiding.slots_eq_and_meet`: the count for a closed braid.
-/

open Braid Braid.ClosedBraid Knot Set Real Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {N n n' l : ℕ}

/-- The real function `θ` is an angle of the plane function `(x, y)`, which does not vanish. -/
def IsAngle (x y θ : ℝ → ℝ) : Prop :=
  Continuous θ ∧ ∀ t, ∃ r > 0, x t = r * cos (θ t) ∧ y t = r * sin (θ t)

/-- The advance of an angle depends only on the plane function. -/
theorem IsAngle.sub_eq {x y θ θ' : ℝ → ℝ} (h : IsAngle x y θ) (h' : IsAngle x y θ') (s t : ℝ) :
    θ t - θ s = θ' t - θ' s := by
  have := Port.eq_of_forall_mem_two_pi_multiples (h.1.sub h'.1) (fun u => ?_) t s
  · simp only [Pi.sub_apply] at this
    linarith
  obtain ⟨r, hr, hx, hy⟩ := h.2 u
  obtain ⟨r', hr', hx', hy'⟩ := h'.2 u
  obtain rfl : r = r' := by
    refine (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 ?_
    linear_combination (r * cos (θ u) + r' * cos (θ' u)) * (hx.symm.trans hx') +
      (r * sin (θ u) + r' * sin (θ' u)) * (hy.symm.trans hy') -
      r ^ 2 * sin_sq_add_cos_sq (θ u) + r' ^ 2 * sin_sq_add_cos_sq (θ' u)
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr.ne' (hx.symm.trans hx'))
    (mul_left_cancel₀ hr.ne' (hy.symm.trans hy'))

/-- A family of closed plane curves off the origin has a continuous family of angles, whose
advance over a period is the same for all curves. -/
theorem exists_family_angle {x y : ℝ × ℝ → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hne : ∀ p, 0 < x p ^ 2 + y p ^ 2)
    (hper : ∀ s t, x (s, t + 2 * π) = x (s, t) ∧ y (s, t + 2 * π) = y (s, t)) :
    ∃ G : ℝ → ℝ → ℝ, (∀ s, IsAngle (fun t => x (s, t)) (fun t => y (s, t)) (G s)) ∧
      ∀ s s', G s (2 * π) - G s 0 = G s' (2 * π) - G s' 0 := by
  set H : C(ℝ × ℝ, ℂ) := ⟨fun p => (x p : ℂ) + y p * Complex.I, by fun_prop⟩ with hH
  have hre : ∀ p, (H p).re = x p := fun p => by simp [hH]
  have him : ∀ p, (H p).im = y p := fun p => by simp [hH]
  have hH0 : ∀ p, H p ≠ 0 := fun p h => by
    have h0 := hne p
    rw [← hre, ← him, h] at h0
    simp at h0
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts H
    (a₀ := ((0 : ℝ), (0 : ℝ))) (e₀ := Complex.log (H (0, 0))) (Complex.exp_log (hH0 _))
    (fun a => by simpa using hH0 a)
  have hF' : ∀ p, Complex.exp (F p) = H p := fun p => congrFun hF p
  have hang : ∀ s, IsAngle (fun t => x (s, t)) (fun t => y (s, t)) (fun t => (F (s, t)).im) :=
    fun s => ⟨Complex.continuous_im.comp (F.continuous.comp (Continuous.prodMk_right s)),
      fun t => ⟨Real.exp (F (s, t)).re, Real.exp_pos _, by
        show x (s, t) = _
        rw [← hre, ← hF', Complex.exp_re], by
        show y (s, t) = _
        rw [← him, ← hF', Complex.exp_im]⟩⟩
  refine ⟨fun s t => (F (s, t)).im, hang, fun s s' => Port.eq_of_forall_mem_two_pi_multiples
    (f := fun s => (F (s, 2 * π)).im - (F (s, 0)).im) ((Complex.continuous_im.comp
      (F.continuous.comp (continuous_id.prodMk continuous_const))).sub
      (Complex.continuous_im.comp (F.continuous.comp (continuous_id.prodMk continuous_const))))
    (fun s => ?_) s s'⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (F (s, 2 * π)) = Complex.exp (F (s, 0)) by
      rw [hF', hF']
      have h := hper s 0
      rw [zero_add] at h
      exact Complex.ext (by rw [hre, hre, h.1]) (by rw [him, him, h.2]))
  exact ⟨k, by rw [hk]; simp⟩

/-- **The turns of corresponding components agree.** -/
theorem exists_increment_eq {K L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (h : K.AnnularIsotopic L) : ∃ σ : Equiv.Perm (Fin l), ∀ i,
      ∀ θ θ' : ℝ → ℝ, IsAngle (fun t => K (σ i) t 0) (fun t => K (σ i) t 1) θ →
        IsAngle (fun t => L i t 0) (fun t => L i t 1) θ' →
        θ (2 * π) - θ 0 = θ' (2 * π) - θ' 0 := by
  obtain ⟨σ, F, hF, h0, h1, hA⟩ := h
  refine ⟨σ, fun i θ θ' hθ hθ' => ?_⟩
  have hc := (Link.contMDiff_prod_iff_contDiff.1 (hF i)).continuous
  obtain ⟨G, hG, hG'⟩ := exists_family_angle (x := fun p => F p.1 i p.2 0)
    (y := fun p => F p.1 i p.2 1) (by fun_prop) (by fun_prop)
    (fun p => by linarith [(hA p.1 i p.2).1.1])
    (fun s t => by simp only [(F s).periodic i t, and_self])
  have hK : IsAngle (fun t => F 0 i t 0) (fun t => F 0 i t 1) θ := by rw [h0]; exact hθ
  have hL : IsAngle (fun t => F 1 i t 0) (fun t => F 1 i t 1) θ' := by rw [h1]; exact hθ'
  rw [hK.sub_eq (hG 0), hL.sub_eq (hG 1)]
  exact hG' 0 1

/-- Where the sine keeps its sign the angle advances as the arc cosine does. -/
theorem sub_eq_of_sign {θ : ℝ → ℝ} (hθ : Continuous θ) {a b : ℝ} (hab : a ≤ b) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hsin : ∀ u ∈ Icc a b, 0 ≤ s * sin (θ u)) :
    θ b - θ a = s * (arccos (cos (θ b)) - arccos (cos (θ a))) := by
  have hval : ∀ u ∈ Icc a b, ∃ k : ℤ, θ u - s * arccos (cos (θ u)) = k * (2 * π) := by
    intro u hu
    have hc := cos_arccos (neg_one_le_cos (θ u)) (cos_le_one (θ u))
    have hsa : sin (arccos (cos (θ u))) = |sin (θ u)| := by
      rw [sin_arccos, ← sin_sq, sqrt_sq_eq_abs]
    refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ ?_ <;> rcases hs with rfl | rfl <;> have h := hsin u hu <;>
      simp only [one_mul, neg_one_mul, cos_neg, sin_neg, hc, hsa, neg_nonneg] at h ⊢
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_neg]
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have := Port.eq_of_forall_mem_two_pi_multiples (X := Icc a b)
    (f := fun u => θ u - s * arccos (cos (θ u)))
    (by fun_prop) (fun u => hval u u.2) ⟨b, right_mem_Icc.2 hab⟩ ⟨a, left_mem_Icc.2 hab⟩
  simp only at this
  linarith

/-- **A turn of a point going round the axis, seen from `(A, 0)`.**  The advance is half a turn
for each of the two ends at which the point is beyond `A`. -/
theorem sub_eq_of_turn {R Ψ : ℝ → ℝ} {A : ℝ} (hR : ∀ θ, 0 < R θ) (hA : 0 < A)
    (hΨ : IsAngle (fun θ => R θ * cos θ - A) (fun θ => R θ * sin θ) Ψ) (j : ℤ) :
    Ψ ((j + 1 : ℤ) * (2 * π)) - Ψ (j * (2 * π)) =
      π * ((if A < R (j * (2 * π)) then 1 else 0) +
        if A < R ((j + 1 : ℤ) * (2 * π)) then 1 else 0) := by
  obtain ⟨hc, hΨ⟩ := hΨ
  have hπ := pi_pos
  have hsign : ∀ θ, (0 ≤ sin θ → 0 ≤ sin (Ψ θ)) ∧ (sin θ ≤ 0 → sin (Ψ θ) ≤ 0) := fun θ => by
    obtain ⟨r, hr, -, hy⟩ := hΨ θ
    exact ⟨fun h => nonneg_of_mul_nonneg_right (hy ▸ mul_nonneg (hR θ).le h) hr,
      fun h => nonpos_of_mul_nonpos_right (hy ▸ mul_nonpos_of_nonneg_of_nonpos (hR θ).le h) hr⟩
  have hcos : ∀ θ, sin θ = 0 → arccos (cos (Ψ θ)) = if 0 < R θ * cos θ - A then 0 else π := by
    intro θ h
    obtain ⟨r, hr, hx, hy⟩ := hΨ θ
    simp only [h, mul_zero] at hy
    have hs := (mul_eq_zero.1 hy.symm).resolve_left hr.ne'
    rcases sin_eq_zero_iff_cos_eq.1 hs with h' | h' <;> rw [h'] at hx ⊢ <;> simp only at hx
    · rw [if_pos (by linarith), arccos_one]
    · rw [if_neg (by linarith), arccos_neg_one]
  set s₀ := (j : ℝ) * (2 * π) with hs₀
  have e1 : ((j + 1 : ℤ) : ℝ) * (2 * π) = s₀ + 2 * π := by push_cast; ring
  rw [e1]
  have hsin0 : sin s₀ = 0 := sin_eq_zero_iff.2 ⟨2 * j, by push_cast; ring⟩
  have hcos0 : cos s₀ = 1 := cos_int_mul_two_pi j
  have hnn : ∀ u ∈ Icc s₀ (s₀ + π), 0 ≤ sin u := fun u hu => by
    rw [← sin_sub_int_mul_two_pi u j]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2])
  have hnp : ∀ u ∈ Icc (s₀ + π) (s₀ + 2 * π), sin u ≤ 0 := fun u hu => by
    rw [← sin_sub_int_mul_two_pi u (j + 1), e1]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hu.2]) (by linarith [hu.1])
  have h1 := sub_eq_of_sign hc (show s₀ ≤ s₀ + π by linarith) (Or.inl rfl) fun u hu => by
    rw [one_mul]
    exact (hsign u).1 (hnn u hu)
  have h2 := sub_eq_of_sign hc (show s₀ + π ≤ s₀ + 2 * π by linarith) (Or.inr rfl) fun u hu => by
    linarith [(hsign u).2 (hnp u hu)]
  rw [hcos s₀ hsin0, hcos (s₀ + π) (by rw [sin_add_pi, hsin0, neg_zero]), cos_add_pi,
    hcos0] at h1
  rw [hcos (s₀ + π) (by rw [sin_add_pi, hsin0, neg_zero]), cos_add_pi, hcos0,
    hcos (s₀ + 2 * π) (by rw [sin_add_two_pi, hsin0]), cos_add_two_pi, hcos0] at h2
  rw [if_neg (show ¬ 0 < R (s₀ + π) * -1 - A by linarith [hR (s₀ + π)])] at h1 h2
  simp only [mul_one, sub_pos] at h1 h2
  rw [show Ψ (s₀ + 2 * π) - Ψ s₀ = (Ψ (s₀ + π) - Ψ s₀) + (Ψ (s₀ + 2 * π) - Ψ (s₀ + π)) by ring,
    h1, h2]
  split_ifs <;> ring

/-- Summing over the cycles through base slots that meet every cycle once is summing over the
slots. -/
theorem sum_sum_iterate (ρ : Equiv.Perm (Fin N)) (f : Fin l → Fin N)
    (hf : ∀ k, ∃! c, ρ.SameCycle (f c) k) (g : Fin N → ℕ) :
    ∑ c, ∑ j ∈ Finset.range (minimalPeriod ρ (f c)), g ((⇑ρ)^[j] (f c)) = ∑ k, g k := by
  classical
  have hsame : ∀ (c : Fin l) (j : ℕ), ρ.SameCycle (f c) ((⇑ρ)^[j] (f c)) := fun c j =>
    ⟨j, by rw [zpow_natCast, ← Equiv.Perm.coe_pow]⟩
  choose cls hcls huniq using hf
  rw [← Finset.sum_fiberwise Finset.univ cls g]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_nbij (fun j => (⇑ρ)^[j] (f c)) (fun j _ => ?_) (fun i hi j hj h => ?_)
    (fun k hk => ?_) fun j _ => rfl
  · simpa using (huniq _ c (hsame c j)).symm
  · exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  · obtain rfl : cls k = c := by simpa using hk
    obtain ⟨j, -, hj⟩ := (hcls k).exists_pow_eq'
    refine ⟨j % minimalPeriod ρ (f (cls k)),
      by simpa using Nat.mod_lt _ (Braid.ClosedBraid.minimalPeriod_pos ρ _), ?_⟩
    show (⇑ρ)^[_] _ = k
    rw [iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
    exact hj

/-- **The slots beyond the line.**  If the image of a closed braid under the map about the line
with `n'` slots beyond it is annularly isotopic to a link whose components make `d i ≥ 1` turns,
`n` in all, then `n' = n` and every cycle has such a slot. -/
theorem slots_eq_and_meet {w : List (Fin (N - 1) × Bool)} {f : Fin l → Fin N}
    {C K L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hn' : n' ≤ N)
    (hC : IsClosedBraidFrom w f C)
    (hK : ∀ i t, K i t = pushMap ((N : ℝ) - n' + 1 / 2) 0 (C i t)) (hiso : K.AnnularIsotopic L)
    {d : Fin l → ℕ} (hd : ∀ i, 0 < d i) {θ : Fin l → ℝ → ℝ}
    (hθ : ∀ i, IsAngle (fun t => L i t 0) (fun t => L i t 1) (θ i))
    (hθd : ∀ i, θ i (2 * π) - θ i 0 = d i * (2 * π)) (hsum : ∑ i, d i = n) :
    n' = n ∧ ∀ c, ∃ k : Fin N, (k : ℕ) < n' ∧ (strandPerm w).SameCycle (f c) k := by
  classical
  obtain ⟨σ, hσ⟩ := exists_increment_eq hiso
  set A := (N : ℝ) - n' + 1 / 2 with hAdef
  have hA : 0 < A := by
    have : (n' : ℝ) ≤ N := by exact_mod_cast hn'
    linarith
  have hR : ∀ k θ, 0 < (strandPos w k θ).1 := fun k θ =>
    lt_of_lt_of_le one_pos (one_le_strandPos_fst w k θ)
  set cnt : Fin l → ℕ := fun c => ∑ j ∈ Finset.range (minimalPeriod (strandPerm w) (f c)),
    if ((⇑(strandPerm w))^[j] (f c) : ℕ) < n' then 1 else 0 with hcnt
  have hbeyond : ∀ (c : Fin l) (j : ℕ), A < (strandPos w (f c) ((j : ℤ) * (2 * π))).1 ↔
      ((⇑(strandPerm w))^[j] (f c) : ℕ) < n' := fun c j => by
    have h := (isConfLoop_strandPos w).shift_r_int (j : ℤ) (f c) 0
    rw [zero_add] at h
    rw [h, zpow_natCast, Equiv.Perm.coe_pow]
    simp only [strandPos, strand_zero, pagePos_natCast, zero_div, Int.floor_zero, zpow_zero,
      Int.fract_zero, mul_zero, Equiv.Perm.one_apply, hAdef]
    constructor
    · intro h
      have : (((⇑(strandPerm w))^[j] (f c) : ℕ) : ℝ) < n' := by linarith
      exact_mod_cast this
    · intro h
      have : (((⇑(strandPerm w))^[j] (f c) : ℕ) : ℝ) + 1 ≤ n' := by exact_mod_cast h
      linarith
  -- the turns of a component of the image
  have key : ∀ i, (cnt (σ i) : ℝ) = d i := by
    intro i
    set c := σ i
    set p := minimalPeriod (strandPerm w) (f c) with hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Braid.ClosedBraid.minimalPeriod_pos _ _)
    have hKm : ∀ t, 0 < K c t 0 ^ 2 + K c t 1 ^ 2 := fun t => by
      obtain ⟨τ, F, -, h0, -, hA'⟩ := hiso
      have := (hA' 0 (τ.symm c) t).1.1
      simp only [h0, Link.reindex, Link.sublink] at this
      simp at this
      linarith
    obtain ⟨G, hG, -⟩ := exists_family_angle (x := fun q => K c q.2 0) (y := fun q => K c q.2 1)
      (by have := (K.contDiff c).continuous; fun_prop)
      (by have := (K.contDiff c).continuous; fun_prop) (fun q => hKm q.2)
      (fun s t => by simp only [K.periodic c t, and_self])
    obtain ⟨hGc, hGr⟩ := hG 0
    have hΨ : IsAngle (fun u => (strandPos w (f c) u).1 * cos u - A)
        (fun u => (strandPos w (f c) u).1 * sin u) (fun u => G 0 (u / p)) := by
      refine ⟨hGc.comp (continuous_id.div_const _), fun u => ?_⟩
      obtain ⟨r, hr, hx, hy⟩ := hGr (u / p)
      simp only [hK, hC.2] at hx hy
      rw [← hp, mul_div_cancel₀ _ hp0.ne'] at hx hy
      have hoff : cyl (strandPos w (f c) u) u ∉ obstacle A 0 := by
        intro hmem
        have hbend := hKm (u / p)
        rw [hK, hC.2, ← hp, mul_div_cancel₀ _ hp0.ne', pushMap_zero] at hbend
        have h0 := hmem.2
        rw [zero_mul, sub_eq_zero] at h0
        simp [squash, hmem.1, h0] at hbend
      obtain ⟨k, hk, e0, e1⟩ := exists_pushMap_zero_eq hoff
      rw [e0] at hx
      rw [e1] at hy
      refine ⟨r / k, div_pos hr hk, ?_, ?_⟩ <;> rw [div_mul_eq_mul_div, eq_div_iff hk.ne']
      · simpa [cyl, mul_comm] using hx
      · simpa [cyl, mul_comm] using hy
    have htot := hσ i (G 0) (θ i) ⟨hGc, hGr⟩ (hθ i)
    rw [hθd i] at htot
    set b : ℕ → ℝ := fun j => if ((⇑(strandPerm w))^[j] (f c) : ℕ) < n' then 1 else 0 with hb
    have hstep : ∀ j : ℕ, G 0 (((j + 1 : ℕ) : ℤ) * (2 * π) / p) - G 0 ((j : ℤ) * (2 * π) / p) =
        π * (b j + b (j + 1)) := fun j => by
      have h := sub_eq_of_turn (fun θ => hR (f c) θ) hA hΨ (j : ℤ)
      simp only [hbeyond, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl] at h
      exact h
    have htel : G 0 (2 * π) - G 0 0 = π * ∑ j ∈ Finset.range p, (b j + b (j + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl (fun j _ => hstep j),
        Finset.sum_range_sub (fun j : ℕ => G 0 (((j : ℤ) : ℝ) * (2 * π) / p))]
      push_cast
      rw [zero_mul, zero_div, mul_div_cancel_left₀ _ hp0.ne']
    have hbp : b p = b 0 :=
      congrArg (fun k : Fin N => if (k : ℕ) < n' then (1 : ℝ) else 0)
        (iterate_minimalPeriod (f := ⇑(strandPerm w)) (x := f c))
    rw [Finset.sum_add_distrib] at htel
    have hshift : ∑ j ∈ Finset.range p, b (j + 1) = ∑ j ∈ Finset.range p, b j := by
      have h1 := Finset.sum_range_succ' b p
      have h2 := Finset.sum_range_succ b p
      linarith
    have hb' : (cnt c : ℝ) = ∑ j ∈ Finset.range p, b j := by simp [hcnt, hb, hp]
    rw [hshift, htot, ← hb'] at htel
    exact mul_right_cancel₀ two_pi_pos.ne' (by linarith)
  have key' : ∀ i, cnt (σ i) = d i := fun i => by exact_mod_cast key i
  refine ⟨?_, fun c => ?_⟩
  · have h1 := sum_sum_iterate (strandPerm w) f hC.1 fun k => if (k : ℕ) < n' then 1 else 0
    have h2 : ∑ c, cnt c = n := by
      rw [← Equiv.sum_comp σ, ← hsum]
      exact Finset.sum_congr rfl fun i _ => key' i
    rw [← h2, hcnt, h1, Finset.sum_boole]
    simp [Fin.card_filter_val_lt, hn']
  · have hpos : 0 < cnt c := by
      have := key' (σ.symm c)
      rw [Equiv.apply_symm_apply] at this
      exact this ▸ hd _
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    refine ⟨(⇑(strandPerm w))^[j] (f c), by_contra fun h => hj (if_neg h), (j : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow]

end FloerLinks.GrigsbyNi.Braiding

end
