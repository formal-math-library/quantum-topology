/-
Straight motions of closed curves are followed by homeomorphisms.
-/
import Canon.Lemmas.Knot.NearPath
import Canon.Lemmas.FurtherProofs.HaydenSundberg.LipschitzFamily
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Straight motions and homeomorphisms

Two families of closed curves which advance near every parameter in a common direction, and whose
straight motion never meets itself, are carried to each other by a homeomorphism of space.

## Main results

* `FurtherProofs.HaydenSundberg.exists_homeomorph_of_segment`
-/

open Function Set Knot
open scoped ContDiff InnerProductSpace

namespace FurtherProofs.HaydenSundberg

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Two closed curves that advance in a common direction on every interval of a fixed length advance
at one rate in common directions of norm at most one on every interval of half the length. -/
theorem exists_uniform_monoRate {p q : ℝ → F} (hp : Periodic p (2 * Real.pi))
    (hq : Periodic q (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ s, ∃ w m, 0 < m ∧ MonoRate p w m s (s + δ) ∧ MonoRate q w m s (s + δ)) :
    ∃ m, 0 < m ∧ ∀ s, ∃ w, ‖w‖ ≤ 1 ∧ MonoRate p w m s (s + δ / 2) ∧
      MonoRate q w m s (s + δ / 2) := by
  choose w m hm h h' using hloc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / (δ / 2))
  have hw : ∀ s, 0 < ‖w s‖ := fun s => by
    refine norm_pos_iff.2 fun h0 => ?_
    have := h s s (s + δ) le_rfl (by linarith) le_rfl
    rw [h0, inner_zero_right] at this
    nlinarith [mul_pos (hm s) hδ]
  obtain ⟨c, hc, hcle⟩ := exists_pos_forall_le_of_finite
    (fun k : Fin N => m (k * (δ / 2)) / ‖w (k * (δ / 2))‖) fun k => div_pos (hm _) (hw _)
  refine ⟨c, hc, fun s => ?_⟩
  -- the place in the period
  obtain ⟨k, hk0, hk1⟩ : ∃ k : ℤ,
      0 ≤ s - k * (2 * Real.pi) ∧ s - k * (2 * Real.pi) < 2 * Real.pi := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    rw [zero_add, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at this
    exact ⟨_, this⟩
  set x := s - k * (2 * Real.pi) with hx
  have hδ2 := half_pos hδ
  obtain ⟨j, hj0, hj1⟩ : ∃ j : ℕ, j * (δ / 2) ≤ x ∧ x < j * (δ / 2) + δ / 2 := by
    refine ⟨⌊x / (δ / 2)⌋₊, (le_div_iff₀ hδ2).1 (Nat.floor_le (by positivity)), ?_⟩
    have := (div_lt_iff₀ hδ2).1 (Nat.lt_floor_add_one (x / (δ / 2)))
    linarith
  have hjN : j < N := by
    have h1 : (j : ℝ) < N := ((le_div_iff₀ hδ2).2 (hj0.trans hk1.le)).trans_lt hN
    exact_mod_cast h1
  have hcj := (le_div_iff₀ (hw _)).1 (hcle ⟨j, hjN⟩)
  have key : ∀ r : ℝ → F, Periodic r (2 * Real.pi) →
      MonoRate r (w (j * (δ / 2))) (m (j * (δ / 2))) (j * (δ / 2)) (j * (δ / 2) + δ) →
      MonoRate r (‖w (j * (δ / 2))‖⁻¹ • w (j * (δ / 2))) c s (s + δ / 2) := by
    intro r hr h a b ha hab hb
    have h1 := h (a - k * (2 * Real.pi)) (b - k * (2 * Real.pi)) (by linarith) (by linarith)
      (by linarith)
    rw [hr.sub_int_mul_eq, hr.sub_int_mul_eq, sub_sub_sub_cancel_right] at h1
    rw [real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ (hw _), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hcj (sub_nonneg.2 hab)).trans h1
  refine ⟨_, ?_, key p hp (h _), key q hq (h' _)⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hw _).ne']

/-- A smooth curve whose velocity has positive components along a direction on a closed interval
advances there at a positive rate. -/
theorem exists_monoRate_of_deriv_pos {g : ℝ → F} (hg : ContDiff ℝ ∞ g) {w : F} {lo hi : ℝ}
    (h : ∀ x ∈ Icc lo hi, 0 < ⟪deriv g x, w⟫_ℝ) : ∃ m, 0 < m ∧ MonoRate g w m lo hi := by
  have hd : ∀ x, HasDerivAt (fun x => ⟪g x, w⟫_ℝ) ⟪deriv g x, w⟫_ℝ x := fun x => by
    simpa using (hg.differentiable (by simp) x).hasDerivAt.inner ℝ (hasDerivAt_const x w)
  obtain ⟨m, hm, hle⟩ : ∃ m, 0 < m ∧ ∀ x ∈ Icc lo hi, m ≤ ⟪deriv g x, w⟫_ℝ := by
    rcases (Icc lo hi).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
    · have hc : Continuous fun x => ⟪deriv g x, w⟫_ℝ :=
        (hg.continuous_deriv (by simp)).inner continuous_const
      obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn h0 hc.continuousOn
      exact ⟨_, h x hx, hmin⟩
  refine ⟨m, hm, fun a b ha hab hb => ?_⟩
  rw [inner_sub_left]
  refine (convex_Icc lo hi).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) a
    ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩ hab
  rw [(hd x).deriv]
  exact hle x (interior_subset hx)

/-- A smooth closed curve has bounded speed. -/
theorem exists_norm_sub_le_of_periodic {g : ℝ → F} (hg : ContDiff ℝ ∞ g)
    (hper : Periodic g (2 * Real.pi)) : ∃ C, 0 ≤ C ∧ ∀ s t, ‖g t - g s‖ ≤ C * |t - s| := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * Real.pi))
    (hg.continuous_deriv (by simp)).continuousOn
  have hC' : ∀ t, ‖deriv g t‖ ≤ C := fun t => by
    have h1 : Periodic (deriv g) (2 * Real.pi) := fun x => by
      rw [← deriv_comp_add_const, funext hper]
    rw [← periodic_toIcoMod h1 t]
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at this
    exact hC _ (Ico_subset_Icc_self this)
  refine ⟨C, (norm_nonneg _).trans (hC' 0), fun s t => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hg.differentiable (by simp) x) (fun x _ => hC' x) (mem_univ s) (mem_univ t)

variable {n : ℕ} {p q : Fin n → ℝ → F} {δ : ℝ}

/-- The stages of a straight motion between curves with common directions advance at a uniform
rate. -/
theorem exists_rate_of_segment (hδ : 0 < δ) (hp : ∀ i, Periodic (p i) (2 * Real.pi))
    (hq : ∀ i, Periodic (q i) (2 * Real.pi))
    (hdir : ∀ i s, ∃ w μ, 0 < μ ∧ MonoRate (p i) w μ (s - δ) (s + δ) ∧
      MonoRate (q i) w μ (s - δ) (s + δ)) :
    ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |s - t| ≤ δ / 2 →
      c * |s - t| ≤ ‖(1 - u) • p i s + u • q i s - ((1 - u) • p i t + u • q i t)‖ := by
  choose m hm h using fun i => exists_uniform_monoRate (hp i) (hq i) hδ fun s => by
    obtain ⟨w, μ, hμ, h₁, h₂⟩ := hdir i s
    exact ⟨w, μ, hμ, h₁.mono (by linarith) le_rfl, h₂.mono (by linarith) le_rfl⟩
  obtain ⟨c, hc, hcle⟩ := exists_pos_forall_le_of_finite m hm
  refine ⟨c, hc, fun u hu i s t hst => ?_⟩
  wlog hts : t ≤ s generalizing s t
  · rw [abs_sub_comm, norm_sub_rev]
    exact this t s (by rwa [abs_sub_comm]) (le_of_not_ge hts)
  rw [abs_of_nonneg (sub_nonneg.2 hts)] at hst ⊢
  obtain ⟨w, hw, h₁, h₂⟩ := h i t
  have e : ⟪(1 - u) • p i s + u • q i s - ((1 - u) • p i t + u • q i t), w⟫_ℝ =
      (1 - u) * ⟪p i s - p i t, w⟫_ℝ + u * ⟪q i s - q i t, w⟫_ℝ := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    congr 1
    module
  calc c * (s - t) ≤ m i * (s - t) := mul_le_mul_of_nonneg_right (hcle i) (sub_nonneg.2 hts)
    _ ≤ ⟪(1 - u) • p i s + u • q i s - ((1 - u) • p i t + u • q i t), w⟫_ℝ := by
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (h₁ t s le_rfl hts (by linarith)) (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left (h₂ t s le_rfl hts (by linarith)) hu.1]
    _ ≤ _ := (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hw)

/-- **Straight motions are followed by homeomorphisms.**  Let the stages of the straight motion
between two families of closed curves be embedded, and let both families advance in a common
direction near every parameter.  Then a homeomorphism carries one family to the other, and it fixes
a set from which the moving points stay away. -/
theorem exists_homeomorph_of_segment [FiniteDimensional ℝ F] {K r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hpc : ∀ i, Continuous (p i)) (hqc : ∀ i, Continuous (q i))
    (hp : ∀ i, Periodic (p i) (2 * Real.pi))
    (hq : ∀ i, Periodic (q i) (2 * Real.pi))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - u) • p i s + u • q i s = (1 - u) • p j t + u • q j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hdir : ∀ i s, ∃ w μ, 0 < μ ∧ MonoRate (p i) w μ (s - δ) (s + δ) ∧
      MonoRate (q i) w μ (s - δ) (s + δ))
    (hK : ∀ i s t, |s - t| ≤ δ → ‖q i s - p i s - (q i t - p i t)‖ ≤ K * |s - t|)
    {Q : Set F} (hQ : ∀ i s, p i s = q i s ∨ ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Q,
      r ≤ ‖(1 - u) • p i s + u • q i s - x‖) :
    ∃ H : F ≃ₜ F, (∀ i s, H (p i s) = q i s) ∧ ∀ x ∈ Q, H x = x := by
  obtain ⟨c, hc, hloc⟩ := exists_rate_of_segment hδ hp hq hdir
  obtain ⟨c₁, hc₁, hfar⟩ := exists_farSep (K := Icc (0 : ℝ) 1)
    (fun a i s => (1 - (a : ℝ)) • p i s + (a : ℝ) • q i s)
    (fun i => by
      have h1 := hpc i
      have h2 := hqc i
      fun_prop)
    (fun a i s => by
      change (1 - (a : ℝ)) • p i (s + 2 * Real.pi) + (a : ℝ) • q i (s + 2 * Real.pi) = _
      rw [hp i s, hq i s])
    (fun a => hinj a a.2) (half_pos hδ)
  -- a bound for the displacements
  obtain ⟨B, hB⟩ : ∃ B, ∀ i s, ‖q i s - p i s‖ ≤ B := by
    have h : ∀ i, ∃ B, ∀ s, ‖q i s - p i s‖ ≤ B := fun i => by
      have h1 : Periodic (fun s => q i s - p i s) (2 * Real.pi) := (hq i).sub (hp i)
      obtain ⟨B, hB⟩ := (h1.isBounded_of_continuous Real.two_pi_pos.ne'
        ((hqc i).sub (hpc i))).exists_norm_le
      exact ⟨B, fun s => hB _ (mem_range_self s)⟩
    choose B hB using h
    obtain ⟨M, hM⟩ := (Set.finite_range B).bddAbove
    exact ⟨M, fun i s => (hB i s).trans (hM (mem_range_self i))⟩
  obtain ⟨C, hC0, hCB, hCK, hCc⟩ : ∃ C : ℝ, 0 ≤ C ∧ B ≤ C ∧ K / c ≤ C ∧ 2 * B / c₁ ≤ C :=
    ⟨max (max 0 B) (max (K / c) (2 * B / c₁)), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  let f : ℝ → Fin n × ℝ → F := fun u x => (1 - u) • p x.1 x.2 + u • q x.1 x.2
  have hd : ∀ u v x, f v x - f u x = (v - u) • (q x.1 x.2 - p x.1 x.2) := fun u v x => by
    change (1 - v) • p x.1 x.2 + v • q x.1 x.2 - ((1 - u) • p x.1 x.2 + u • q x.1 x.2) = _
    module
  suffices h : ∃ H : F ≃ₜ F, (∀ x, H (f 0 x) = f 1 x) ∧ ∀ x ∈ Q, H x = x by
    obtain ⟨H, hH, hHQ⟩ := h
    refine ⟨H, fun i s => ?_, hHQ⟩
    simpa [f] using hH (i, s)
  refine exists_homeomorph_of_family (C := C) hr (fun u hu v _ x y => ?_) (fun u _ v _ x => ?_)
    fun x => ?_
  · rw [hd, hd, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm C, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    obtain ⟨i, s⟩ := x
    obtain ⟨j, t⟩ := y
    by_cases h : i ≠ j ∨ ∀ k : ℤ, δ / 2 ≤ |s - t - k * (2 * Real.pi)|
    · have h1 : c₁ ≤ ‖f u (i, s) - f u (j, t)‖ := hfar ⟨u, hu⟩ i j s t h
      calc ‖q i s - p i s - (q j t - p j t)‖ ≤ ‖q i s - p i s‖ + ‖q j t - p j t‖ := norm_sub_le _ _
        _ ≤ 2 * B := by linarith [hB i s, hB j t]
        _ = 2 * B / c₁ * c₁ := by field_simp
        _ ≤ C * ‖f u (i, s) - f u (j, t)‖ := mul_le_mul hCc h1 hc₁.le hC0
    · push Not at h
      obtain ⟨rfl, k, hk⟩ := h
      have hk' : s - t - k * (2 * Real.pi) = s - k * (2 * Real.pi) - t := by ring
      rw [hk'] at hk
      have h1 := hloc u hu i _ _ hk.le
      have h2 := hK i _ _ (hk.le.trans (half_le_self hδ.le))
      rw [(hp i).sub_int_mul_eq, (hq i).sub_int_mul_eq] at h1 h2
      refine h2.trans ?_
      calc K * |s - k * (2 * Real.pi) - t| = K / c * (c * |s - k * (2 * Real.pi) - t|) := by
            field_simp
        _ ≤ C * ‖f u (i, s) - f u (i, t)‖ := by
            refine mul_le_mul hCK h1 (by positivity) hC0
  · rw [hd, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB _ _).trans hCB) (abs_nonneg _)
  · rcases hQ x.1 x.2 with h | h
    · refine .inl fun u _ => ?_
      change (1 - u) • p x.1 x.2 + u • q x.1 x.2 = (1 - (0 : ℝ)) • p x.1 x.2 + (0 : ℝ) • q x.1 x.2
      rw [h]
      module
    · exact .inr h

end FurtherProofs.HaydenSundberg
