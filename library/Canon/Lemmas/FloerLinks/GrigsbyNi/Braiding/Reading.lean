/-
Reading a word off a loop of configurations by a small change.
-/
import Canon.Lemmas.Braid.ConfLoop.Discretise

/-!
# A word read nearby

Every loop of configurations has, arbitrarily close to it and with the same pattern at every
angle, a loop that reads a word.  The closeness is needed where the configuration at angle zero
must not be carried across a marked line.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_near_readsOn`: the nearby loop.
-/

open Braid Set
open scoped ContDiff Real

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {N : ℕ} {π' : Equiv.Perm (Fin N)} {r z : Fin N → ℝ → ℝ}

/-- Within half of a separation the order of two numbers at that distance is kept. -/
theorem mul_pos_of_close {x y x' y' δ : ℝ} (h : δ ≤ |x - y|) (hx : |x' - x| < δ / 2)
    (hy : |y' - y| < δ / 2) : 0 < (x - y) * (x' - y') := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  obtain ⟨h3, h4⟩ := abs_lt.1 hy
  rcases le_abs.1 h with h | h
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- **A word read nearby.** -/
theorem exists_near_readsOn (hN : 0 < N) (hc : IsConfLoop π' r z) {c : ℝ} (hcpos : 0 < c) :
    ∃ (e : Fin N ≃ Fin N) (w : List (Fin (N - 1) × Bool)) (r' z' : Fin N → ℝ → ℝ),
      IsConfLoop π' r' z' ∧
      (∀ θ a b, a ≠ b → 0 < (r a θ - r b θ) * (r' a θ - r' b θ) ∨
        0 < (z a θ - z b θ) * (z' a θ - z' b θ)) ∧
      (∀ a θ, |r' a θ - r a θ| < c ∧ |z' a θ - z a θ| < c) ∧
      ReadsOn r' z' w e 0 (2 * π) := by
  obtain ⟨δ, hδ, hsep⟩ := hc.exists_separation
  obtain ⟨m₀, hm₀, hm₀le⟩ := hc.exists_pos_le
  obtain ⟨ε, hε, hεδ, hεm, hεc⟩ :
      ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ δ / 2 ∧ 2 * ε ≤ m₀ / 2 ∧ 2 * ε ≤ c := by
    refine ⟨min (min δ m₀) c / 4, by have := lt_min (lt_min hδ hm₀) hcpos; linarith, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min δ m₀) c, min_le_right (min δ m₀) c, min_le_left δ m₀,
        min_le_right δ m₀]
  obtain ⟨η, hη, hmod⟩ := hc.exists_modulus hε
  obtain ⟨m, hm2, hmη⟩ := exists_rounds hη hN
  have hm0 : 0 < m := by omega
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = 2 * π / (((m * N : ℕ) : ℝ) + 2) := ⟨_, rfl⟩
  rw [← hh_def] at hmη
  have hh : 0 < h := by rw [hh_def]; positivity
  have h2π : h * (((m * N : ℕ) : ℝ) + 2) = 2 * π := by rw [hh_def]; field_simp
  -- the samples: distinct radii, exact heights
  obtain ⟨P₀, hP₀inj, hP₀⟩ := exists_injective_close
    (fun p : Fin m × Fin N => r p.2 (h * (((p.1 : ℕ) : ℝ) * N + 1))) hε
  set pos : ℕ → Fin N → Fin m × Fin N := fun j a =>
    if hj : j < m then (⟨j, hj⟩, a) else (⟨0, hm0⟩, π' a) with hpos
  set P : ℕ → Fin N → ℝ := fun j a => P₀ (pos j a) with hP
  set Q : ℕ → Fin N → ℝ := fun j a =>
    z (pos j a).2 (h * ((((pos j a).1 : Fin m) : ℕ) * (N : ℝ) + 1)) with hQ
  have hlt : ∀ {j} (hj : j < m) a, pos j a = (⟨j, hj⟩, a) := fun hj a => dif_pos hj
  have hend : ∀ a, pos m a = (⟨0, hm0⟩, π' a) := fun a => dif_neg (lt_irrefl m)
  have hPinj : Function.Injective (P 0) := fun a b hab => by
    simp only [hP, hlt hm0] at hab
    exact congrArg Prod.snd (hP₀inj hab)
  have hPend : ∀ k, k < m → ∀ a b, a ≠ b → P (k + 1) a ≠ P k b ∧ P (k + 1) a ≠ P (k + 1) b := by
    intro k hk a b hab
    refine ⟨fun hcon => ?_, fun hcon => ?_⟩ <;> have h1 := hP₀inj hcon
    · rw [hlt hk] at h1
      rcases Nat.lt_or_ge (k + 1) m with h2 | h2
      · rw [hlt h2] at h1
        simpa using congrArg (fun p : Fin m × Fin N => (p.1 : ℕ)) h1
      · rw [show k + 1 = m by omega, hend] at h1
        have := congrArg (fun p : Fin m × Fin N => (p.1 : ℕ)) h1
        simp only at this
        omega
    · rcases Nat.lt_or_ge (k + 1) m with h2 | h2
      · rw [hlt h2, hlt h2] at h1
        exact hab (congrArg Prod.snd h1)
      · rw [show k + 1 = m by omega, hend, hend] at h1
        exact hab (π'.injective (congrArg Prod.snd h1))
  -- the samples are close to the loop during their round
  have hnear : ∀ j ≤ m, ∀ a θ, |θ - h * ((j : ℝ) * N + 1)| ≤ h * ((N : ℝ) + 1) →
      |P j a - r a θ| < 2 * ε ∧ |Q j a - z a θ| < 2 * ε := by
    intro j hj a θ hθ
    have p1 : 0 ≤ h * (N : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg _)
    obtain ⟨θ', hθ', hr', hz'⟩ : ∃ θ', |θ - θ'| ≤ η ∧ |P j a - r a θ'| < ε ∧ Q j a = z a θ' := by
      rcases Nat.lt_or_ge j m with hjm | hjm
      · exact ⟨h * ((j : ℝ) * N + 1), hθ.trans (by linarith),
          by simpa [hP, hlt hjm] using hP₀ (⟨j, hjm⟩, a), by simp [hQ, hlt hjm]⟩
      · obtain rfl : j = m := le_antisymm hj hjm
        have he : h * (((j : ℝ) * N) + 3) = h * (((0 : ℕ) : ℝ) * N + 1) + 2 * π := by
          push_cast at h2π ⊢
          linarith
        refine ⟨h * (((j : ℝ) * N) + 3), ?_, ?_, ?_⟩
        · have h1 := abs_le.1 hθ
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2]
        · rw [he, hc.shift_r]
          simpa [hP, hend] using hP₀ (⟨0, hm0⟩, π' a)
        · rw [he, hc.shift_z]
          simp [hQ, hend]
    obtain ⟨h1, h2⟩ := hmod a θ θ' hθ'
    have h3 := abs_lt.1 h1
    have h4 := abs_lt.1 hr'
    have h5 := abs_lt.1 h2
    rw [hz', abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  -- the steps
  set ι := Equiv.refl (Fin N) with hι
  set g : (ℕ → Fin N → ℝ) → Fin N → ℝ → ℝ := fun S a =>
    stair h (fun T => roundValue ι S T a) (m * N) with hg
  have hwrap : ∀ S : ℕ → Fin N → ℝ, (∀ a, S m a = S 0 (π' a)) → ∀ a,
      (∀ θ ≤ 0, g S a θ = S 0 a) ∧ ∀ θ, 2 * π ≤ θ → g S a θ = S 0 (π' a) := fun S hS a =>
    ⟨fun θ hθ => by rw [hg]; simp only; rw [stair_of_le hh _ _ (hθ.trans hh.le), roundValue_zero],
      fun θ hθ => by
        rw [hg]; simp only; rw [stair_of_ge hh _ _ (by linarith), roundValue_mul, hS]⟩
  have hPw : ∀ a, P m a = P 0 (π' a) := fun a => by simp only [hP, hend, hlt hm0]
  have hQw : ∀ a, Q m a = Q 0 (π' a) := fun a => by simp only [hQ, hend, hlt hm0]
  have hagree : ∀ S : ℕ → Fin N → ℝ, (∀ a, S m a = S 0 (π' a)) → ∀ a, ∀ θ ∈ Icc 0 (2 * π),
      monodromyExtend π' (g S) a θ = g S a θ := fun S hS a θ hθ =>
    monodromyExtend_of_mem_Icc
      (fun a => by rw [(hwrap S hS a).2 _ le_rfl, (hwrap S hS (π' a)).1 0 le_rfl]) a hθ
  have hclose : ∀ (S : ℕ → Fin N → ℝ) (v : Fin N → ℝ → ℝ), (∀ a, S m a = S 0 (π' a)) →
      (∀ a θ, v a (θ + 2 * π) = v (π' a) θ) →
      (∀ j ≤ m, ∀ a θ, |θ - h * ((j : ℝ) * N + 1)| ≤ h * ((N : ℝ) + 1) → |S j a - v a θ| < 2 * ε) →
      ∀ a θ, |monodromyExtend π' (g S) a θ - v a θ| < 2 * ε := by
    intro S v hS hv hSv a θ
    refine @forall_of_forall_Ico_single _ π'
      (fun a θ => |monodromyExtend π' (g S) a θ - v a θ| < 2 * ε)
      (fun a θ => by simp only [monodromyExtend_add_two_pi, hv]) (fun θ hθ a => ?_) θ a
    rw [hagree S hS a θ (Ico_subset_Icc_self hθ)]
    refine abs_stair_sub_lt hh (f := v a)
      (fun T hT θ' hθ' => abs_roundValue_sub_lt ι hh hSv hT a hθ') ?_
    rw [h2π]
    exact Ico_subset_Icc_self hθ
  have hr := hclose P r hPw hc.shift_r fun j hj a θ hθ => (hnear j hj a θ hθ).1
  have hz := hclose Q z hQw hc.shift_z fun j hj a θ hθ => (hnear j hj a θ hθ).2
  have hsmooth : ∀ S, (∀ a, S m a = S 0 (π' a)) → ∀ a,
      ContDiff ℝ ∞ (monodromyExtend π' (g S) a) := fun S hS a =>
    contDiff_monodromyExtend (fun a => contDiff_stair _ _ _) (fun a => S 0 a)
      (fun a => (hwrap S hS a).1) (fun a => (hwrap S hS a).2) a
  have hpat : ∀ θ a b, a ≠ b →
      0 < (r a θ - r b θ) *
          (monodromyExtend π' (g P) a θ - monodromyExtend π' (g P) b θ) ∨
        0 < (z a θ - z b θ) *
          (monodromyExtend π' (g Q) a θ - monodromyExtend π' (g Q) b θ) := fun θ a b hab =>
    (hsep θ a b hab).imp
      (fun h => mul_pos_of_close h ((hr a θ).trans_le hεδ) ((hr b θ).trans_le hεδ))
      fun h => mul_pos_of_close h ((hz a θ).trans_le hεδ) ((hz b θ).trans_le hεδ)
  have hc' := IsConfLoop.of_pattern hc (hsmooth P hPw) (hsmooth Q hQw)
    (fun a θ => by linarith [(abs_lt.1 (hr a θ)).1, hm₀le a θ])
    (monodromyExtend_add_two_pi π' (g P)) (monodromyExtend_add_two_pi π' (g Q)) hpat
  obtain ⟨e, he⟩ := exists_slots_of_injective ι hPinj
  obtain ⟨w, hw⟩ := exists_readsOn_stair (X := fun T a => roundValue ι P T a)
    (Y := fun T a => roundValue ι Q T a) hh (m * N) e
    (fun a b hab => by simpa only [roundValue_zero] using he a b hab)
    (fun T hT => by
      refine ⟨⟨T % N, Nat.mod_lt T hN⟩, fun b hb => ?_, fun b hb => ?_⟩
      · have hb' : (ι b : ℕ) ≠ T % N := fun hcon => hb (Fin.ext hcon)
        rw [roundValue_succ, if_neg hb', roundValue_succ, if_neg hb']
        exact ⟨rfl, rfl⟩
      · rw [roundValue_succ, if_pos (show (ι ⟨T % N, Nat.mod_lt T hN⟩ : ℕ) = T % N from rfl)]
        have hne := hPend (T / N) (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hT))
          ⟨T % N, Nat.mod_lt T hN⟩ b (Ne.symm hb)
        rcases roundValue_eq_or ι P T b with h1 | h1 <;> rw [h1] <;> intro hcon
        · exact hne.1 hcon.symm
        · exact hne.2 hcon.symm)
    (fun θ hθ a b hab hra hza => by
      rw [h2π] at hθ
      exact hab (hc'.inj θ a b (by rw [hagree P hPw a θ hθ, hagree P hPw b θ hθ]; exact hra)
        (by rw [hagree Q hQw a θ hθ, hagree Q hQw b θ hθ]; exact hza)))
  rw [h2π] at hw
  exact ⟨e, w, monodromyExtend π' (g P), monodromyExtend π' (g Q), hc', hpat,
    fun a θ => ⟨(hr a θ).trans_le hεc, (hz a θ).trans_le hεc⟩,
    hw.congr (fun θ hθ a => hagree P hPw a θ hθ) fun θ hθ a => hagree Q hQw a θ hθ⟩

end FloerLinks.GrigsbyNi.Braiding

end
