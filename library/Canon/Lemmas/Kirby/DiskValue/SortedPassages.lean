/-
The passages of a closed component through windows, in the order of time.
-/
import Canon.Lemmas.Kirby.DiskValue.SlidePosition

/-!
# Passages in the order of time

A closed curve with a tube round it passes through some windows at finitely many times.  In the
order of time, from a given passage on, they are the crossings of a good position.

## Main results

* `Kirby.DiskValue.exists_isInPosition_of_passages`: good position from the passages in any order.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Kirby.DiskValue

variable {ι κ : Type*} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T : ℝ}

/-- **Good position from passages** in any order, at any times modulo the period. -/
theorem exists_isInPosition_of_passages [Finite κ] (k₀ : κ) (hT : 0 < T) (hA : ContDiff ℝ ∞ A)
    (hAT : ∀ t p, A (t + T, p) = A (t, p)) (hinj : InjOn (fun s => A (s, 0, 0)) (Ico 0 T))
    (hdet : ∀ s, det3 (fderiv ℝ A (s, 0, 0) (1, 0, 0)) (fderiv ℝ A (s, 0, 0) (0, 1, 0))
      (fderiv ℝ A (s, 0, 0) (0, 0, 1)) < 0)
    {i : κ → ι} {dir : κ → Bool} {y μ : κ → ℝ} {β : ι → ℝ} {ψ : κ → ℝ → ℝ}
    (hψ : ∀ k, IsPassage (G ∘ A) Ω (i k) (dir k) (y k) (μ k) (β (i k)) (ψ k)) (h0 : ψ k₀ 0 = 0)
    (hdisj : ∀ k k', ∀ v ∈ Icc (-7 / 12 : ℝ) (7 / 12), ∀ v' ∈ Icc (-7 / 12 : ℝ) (7 / 12), ∀ m : ℤ,
      ψ k v = ψ k' v' + m • T → k = k' ∧ m = 0)
    (hall : ∀ s l, G (A (s, 0, 0)) ∈ Ω l '' Icc 0 1 →
      ∃ k, ∃ m : ℤ, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ k v + m • T) :
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ κ) (ψ' : Fin (n + 1) → ℝ → ℝ), e 0 = k₀ ∧ ψ' 0 = ψ k₀ ∧
      IsInPosition G Ω A T (i ∘ e) (dir ∘ e) (y ∘ e) (μ ∘ e) β ψ' := by
  -- the passages in one period
  choose m hm _ using fun k => existsUnique_add_zsmul_mem_Ico hT (ψ k 0) 0
  simp only [zero_add] at hm
  have hm₀ : m k₀ = 0 := (existsUnique_add_zsmul_mem_Ico hT (ψ k₀ 0) 0).unique
    (by simpa using hm k₀) (by simpa [h0] using hT)
  set φ : κ → ℝ → ℝ := fun k v => ψ k v + m k • T with hφ
  have hφ' := fun k => (hψ k).add_zsmul hAT (m k)
  have hc : ∀ k, ContinuousOn (φ k) (Icc (-7 / 12) (7 / 12)) := fun k =>
    (hφ' k).contDiff.continuous.continuousOn
  have hmono : ∀ k, StrictMonoOn (φ k) (Icc (-7 / 12) (7 / 12)) := fun k =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc k)
      fun v hv => (hφ' k).deriv_pos v (interior_subset hv)
  have hlt : ∀ k, φ k (-7 / 12) < φ k 0 ∧ φ k 0 < φ k (7 / 12) := fun k =>
    ⟨hmono k (by norm_num) (by norm_num) (by norm_num),
      hmono k (by norm_num) (by norm_num) (by norm_num)⟩
  have hdisj' : ∀ k k', ∀ v ∈ Icc (-7 / 12 : ℝ) (7 / 12), ∀ v' ∈ Icc (-7 / 12 : ℝ) (7 / 12),
      ∀ n : ℤ, φ k v = φ k' v' + n • T → k = k' ∧ n = 0 := fun k k' v hv v' hv' n h => by
    obtain ⟨rfl, h1⟩ := hdisj k k' v hv v' hv' (m k' - m k + n) (by
      rw [add_smul, sub_smul]
      simp only [hφ] at h
      linarith)
    exact ⟨rfl, by linarith⟩
  have key : ∀ k k' (n : ℤ), φ k 0 < φ k' 0 + n • T → φ k (7 / 12) < φ k' (-7 / 12) + n • T := by
    intro k k' n h
    by_contra hle
    rw [not_lt] at hle
    have h1 := hlt k
    have h2 := hlt k'
    -- a common time
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc (by norm_num) (hc k)
      (show max (φ k' (-7 / 12) + n • T) (φ k 0) ∈ Icc (φ k (-7 / 12)) (φ k (7 / 12)) from
        ⟨h1.1.le.trans (le_max_right ..), max_le hle h1.2.le⟩)
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc (by norm_num) (hc k')
      (show max (φ k' (-7 / 12) + n • T) (φ k 0) - n • T ∈ Icc (φ k' (-7 / 12)) (φ k' (7 / 12)) from
        ⟨le_sub_iff_add_le.2 (le_max_left ..),
          sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))⟩)
    obtain ⟨rfl, rfl⟩ := hdisj' k k' v hv w hw n (by rw [hv', hw', sub_add_cancel])
    simp at h
  -- the order
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin κ
  obtain _ | n := n
  · exact (e₀ k₀).elim0
  let e : Fin (n + 1) ≃ κ := (Tuple.sort fun j => φ (e₀.symm j) 0).trans e₀.symm
  have hinj' : Function.Injective fun k => φ k 0 := fun k k' h =>
    (hdisj' k k' 0 (by norm_num) 0 (by norm_num) 0 (by simpa using h)).1
  have he : StrictMono fun j => φ (e j) 0 :=
    (Tuple.monotone_sort fun j => φ (e₀.symm j) 0).strictMono_of_injective (hinj'.comp e.injective)
  have hφ₀ : φ k₀ = ψ k₀ := by simp [hφ, hm₀]
  have hφT : ∀ k, φ k 0 ∈ Ico 0 T := hm
  have hφ0 : φ k₀ 0 = 0 := (congrFun hφ₀ 0).trans h0
  have he₀ : e 0 = k₀ := by
    have h1 := he.monotone (Fin.zero_le (e.symm k₀))
    simp only [Equiv.apply_symm_apply, hφ0] at h1
    exact hinj' ((le_antisymm h1 (hφT _).1).trans hφ0.symm)
  refine ⟨n, e, fun j => φ (e j), he₀, (congrArg φ he₀).trans hφ₀, hA, hAT, hinj, hdet,
    fun j => hφ' (e j), (congrFun (congrArg φ he₀) 0).trans hφ0, fun j => ?_, ?_,
    fun s hs l hl => ?_⟩
  · simpa using key (e j.castSucc) (e j.succ) 0 (by simpa using he j.castSucc_lt_succ)
  · simpa using key (e (Fin.last n)) (e 0) 1 (by simpa [he₀, hφ0] using (hφT _).2)
  · obtain ⟨k, m', v, hv, rfl⟩ := hall s l hl
    have h1 : ψ k v + m' • T = φ k v + (m' - m k) • T := by
      simp only [hφ, sub_smul]
      ring
    rw [h1] at hs ⊢
    generalize m' - m k = q at hs ⊢
    have hv' : v ∈ Icc (-7 / 12 : ℝ) (7 / 12) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h2 := (hmono k).monotoneOn (by norm_num) hv' hv'.1
    have h3 := (hmono k).monotoneOn hv' (by norm_num) hv'.2
    have h4 := hlt k₀
    have h5 := key k k₀ 1 (by simpa [hφ0] using (hφT k).2)
    rw [one_smul] at h5
    have h6 : φ k v ∈ Ioo (-T) T ∧ (k = k₀ ∨ 0 < φ k v) := by
      obtain rfl | hk := eq_or_ne k k₀
      · exact ⟨⟨by linarith, by linarith⟩, Or.inl rfl⟩
      · have h7 := key k₀ k 0 (by
          rw [zero_smul, add_zero, hφ0]
          exact lt_of_le_of_ne (hφT k).1 fun h => hk (hinj' (h.symm.trans hφ0.symm)))
        rw [zero_smul, add_zero] at h7
        exact ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩
    rw [zsmul_eq_mul] at hs ⊢
    have h7 : -1 < q := by
      by_contra h7
      have h8 : (q : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 h7
      nlinarith [hs.1, h6.1.2]
    have h8 : q < 2 := by
      by_contra h8
      have h9 : (2 : ℝ) ≤ q := by exact_mod_cast not_lt.1 h8
      nlinarith [hs.2, h6.1.1]
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · exact Or.inl ⟨e.symm k, v, hv, by simp⟩
    · obtain ⟨-, rfl | h9⟩ := h6
      · exact Or.inr ⟨v, hv, by simp [he₀]⟩
      · rw [Int.cast_one, one_mul] at hs
        linarith [hs.2]

end Kirby.DiskValue

end
