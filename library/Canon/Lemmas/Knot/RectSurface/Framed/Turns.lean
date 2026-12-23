/-
All turns of a stretch become jogs.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Stretch

/-!
# All turns of a stretch become jogs

If the normal field makes a number of half turns on a level stretch and crosses the line somewhere
on the horizontal interval after it, or before it, then jogs make it cross all lines on the
stretch (`exists_jogs_after`, `exists_jogs_before`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ} {q : ℤ}
  {e₀ e₁ σ h : ℝ}

/-- The angle that makes `N` half turns between `p` and `p'`. -/
def turnFun (n e : ℤ) (N : ℕ) (p p' θ : ℝ) : ℝ := π * (n + e * (N * step p p' θ))

theorem contDiff_turnFun (n e : ℤ) (N : ℕ) (p p' : ℝ) : ContDiff ℝ ∞ (turnFun n e N p p') :=
  contDiff_const.mul (contDiff_const.add (contDiff_const.mul
    (contDiff_const.mul (contDiff_step p p'))))

/-- The framing step without any turn. -/
theorem framedAt_turnFun_zero {n e : ℤ} {p p' : ℝ}
    (T : IsTurnStretch g a δ d r k q e₀ e₁ σ h (turnFun n e 0 p p')) (hr : IsRoots g a)
    (hδ : IsWindow g a δ) :
    ∃ d' r', IsFramingStep g a δ k (Icc e₀ e₁) d r d' r' ∧
      ∀ θ ∈ Icc e₀ e₁, FramedAt d' r' k θ := by
  refine ⟨d, r, ⟨T.rect, T.levelled, T.embedded, ?_, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl,
    fun _ _ hf => hf⟩, fun θ hθ => framedAt_vertI (T.rect.rail k T.lt) (T.mem_interval hθ) ?_⟩
  · exact spineIsotopic_realise_mono hr hδ hδ.1 le_rfl T.rect.data T.embedded
  · rw [T.normal θ hθ]
    simpa [turnVec, turnFun, mul_comm π] using cos_int_mul_pi_ne_zero n

theorem exists_zone (σ c : ℝ) : ∃ x y : ℝ, (σ * c < 0 ∧ x = 21 / 20 ∧ y = 29 / 20 ∨
    0 ≤ σ * c ∧ x = 31 / 20 ∧ y = 39 / 20) ∧ 0 < x ∧ x < y ∧ y < 2 := by
  rcases lt_or_ge (σ * c) 0 with h | h
  exacts [⟨_, _, Or.inl ⟨h, rfl, rfl⟩, by norm_num⟩, ⟨_, _, Or.inr ⟨h, rfl, rfl⟩, by norm_num⟩]

/-- **All turns become jogs**, with the moves after the stretch. -/
theorem exists_jogs_after (hr : IsRoots g a) (hδ : IsWindow g a δ) {e : ℤ}
    (he : e = 1 ∨ e = -1) (N : ℕ) :
    ∀ {d : SpineData} {r : ℕ → Rail} {q n : ℤ} {e₀ p p' z₀ z₁ : ℝ},
      IsTurnStretch g a δ d r k q e₀ e₁ σ h (turnFun n e N p p') →
      e₀ ≤ p → p < p' → p' ≤ e₁ → (r k).τ (2 * q + 1) < z₀ → z₀ < z₁ →
      z₁ < (r k).τ (2 * q + 2) → (∀ θ ∈ Icc z₀ z₁, d.ν k θ 1 ≠ 0) →
      (∀ θ ∈ Icc e₀ z₁, ¬ InWindow g a δ k θ) →
      ∃ d' r', IsFramingStep g a δ k (Icc e₀ e₁) d r d' r' ∧
        ∀ θ ∈ Icc e₀ e₁, FramedAt d' r' k θ := by
  induction N with
  | zero => exact fun T _ _ _ _ _ _ _ _ => framedAt_turnFun_zero T hr hδ
  | succ N ih =>
    intro d r q n e₀ p p' z₀ z₁ T hp hpp hp' hz₀ h01 hz₁ hny hw
    set m := (p + p') / 2 with hm
    set L := (m - p) / 3 with hLdef
    set f := m + (p' - m) / 4 with hf
    have hL : 0 < L := by rw [hLdef, hm]; linarith
    have hmf : p + 3 * L < f ∧ f < p' := by
      rw [hf, hLdef, hm]; constructor <;> linarith
    obtain ⟨x, y, hxy, hx0, hxy', hy2⟩ := exists_zone σ (Real.cos (n * π) * e)
    rw [← mul_assoc] at hxy
    have hzone : p + x * L < p + y * L ∧ p + y * L < p + 2 * L ∧ p < p + x * L := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    set ψ₁ : ℝ → ℝ := fun θ =>
      π * (n + e * (step (p + x * L) (p + y * L) θ + N * step f p' θ)) with hψ₁
    obtain ⟨d₁, S₁, T₁, hc₁⟩ := T.exists_replaced (ψ' := ψ₁) hr hδ hp hp'
      (contDiff_turnFun ..)
      (contDiff_const.mul (contDiff_const.add (contDiff_const.mul ((contDiff_step _ _).add
        (contDiff_const.mul (contDiff_step _ _))))))
      fun θ hθ => by
        simp only [hψ₁, turnFun]
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hθ
        rcases hθ with hθ | hθ
        · simp [step_eq_zero hzone.1 (hθ.trans hzone.2.2.le),
            step_eq_zero hmf.2 (show θ ≤ f by linarith [hmf.1]), step_eq_zero hpp hθ]
        · simp only [step_eq_one hzone.1 (show p + y * L ≤ θ by linarith [hzone.2.1, hmf.1, hmf.2]),
            step_eq_one hmf.2 hθ, step_eq_one hpp hθ]
          push_cast
          ring
    have hIoo : Ioo p p' ⊆ Icc e₀ e₁ := fun θ hθ => ⟨hp.trans hθ.1.le, hθ.2.le.trans hp'⟩
    have hsite : IsJogSite (r k) (d₁.c k) q p L h :=
      ⟨T₁.rect.rail k T.lt, T₁.rect.data.smooth_c k, T₁.rect.data.periodic_c k,
        T.left.trans_le hp, by linarith [T.right], hL, T.height_pos,
        fun θ hθ => T₁.level θ ⟨hp.trans hθ.1, by linarith [hθ.2]⟩⟩
    have hzI : ∀ θ ∈ Icc z₀ z₁, θ ∈ Ioo ((r k).τ (2 * q + 1)) ((r k).τ (2 * q + 2)) :=
      fun θ hθ => ⟨hz₀.trans_le hθ.1, hθ.2.trans_lt hz₁⟩
    have hny₁ : ∀ θ ∈ Icc z₀ z₁, d₁.ν k θ 1 ≠ 0 := fun θ hθ => by
      rw [S₁.keep θ fun n hn => T.not_mem_of_horI (hzI θ hθ) n (hIoo hn)]
      exact hny θ hθ
    obtain ⟨Φ, hΦ⟩ := exists_shift_after (g := g) (a := a) (δ := δ) (k := k) hsite
      (T₁.rect.data.periodic_ν k) h01 hz₀ hz₁ hny₁
      fun θ hθ => hw θ ⟨by linarith [hθ.1], hθ.2⟩
    obtain ⟨w, H, S₂⟩ := T₁.exists_step hr hδ hp (by linarith) hL hΦ (n := n) he hxy
      fun θ hθ => by
        simp [hψ₁, step_eq_zero hmf.2 (show θ ≤ f by linarith [hθ.2, hmf.1])]
    obtain ⟨-, -, j2, j3⟩ := hsite.jogRail_joints w 0
    obtain ⟨p1, p2⟩ := IsJogSite.jogRail_horI_old (r := r k) (c := d₁.c k) (q := q) (s := p)
      (L := L) w 0 le_rfl (by have := hsite.rail.pos; omega)
    have T₂ := T₁.jogged (ψ' := turnFun (n + e) e N f p') H (show e₀ ≤ f by linarith)
      (show f < e₁ by linarith) le_rfl (Or.inr hmf.1) (q' := q + 1)
      (by rw [jogRails_self, j2]; linarith) (by rw [jogRails_self, j3]; exact T.right)
      fun θ hθ => by
        simp only [hψ₁, turnFun, step_eq_one hzone.1
          (show p + y * L ≤ θ by linarith [hθ.1, hzone.2.1, hmf.1])]
        push_cast
        ring
    obtain ⟨d₃, r₃, S₃, hF⟩ := ih T₂ le_rfl hmf.2 hp' (z₀ := z₀) (z₁ := z₁)
      (by rwa [jogRails_self, p1]) h01 (by rwa [jogRails_self, p2])
      (fun θ hθ => by
        rw [S₂.keep θ fun n hn => T.not_mem_of_horI (hzI θ hθ) n
          ⟨hp.trans hn.1, hn.2.trans (by linarith)⟩]
        exact hny₁ θ hθ)
      fun θ hθ => hw θ ⟨by linarith [hθ.1], hθ.2⟩
    have hsub : Icc f e₁ ⊆ Icc e₀ e₁ := Icc_subset_Icc (by linarith) le_rfl
    refine ⟨d₃, r₃, (S₁.trans S₂ hIoo (Icc_subset_Icc hp (by linarith))).trans S₃ subset_rfl hsub,
      fun θ hθ => ?_⟩
    by_cases hθf : f ≤ θ
    · exact hF θ ⟨hθf, hθ.2⟩
    refine S₃.framed θ (not_mem_Icc_of_window T.length_lt hθ hsub fun hm => hθf hm.1) ?_
    by_cases hs : θ ∈ Icc p (p + 3 * L)
    · exact H.framedAt_stretch hs
    refine H.framedAt_of (framedAt_vertI hsite.rail (T.mem_interval hθ) ?_)
    rw [T₁.normal θ hθ, turnVec, vec_apply_zero]
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    have h0 : step f p' θ = 0 := step_eq_zero hmf.2 (not_le.1 hθf).le
    rcases hs with hs | hs
    · simpa [hψ₁, h0, step_eq_zero hzone.1 (show θ ≤ p + x * L by linarith [hzone.2.2]),
        mul_comm π] using cos_int_mul_pi_ne_zero n
    · simpa [hψ₁, h0, step_eq_one hzone.1 (show p + y * L ≤ θ by linarith [hzone.2.1]),
        mul_comm π] using cos_int_mul_pi_ne_zero (n + e)

/-- **All turns become jogs**, with the moves before the stretch. -/
theorem exists_jogs_before (hr : IsRoots g a) (hδ : IsWindow g a δ) {e : ℤ}
    (he : e = 1 ∨ e = -1) (N : ℕ) :
    ∀ {d : SpineData} {r : ℕ → Rail} {q n : ℤ} {e₁ p p' z₀ z₁ : ℝ},
      IsTurnStretch g a δ d r k q e₀ e₁ σ h (turnFun n e N p p') →
      e₀ ≤ p → p < p' → p' ≤ e₁ → (r k).τ (2 * q - 1) < z₀ → z₀ < z₁ →
      z₁ < (r k).τ (2 * q) → (∀ θ ∈ Icc z₀ z₁, d.ν k θ 1 ≠ 0) →
      (∀ θ ∈ Icc z₀ e₁, ¬ InWindow g a δ k θ) →
      ∃ d' r', IsFramingStep g a δ k (Icc e₀ e₁) d r d' r' ∧
        ∀ θ ∈ Icc e₀ e₁, FramedAt d' r' k θ := by
  induction N with
  | zero => exact fun T _ _ _ _ _ _ _ _ => framedAt_turnFun_zero T hr hδ
  | succ N ih =>
    intro d r q n e₁ p p' z₀ z₁ T hp hpp hp' hz₀ h01 hz₁ hny hw
    set m := (p + p') / 2 with hm
    set L := (p' - m) / 3 with hLdef
    set f := m - (m - p) / 4 with hf
    have hL : 0 < L := by rw [hLdef, hm]; linarith
    have hmf : p < f ∧ f < m ∧ m + 3 * L = p' := by
      rw [hf, hLdef, hm]; refine ⟨?_, ?_, ?_⟩ <;> linarith
    obtain ⟨x, y, hxy, hx0, hxy', hy2⟩ := exists_zone σ (Real.cos ((n + e * N : ℤ) * π) * e)
    rw [← mul_assoc] at hxy
    have hzone : m + x * L < m + y * L ∧ m + y * L < p' ∧ m < m + x * L := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    set ψ₁ : ℝ → ℝ := fun θ =>
      π * (n + e * (N * step p f θ + step (m + x * L) (m + y * L) θ)) with hψ₁
    obtain ⟨d₁, S₁, T₁, hc₁⟩ := T.exists_replaced (ψ' := ψ₁) hr hδ hp hp'
      (contDiff_turnFun ..)
      (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
        ((contDiff_const.mul (contDiff_step _ _)).add (contDiff_step _ _)))))
      fun θ hθ => by
        simp only [hψ₁, turnFun]
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hθ
        rcases hθ with hθ | hθ
        · simp [step_eq_zero hzone.1 (show θ ≤ m + x * L by linarith [hzone.2.2, hmf.1, hmf.2.1]),
            step_eq_zero hmf.1 hθ, step_eq_zero hpp hθ]
        · simp only [step_eq_one hzone.1 (show m + y * L ≤ θ by linarith [hzone.2.1]),
            step_eq_one hmf.1 (show f ≤ θ by linarith [hmf.2.1]), step_eq_one hpp hθ]
          push_cast
          ring
    have hIoo : Ioo p p' ⊆ Icc e₀ e₁ := fun θ hθ => ⟨hp.trans hθ.1.le, hθ.2.le.trans hp'⟩
    have hsite : IsJogSite (r k) (d₁.c k) q m L h :=
      ⟨T₁.rect.rail k T.lt, T₁.rect.data.smooth_c k, T₁.rect.data.periodic_c k,
        by linarith [T.left, hmf.1, hmf.2.1], by linarith [T.right], hL, T.height_pos,
        fun θ hθ => T₁.level θ ⟨by linarith [hθ.1, hmf.1, hmf.2.1], by linarith [hθ.2]⟩⟩
    have hzI : ∀ θ ∈ Icc z₀ z₁,
        θ ∈ Ioo ((r k).τ (2 * (q - 1) + 1)) ((r k).τ (2 * (q - 1) + 2)) := fun θ hθ => by
      rw [show 2 * (q - 1) + 1 = 2 * q - 1 by ring, show 2 * (q - 1) + 2 = 2 * q by ring]
      exact ⟨hz₀.trans_le hθ.1, hθ.2.trans_lt hz₁⟩
    have hny₁ : ∀ θ ∈ Icc z₀ z₁, d₁.ν k θ 1 ≠ 0 := fun θ hθ => by
      rw [S₁.keep θ fun n hn => T.not_mem_of_horI (hzI θ hθ) n (hIoo hn)]
      exact hny θ hθ
    obtain ⟨Φ, hΦ⟩ := exists_shift_before (g := g) (a := a) (δ := δ) (k := k) hsite
      (T₁.rect.data.periodic_ν k) h01 hz₀ hz₁ hny₁
      fun θ hθ => hw θ ⟨hθ.1, by linarith [hθ.2]⟩
    obtain ⟨w, H, S₂⟩ := T₁.exists_step hr hδ (by linarith) (by linarith) hL hΦ
      (n := n + e * N) he hxy fun θ hθ => by
        simp only [hψ₁, step_eq_one hmf.1 (show f ≤ θ by linarith [hθ.1, hmf.2.1])]
        push_cast
        ring
    obtain ⟨j1, -, -, -⟩ := hsite.jogRail_joints w (-1)
    have hpos := hsite.rail.pos
    obtain ⟨p1, -⟩ := IsJogSite.jogRail_horI_old (r := r k) (c := d₁.c k) (q := q) (s := m)
      (L := L) (i := q + (r k).m - 1) w (-1) (by omega) (by omega)
    have e1 : (jogRail (r k) (d₁.c k) q m L w (-1)).τ (2 * q - 1) = (r k).τ (2 * q - 1) := by
      have hrl := H.rail'.period (2 * q - 1)
      have hol := hsite.rail.period (2 * q - 1)
      rw [show (jogRail (r k) (d₁.c k) q m L w (-1)).m = (r k).m + 1 from rfl] at hrl
      push_cast at hrl
      rw [show 2 * (q + ((r k).m : ℤ) - 1 + 1) + 1 = 2 * q - 1 + 2 * ((r k).m + 1) by ring, hrl,
        show 2 * (q + ((r k).m : ℤ) - 1) + 1 = 2 * q - 1 + 2 * (r k).m by ring, hol] at p1
      linarith
    have T₂ := T₁.jogged (ψ' := turnFun n e N p f) H le_rfl (show e₀ < f by linarith)
      (show f ≤ e₁ by linarith) (Or.inl hmf.2.1) (q' := q)
      (by rw [jogRails_self, hsite.jogRail_start]; exact T.left)
      (by rw [jogRails_self, j1]; linarith [hmf.2.1])
      fun θ hθ => by
        simp [hψ₁, turnFun, step_eq_zero hzone.1
          (show θ ≤ m + x * L by linarith [hθ.2, hzone.2.2, hmf.2.1])]
    obtain ⟨d₃, r₃, S₃, hF⟩ := ih T₂ hp hmf.1 le_rfl (z₀ := z₀) (z₁ := z₁)
      (by rwa [jogRails_self, e1]) h01 (by rwa [jogRails_self, hsite.jogRail_start])
      (fun θ hθ => by
        rw [S₂.keep θ fun n hn => T.not_mem_of_horI (hzI θ hθ) n
          ⟨le_trans (by linarith [hmf.1, hmf.2.1]) hn.1, hn.2.trans (by linarith)⟩]
        exact hny₁ θ hθ)
      fun θ hθ => hw θ ⟨hθ.1, by linarith [hθ.2, hmf.2.1]⟩
    have hsub : Icc e₀ f ⊆ Icc e₀ e₁ := Icc_subset_Icc le_rfl (by linarith)
    refine ⟨d₃, r₃, (S₁.trans S₂ hIoo (Icc_subset_Icc (by linarith) (by linarith))).trans S₃
      subset_rfl hsub, fun θ hθ => ?_⟩
    by_cases hθf : θ ≤ f
    · exact hF θ ⟨hθ.1, hθf⟩
    refine S₃.framed θ (not_mem_Icc_of_window T.length_lt hθ hsub fun hm => hθf hm.2) ?_
    by_cases hs : θ ∈ Icc m (m + 3 * L)
    · exact H.framedAt_stretch hs
    refine H.framedAt_of (framedAt_vertI hsite.rail (T.mem_interval hθ) ?_)
    rw [T₁.normal θ hθ, turnVec, vec_apply_zero]
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    have h1 : step p f θ = 1 := step_eq_one hmf.1 (not_le.1 hθf).le
    rcases hs with hs | hs
    · simpa [hψ₁, h1, step_eq_zero hzone.1 (show θ ≤ m + x * L by linarith [hzone.2.2]),
        mul_comm π] using cos_int_mul_pi_ne_zero (n + e * N)
    · simpa [hψ₁, h1, step_eq_one hzone.1 (show m + y * L ≤ θ by linarith [hzone.2.1]),
        mul_comm π] using cos_int_mul_pi_ne_zero (n + e * (N + 1))

end Knot.SpineModel.Framing

end
