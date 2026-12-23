/-
Corrections of swept strands inside a window before the end of each turn.
-/
import Canon.Lemmas.Braid.ClosedBraid.Swept
import Canon.Lemmas.Braid.ConfLoop

/-!
# Corrections in a window before the end of each turn

A function of a slot and of an angle in `(-2π, 0)` that vanishes off a compact window is spread
over all turns of a family of swept strands: in each turn it is read at the slot in which the
strand ends the turn.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.turnPatch`: the spread function.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.contDiff_turnPatch`: it is smooth.
* `FloerLinks.GrigsbyNi.Twisting.swept_eq_first_turn`: swept strands are read on the first turn.
-/

open Braid Set Real
open scoped ContDiff

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m : ℕ} {E : Type*}

/-- The function read at the slot in which the turn ends and at the angle before that end. -/
def turnPatch (π' : Equiv.Perm (Fin m)) (g : Fin m → ℝ → E) (k : Fin m) (θ : ℝ) : E :=
  g ((π' ^ (turns θ + 1)) k) (θ - turns θ * (2 * π) - 2 * π)

/-- After a full turn the next slot is read. -/
theorem turnPatch_add_two_pi (π' : Equiv.Perm (Fin m)) (g : Fin m → ℝ → E) (k : Fin m) (θ : ℝ) :
    turnPatch π' g k (θ + 2 * π) = turnPatch π' g (π' k) θ := by
  unfold turnPatch
  rw [turns_add_two_pi, zpow_add_one π' (turns θ + 1)]
  congr 1
  push_cast
  ring

/-- On the first turn the function is read at the image slot. -/
theorem turnPatch_of_mem (π' : Equiv.Perm (Fin m)) (g : Fin m → ℝ → E) (k : Fin m) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π)) : turnPatch π' g k θ = g (π' k) (θ - 2 * π) := by
  simp [turnPatch, turns_of_mem_Ico hθ]

/-- A swept family over whole turns. -/
theorem swept_add_int {X : Type*} {π' : Equiv.Perm (Fin m)} {P : Fin m → ℝ → X}
    (hP : ∀ k θ, P k (θ + 2 * π) = P (π' k) θ) (j : ℤ) :
    ∀ k θ, P k (θ + j * (2 * π)) = P ((π' ^ j) k) θ := by
  induction j with
  | zero => intro k θ; simp
  | succ j ih =>
    intro k θ
    rw [show θ + ((j : ℤ) + 1 : ℤ) * (2 * π) = θ + (j : ℤ) * (2 * π) + 2 * π by push_cast; ring,
      hP, ih, zpow_add_one]
    rfl
  | pred j ih =>
    intro k θ
    have h := hP ((π'⁻¹) k) (θ + ((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
    rw [show θ + ((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * π) + 2 * π = θ + ((-(j : ℤ) : ℤ) : ℝ) * (2 * π) by
      push_cast; ring, ih, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
    rw [← h, zpow_sub_one]
    rfl

/-- **Swept strands are read on the first turn.** -/
theorem swept_eq_first_turn {X : Type*} {π' : Equiv.Perm (Fin m)} {P : Fin m → ℝ → X}
    (hP : ∀ k θ, P k (θ + 2 * π) = P (π' k) θ) (k : Fin m) (θ : ℝ) :
    P k θ = P ((π' ^ turns θ) k) (θ - turns θ * (2 * π)) ∧
      θ - turns θ * (2 * π) ∈ Ico 0 (2 * π) := by
  obtain ⟨h1, h2⟩ := (turns_eq_iff (θ := θ) (k := turns θ)).1 rfl
  refine ⟨?_, by linarith, by linarith⟩
  rw [← swept_add_int hP (turns θ) k]
  ring_nf

/-- **Injectivity of swept strands from the first turn.** -/
theorem swept_eq_imp {X : Type*} {π' : Equiv.Perm (Fin m)} {P : Fin m → ℝ → X}
    (hP : ∀ k θ, P k (θ + 2 * π) = P (π' k) θ)
    (h : ∀ k l, ∀ θ ∈ Ico 0 (2 * π), ∀ θ' ∈ Ico 0 (2 * π), P k θ = P l θ' → k = l ∧ θ = θ')
    (k l : Fin m) (θ θ' : ℝ) (he : P k θ = P l θ') :
    ∃ j : ℤ, θ = θ' + j * (2 * π) ∧ (π' ^ j) k = l := by
  obtain ⟨h1, h1'⟩ := swept_eq_first_turn hP k θ
  obtain ⟨h2, h2'⟩ := swept_eq_first_turn hP l θ'
  rw [h1, h2] at he
  obtain ⟨hk, hθ⟩ := h _ _ _ h1' _ h2' he
  refine ⟨turns θ - turns θ', by push_cast; linarith, ?_⟩
  rw [show turns θ - turns θ' = -turns θ' + turns θ by ring, zpow_add, Equiv.Perm.mul_apply, hk,
    zpow_neg, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

/-- Immersion of swept strands from the first turn. -/
theorem swept_deriv_ne_zero [NormedAddCommGroup E] [NormedSpace ℝ E] {π' : Equiv.Perm (Fin m)}
    {P : Fin m → ℝ → E} (hP : ∀ k θ, P k (θ + 2 * π) = P (π' k) θ)
    (h : ∀ k, ∀ θ ∈ Ico 0 (2 * π), deriv (P k) θ ≠ 0) (k : Fin m) (θ : ℝ) :
    deriv (P k) θ ≠ 0 := by
  obtain ⟨-, h1⟩ := swept_eq_first_turn hP k θ
  have hfun : (fun x => P k (x + turns θ * (2 * π))) = P ((π' ^ turns θ) k) :=
    funext fun x => swept_add_int hP (turns θ) k x
  have hd := deriv_comp_add_const (f := P k) (turns θ * (2 * π)) (θ - turns θ * (2 * π))
  rw [hfun, sub_add_cancel] at hd
  rw [← hd]
  exact h _ _ h1

/-- **The spread function is smooth.** -/
theorem contDiff_turnPatch [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (π' : Equiv.Perm (Fin m)) {lo hi : ℝ}
    (hlo : -(2 * π) < lo) (hhi : hi < 0) {g : X → Fin m → ℝ → E}
    (hg : ∀ p, ContDiff ℝ ∞ fun y : X × ℝ => g y.1 p y.2)
    (hzero : ∀ x p φ, φ ≤ lo ∨ hi ≤ φ → g x p φ = 0) (k : Fin m) :
    ContDiff ℝ ∞ fun y : X × ℝ => turnPatch π' (g y.1) k y.2 := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  set j := turns y.2 with hj
  obtain ⟨h1, h2⟩ := (turns_eq_iff (θ := y.2) (k := j)).1 rfl
  have hloc : ContDiffAt ℝ ∞
      (fun z : X × ℝ => g z.1 ((π' ^ (j + 1)) k) (z.2 - j * (2 * π) - 2 * π)) y :=
    ((hg _).comp (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).sub
      contDiff_const))).contDiffAt
  refine hloc.congr_of_eventuallyEq ?_
  rcases h1.eq_or_lt with h0 | h0
  · -- at the turn both sides vanish nearby
    have hopen : ∀ᶠ z : X × ℝ in nhds y,
        y.2 - (2 * π + lo) / 2 < z.2 ∧ z.2 < y.2 + (2 * π + lo) / 2 ∧
          y.2 + hi < z.2 ∧ z.2 < y.2 + 2 * π ∧ y.2 - 2 * π < z.2 := by
      have hsn : ContinuousAt (fun z : X × ℝ => z.2) y := continuous_snd.continuousAt
      filter_upwards [hsn.eventually (Ioi_mem_nhds (show y.2 - (2 * π + lo) / 2 < y.2 by linarith)),
        hsn.eventually (Iio_mem_nhds (show y.2 < y.2 + (2 * π + lo) / 2 by linarith)),
        hsn.eventually (Ioi_mem_nhds (show y.2 + hi < y.2 by linarith)),
        hsn.eventually (Iio_mem_nhds (show y.2 < y.2 + 2 * π by linarith [two_pi_pos])),
        hsn.eventually (Ioi_mem_nhds (show y.2 - 2 * π < y.2 by linarith [two_pi_pos]))]
        with z a b c d e using ⟨a, b, c, d, e⟩
    filter_upwards [hopen] with z ⟨ha, hb, hc, hd, he⟩
    rw [hzero z.1 _ _ (Or.inl (by linarith))]
    rcases lt_or_ge z.2 y.2 with hz | hz
    · have ht : turns z.2 = j - 1 := turns_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      exact hzero _ _ _ (Or.inr (by rw [ht]; push_cast; linarith))
    · have ht : turns z.2 = j := turns_eq_iff.2 ⟨by linarith, by linarith⟩
      exact hzero _ _ _ (Or.inl (by rw [ht]; linarith))
  · have hopen : ∀ᶠ z : X × ℝ in nhds y, (j : ℝ) * (2 * π) < z.2 ∧ z.2 < (j + 1) * (2 * π) :=
      (continuous_snd.continuousAt.eventually (Ioi_mem_nhds h0)).and
        (continuous_snd.continuousAt.eventually (Iio_mem_nhds h2))
    filter_upwards [hopen] with z hz
    have ht : turns z.2 = j := turns_eq_iff.2 ⟨hz.1.le, hz.2⟩
    simp only [turnPatch, ht]

end FloerLinks.GrigsbyNi.Twisting
