/-
Jumps of functions of signs of affine functions along a line.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Jumps along a line

Finitely many affine functions `τ ↦ a c + τ b c` on a line and a function `F` of their signs give a
step function.  At a time `τ` its values just before and just after are `F` of the signs in which
a vanishing function takes the sign of its slope, reversed before `τ`.  The jumps telescope.

## Main definitions

* `Jacobi.Strands.sideSigns`: the signs just before or just after.
* `Jacobi.Strands.jump`: the jump at the time zero.
* `Jacobi.Strands.farSigns`: the signs at either end of the line.

## Main results

* `Jacobi.Strands.sum_jump`: the sum of all jumps.
* `Jacobi.Strands.sum_jump_eq`: the same, indexed by the functions instead of by their zeros.
* `Jacobi.Strands.measurable_jump`, `Jacobi.Strands.abs_jump_le`.

This file contains lemmas and auxiliary definitions only.
-/

namespace Jacobi.Strands

open Finset
open scoped Classical

noncomputable section

variable {C : Type*} {M : Type*} [AddCommGroup M] (F : (C → SignType) → M) (a b : C → ℝ)

/-- The signs of the functions with values `a` and slopes `b` just before (`s = -1`) or just
after (`s = 1`). -/
def sideSigns (s : SignType) (c : C) : SignType :=
  if a c = 0 then s * SignType.sign (b c) else SignType.sign (a c)

/-- The jump of the step function at the time zero. -/
def jump : M := F (sideSigns a b 1) - F (sideSigns a b (-1))

/-- The signs at the end of the line to which `s` points. -/
def farSigns (s : SignType) (c : C) : SignType :=
  if b c = 0 then SignType.sign (a c) else s * SignType.sign (b c)

/-- The values at the time `τ`. -/
def atTime (τ : ℝ) (c : C) : ℝ := a c + τ * b c

theorem atTime_eq_zero_iff {τ : ℝ} {c : C} (hc : b c ≠ 0) :
    atTime a b τ c = 0 ↔ τ = -a c / b c := by
  rw [atTime, eq_div_iff hc]
  constructor <;> intro h <;> linarith

/-- Nothing changes between two times without a zero between them. -/
theorem sideSigns_eq_of_no_zero {τ τ' : ℝ} (h : τ < τ')
    (hn : ∀ c, b c ≠ 0 → ¬(τ < -a c / b c ∧ -a c / b c < τ')) :
    sideSigns (atTime a b τ) b 1 = sideSigns (atTime a b τ') b (-1) := by
  funext c
  rcases eq_or_ne (b c) 0 with hc | hc
  · simp [sideSigns, atTime, hc]
  set z := -a c / b c with hz
  have e : ∀ x, atTime a b x c = b c * (x - z) := fun x => by
    simp only [atTime, hz]
    field_simp
    ring
  rcases not_and_or.1 (hn c hc) with h' | h' <;> rw [not_lt] at h'
  · rcases eq_or_lt_of_le h' with h' | h'
    · have h1 : τ - z = 0 := sub_eq_zero.2 h'.symm
      have h2 : 0 < τ' - z := by linarith
      simp [sideSigns, e, hc, h1, h2.ne', sign_mul, sign_pos h2]
    · have h1 : 0 < τ - z := by linarith
      have h2 : 0 < τ' - z := by linarith
      simp [sideSigns, e, hc, h1.ne', h2.ne', sign_mul, sign_pos h1, sign_pos h2]
  · rcases eq_or_lt_of_le h' with h' | h'
    · have h1 : τ - z < 0 := by linarith
      have h2 : τ' - z = 0 := sub_eq_zero.2 h'
      simp [sideSigns, e, hc, h1.ne, h2, sign_mul, sign_neg h1]
    · have h1 : τ - z < 0 := by linarith
      have h2 : τ' - z < 0 := by linarith
      simp [sideSigns, e, hc, h1.ne, h2.ne, sign_mul, sign_neg h1, sign_neg h2]

theorem sideSigns_eq_farSigns_neg {τ : ℝ} (hn : ∀ c, b c ≠ 0 → τ ≤ -a c / b c) :
    sideSigns (atTime a b τ) b (-1) = farSigns a b (-1) := by
  funext c
  rcases eq_or_ne (b c) 0 with hc | hc
  · by_cases ha : a c = 0 <;> simp [sideSigns, farSigns, atTime, hc, ha]
  have e : atTime a b τ c = b c * (τ - -a c / b c) := by
    simp only [atTime]
    field_simp
    ring
  rcases eq_or_lt_of_le (hn c hc) with h | h
  · simp [sideSigns, farSigns, e, ← h, hc]
  · have h' : τ - -a c / b c < 0 := by linarith
    simp [sideSigns, farSigns, e, hc, h'.ne, sign_mul, sign_neg h']

theorem sideSigns_eq_farSigns_one {τ : ℝ} (hn : ∀ c, b c ≠ 0 → -a c / b c ≤ τ) :
    sideSigns (atTime a b τ) b 1 = farSigns a b 1 := by
  funext c
  rcases eq_or_ne (b c) 0 with hc | hc
  · by_cases ha : a c = 0 <;> simp [sideSigns, farSigns, atTime, hc, ha]
  have e : atTime a b τ c = b c * (τ - -a c / b c) := by
    simp only [atTime]
    field_simp
    ring
  rcases eq_or_lt_of_le (hn c hc) with h | h
  · simp [sideSigns, farSigns, e, h, hc]
  · have h' : 0 < τ - -a c / b c := by linarith
    simp [sideSigns, farSigns, e, hc, h'.ne', sign_mul, sign_pos h']

variable [Fintype C]

/-- The times at which some function vanishes. -/
def zeroTimes : Finset ℝ := (univ.filter fun c => b c ≠ 0).image fun c => -a c / b c

theorem mem_zeroTimes {τ : ℝ} : τ ∈ zeroTimes a b ↔ ∃ c, b c ≠ 0 ∧ -a c / b c = τ := by
  simp [zeroTimes]

/-- **The jumps telescope.** -/
theorem sum_jump :
    ∑ τ ∈ zeroTimes a b, jump F (atTime a b τ) b =
      F (farSigns a b 1) - F (farSigns a b (-1)) := by
  have key : ∀ n (T : Finset ℝ), T.card = n → T ⊆ zeroTimes a b →
      (∀ x ∈ T, ∀ y ∈ zeroTimes a b, y < x → y ∈ T) → ∀ hT : T.Nonempty,
      ∑ τ ∈ T, jump F (atTime a b τ) b =
        F (sideSigns (atTime a b (T.max' hT)) b 1) - F (farSigns a b (-1)) := by
    intro n
    induction n with
    | zero =>
      intro T hc _ _ hT
      exact absurd hT.card_pos (by omega)
    | succ n ih =>
      intro T hc hsub hdown hT
      set m := T.max' hT with hm
      have hmT : m ∈ T := T.max'_mem hT
      rw [← add_sum_erase _ _ hmT]
      rcases (T.erase m).eq_empty_or_nonempty with h0 | h0
      · have hmin : ∀ c, b c ≠ 0 → m ≤ -a c / b c := fun c hcb => by
          by_contra hlt
          rw [not_le] at hlt
          have := hdown m hmT _ ((mem_zeroTimes a b).2 ⟨c, hcb, rfl⟩) hlt
          have : -a c / b c ∈ T.erase m := mem_erase.2 ⟨hlt.ne, this⟩
          simp [h0] at this
        rw [h0, sum_empty, add_zero, jump, sideSigns_eq_farSigns_neg a b hmin]
      · set m' := (T.erase m).max' h0 with hm'
        have hm'm := mem_erase.1 ((T.erase m).max'_mem h0)
        have hlt : m' < m := lt_of_le_of_ne (T.le_max' _ hm'm.2) hm'm.1
        rw [ih (T.erase m) (by rw [card_erase_of_mem hmT]; omega)
          ((erase_subset _ _).trans hsub)
          (fun x hx y hy hyx => mem_erase.2 ⟨fun e => by
            have := T.le_max' x (mem_of_mem_erase hx)
            linarith [hyx, e, hm], hdown x (mem_of_mem_erase hx) y hy hyx⟩) h0,
          jump, sideSigns_eq_of_no_zero a b (τ := m') (τ' := m) hlt fun c hcb ⟨h1, h2⟩ => by
            have := hdown m hmT _ ((mem_zeroTimes a b).2 ⟨c, hcb, rfl⟩) h2
            have := (T.erase m).le_max' _ (mem_erase.2 ⟨h2.ne, this⟩)
            linarith]
        abel
  rcases (zeroTimes a b).eq_empty_or_nonempty with h | h
  · have hb : ∀ c, b c = 0 := fun c => by
      by_contra hc
      simpa [h] using (mem_zeroTimes a b).2 ⟨c, hc, rfl⟩
    have e : farSigns a b 1 = farSigns a b (-1) := by
      funext c
      simp [farSigns, hb]
    simp [h, e]
  · rw [key _ _ rfl subset_rfl (fun _ _ y hy _ => hy) h, sideSigns_eq_farSigns_one a b fun c hc =>
      le_max' _ _ ((mem_zeroTimes a b).2 ⟨c, hc, rfl⟩)]

/-- The number of functions that vanish transversally at the time zero. -/
def tightCount : ℕ := (univ.filter fun c => a c = 0 ∧ b c ≠ 0).card

/-- **The jumps, indexed by the functions.** -/
theorem sum_jump_eq [Module ℝ M] :
    ∑ c ∈ univ.filter (fun c => b c ≠ 0),
      (tightCount (atTime a b (-a c / b c)) b : ℝ)⁻¹ • jump F (atTime a b (-a c / b c)) b =
      F (farSigns a b 1) - F (farSigns a b (-1)) := by
  rw [← sum_jump F a b, ← sum_fiberwise_of_maps_to
    (t := zeroTimes a b) (g := fun c => -a c / b c) (fun c hc => mem_image_of_mem _ hc)]
  refine sum_congr rfl fun τ hτ => ?_
  obtain ⟨c₀, hc₀, rfl⟩ := (mem_zeroTimes a b).1 hτ
  have e : (univ.filter fun c => b c ≠ 0).filter (fun c => -a c / b c = -a c₀ / b c₀) =
      univ.filter fun c => atTime a b (-a c₀ / b c₀) c = 0 ∧ b c ≠ 0 := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨(atTime_eq_zero_iff a b h.1).2 h.2.symm, h.1⟩,
      fun h => ⟨h.2, ((atTime_eq_zero_iff a b h.2).1 h.1).symm⟩⟩
  have hpos : 0 < tightCount (atTime a b (-a c₀ / b c₀)) b :=
    card_pos.2 ⟨c₀, mem_filter.2 ⟨mem_univ _, (atTime_eq_zero_iff a b hc₀).2 rfl, hc₀⟩⟩
  rw [sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, e, ← tightCount,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_smul]

open MeasureTheory in
/-- The jump is measurable in measurable values and slopes. -/
theorem measurable_jump {X : Type*} [MeasurableSpace X] (F : (C → SignType) → ℝ)
    {a b : X → C → ℝ} (ha : ∀ c, Measurable fun x => a x c) (hb : ∀ c, Measurable fun x => b x c) :
    Measurable fun x => jump F (a x) (b x) := by
  let _ : MeasurableSpace SignType := ⊤
  have hs : Measurable (fun r : ℝ => SignType.sign r) := by
    have e : (fun r : ℝ => SignType.sign r) =
        fun r => if 0 < r then 1 else if r < 0 then -1 else 0 := by
      funext r
      rw [sign_apply]
    rw [e]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hside : ∀ s, Measurable fun x => sideSigns (a x) (b x) s := fun s =>
    measurable_pi_lambda _ fun c => by
      unfold sideSigns
      exact Measurable.ite (ha c (measurableSet_singleton 0))
        ((measurable_from_top (f := fun z : SignType => s * z)).comp (hs.comp (hb c)))
        (hs.comp (ha c))
  have hF : Measurable F := measurable_of_countable F
  exact (hF.comp (hside 1)).sub (hF.comp (hside (-1)))

omit [Fintype C] in
/-- A bound for the jumps. -/
theorem abs_jump_le {F : (C → SignType) → ℝ} {B : ℝ} (hF : ∀ σ, |F σ| ≤ B) (a b : C → ℝ) :
    |jump F a b| ≤ 2 * B := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hF _) (hF _))

end

end Jacobi.Strands
