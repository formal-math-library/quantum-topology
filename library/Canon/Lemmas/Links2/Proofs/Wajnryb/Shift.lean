/-
The lantern relation one hole on.
-/
import Canon.Lemmas.Links2.Proofs.Wajnryb.Lantern
import Mathlib.Tactic.IntervalCases

/-!
# The lantern relation one hole on

The curves of Humphries and the outer boundary circle of the lantern give a second configuration of
the same kind: the circle round one more hole takes the part of the curve `0`, the curve `0` that of
the curve `1`, and the chain moves on by two. If the first configuration satisfies the braid
relations and the lantern relation, so does the second.

## Main definition

* `Published2.Links.Wajnryb.shift`: the second configuration.

## Main results

* `Published2.Links.Wajnryb.hasPattern_shift`: it satisfies the braid relations.
* `Published2.Links.Wajnryb.lantern_shift`: it satisfies the lantern relation.
-/

open FreeGroup (of lift)
open Surface.Wajnryb

namespace Published2.Links.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G} {n : ℕ}

/-- The braid relations of Humphries' curves, in a shorter list. -/
theorem hasPattern_iff_chain : HasPattern (pattern n) x ↔
    (∀ i, 1 ≤ i → i + 1 ≤ n → x i * x (i + 1) * x i = x (i + 1) * x i * x (i + 1)) ∧
      (∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ n → Commute (x i) (x j)) ∧
        (4 ≤ n → x 0 * x 4 * x 0 = x 4 * x 0 * x 4) ∧
          ∀ i, 1 ≤ i → i ≠ 4 → i ≤ n → Commute (x 0) (x i) := by
  rw [hasPattern_iff]
  constructor
  · intro h
    refine ⟨fun i hi hn => (h i (by omega) _ hn).1 (.inl ⟨hi, rfl⟩), fun i j hi hij hj =>
      (h i (by omega) j hj).2 (by simp only [Surface.humphriesMeets]; omega), fun hn =>
      (h 0 (by omega) 4 hn).1 (by simp [Surface.humphriesMeets]), fun i hi hi4 hn =>
      (h 0 (by omega) i hn).2 (by simp only [Surface.humphriesMeets]; omega)⟩
  · rintro ⟨h1, h2, h3, h4⟩ i hi j hj
    constructor
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [h1 i h hj, (h1 j h hi).symm, h3 hj, (h3 hi).symm]
    · simp only [Surface.humphriesMeets]
      intro h
      rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Commute.refl _
      · exact h4 j hj0 (by omega) hj
      · exact (h4 i hi0 (by omega) hi).symm
      · rcases lt_trichotomy i j with hij | rfl | hij
        · exact h2 i j hi0 (by omega) hj
        · exact Commute.refl _
        · exact (h2 j i hj0 (by omega) hi).symm

/-- Fewer curves satisfy the relations. -/
theorem HasPattern.mono {k : ℕ} (hx : HasPattern (pattern n) x) (hk : k ≤ n) :
    HasPattern (pattern k) x :=
  hasPattern_iff.2 fun i hi j hj => hasPattern_iff.1 hx i (hi.trans hk) j (hj.trans hk)

/-- The words of the lantern are natural. -/
theorem lift_lanternWord (k : Fin 3) : lift x (lanternWord of k) = lanternWord x k := by
  rw [map_lanternWord, lift_comp_of]

/-- What commutes with the curves `0, …, 5` commutes with the inner curves of the lantern. -/
theorem commute_lanternWord {u : G} (h : ∀ a ≤ 5, Commute u (x a)) :
    Commute u (lanternWord x 0) ∧ Commute u (lanternWord x 1) := by
  constructor <;> simp only [lanternWord, shiftMover, skipMover, Matrix.cons_val] <;>
    repeat first | exact h _ (by omega) | apply Commute.mul_right | apply Commute.inv_right

section

variable (hx : HasPattern (pattern n) x) (hn : 6 ≤ n)
  (hl : x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2)
include hx hn

/-- The outer boundary circle braids with the sixth curve. -/
theorem braid_wide : lanternWord x 2 * x 6 * lanternWord x 2 = x 6 * lanternWord x 2 * x 6 := by
  have h := (hx.mono hn).lift_eq (k := 100) (w := lanternWord of 2 * of 6 * lanternWord of 2)
    (w' := of 6 * lanternWord of 2 * of 6) (by decide +kernel)
  simpa only [map_mul, lift_lanternWord, FreeGroup.lift_apply_of] using h

include hl in
/-- The outer boundary circle commutes with the other curves. -/
theorem commute_wide {i : ℕ} (hi : i ≠ 6) (hin : i ≤ n) : Commute (lanternWord x 2) (x i) := by
  have he : lanternWord x 2 = (x 1 * x 3 * x 5)⁻¹ * (x 0 * lanternWord x 1 * lanternWord x 0) := by
    rw [hl, inv_mul_cancel_left]
  rcases Nat.lt_or_ge i 7 with h7 | h7
  · have key (w : FreeGroup ℕ) (hw : lift x w = lanternWord x 2)
        (h : vanishes (pattern 6) 100 (w * of i * (of i * w)⁻¹).toWord = true) :
        Commute (lanternWord x 2) (x i) := by
      have := (hx.mono hn).lift_eq h
      simp only [map_mul, hw, FreeGroup.lift_apply_of] at this
      exact this
    have h1 : lift x ((of 1 * of 3 * of 5)⁻¹ * (of 0 * lanternWord of 1 * lanternWord of 0)) =
        lanternWord x 2 := by
      simpa only [map_mul, map_inv, lift_lanternWord, FreeGroup.lift_apply_of] using he.symm
    interval_cases i
    · exact key _ (lift_lanternWord 2) (by decide +kernel)
    · exact key _ h1 (by decide +kernel)
    · exact key _ (lift_lanternWord 2) (by decide +kernel)
    · exact key _ (lift_lanternWord 2) (by decide +kernel)
    · exact key _ (lift_lanternWord 2) (by decide +kernel)
    · exact key _ (lift_lanternWord 2) (by decide +kernel)
    · exact absurd rfl hi
  · have h (a : ℕ) (ha : a ≤ 5) : Commute (x i) (x a) :=
      (hasPattern_iff.1 hx i hin a (by omega)).2 (by simp only [Surface.humphriesMeets]; omega)
    obtain ⟨h0, h1⟩ := commute_lanternWord h
    rw [he]
    exact ((((h 1 (by omega)).mul_right (h 3 (by omega))).mul_right
      (h 5 le_rfl)).inv_right.mul_right (((h 0 (by omega)).mul_right h1).mul_right h0)).symm

end

/-- The configuration one hole on: the outer boundary circle of the lantern, the curve `0` and the
chain from its fourth curve on. -/
def shift (x : ℕ → G) : ℕ → G
  | 0 => lanternWord x 2
  | 1 => x 0
  | i + 2 => x (i + 4)

/-- **The configuration one hole on satisfies the braid relations.** -/
theorem hasPattern_shift (hx : HasPattern (pattern (n + 2)) x) (hn : 4 ≤ n)
    (hl : x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2) :
    HasPattern (pattern n) (shift x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hasPattern_iff_chain.1 hx
  refine hasPattern_iff_chain.2 ⟨?_, ?_, fun _ => braid_wide hx (by omega), ?_⟩
  · rintro (_ | _ | i) hi hin
    · omega
    · exact h3 (by omega)
    · exact h1 (i + 4) (by omega) (by omega)
  · rintro (_ | _ | i) (_ | _ | j) hi hij hj
    any_goals omega
    · exact h4 (j + 4) (by omega) (by omega) (by omega)
    · exact h2 (i + 4) (j + 4) (by omega) (by omega) (by omega)
  · rintro (_ | _ | i) hi hi4 hin
    · omega
    · exact commute_wide hx (by omega) hl (by omega) (by omega)
    · exact commute_wide hx (by omega) hl (by omega) (by omega)

/-- The push of the first hole along the curve `k + 3`. -/
private def push (x : ℕ → G) : ℕ → G
  | 0 => x 3 * (x 0)⁻¹
  | k + 1 => x (k + 3) * x (k + 4) * push x k * (x (k + 3) * x (k + 4))⁻¹

private theorem lift_push (k : ℕ) : lift x (push of k) = push x k := by
  induction k with
  | zero => simp [push]
  | succ k ih => simp [push, ih]

/-- The element that moves the configuration one hole on. -/
private def mover (x : ℕ → G) : G :=
  (push x 5 * push x 3 * push x 1)⁻¹ * (x 1 * x 2 * x 3 * x 4 * x 5 * x 6 * x 7 * x 8) ^ 2

variable (hx : HasPattern (pattern 8) x)
  (hl : x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2)
include hx

/-- The mover moves the chain. -/
private theorem mover_mul {i j : ℕ}
    (h : vanishes (pattern 8) 200 (mover of * of i * (of j * mover of)⁻¹).toWord = true) :
    mover x * x i = x j * mover x := by
  have := hx.lift_eq h
  simpa only [mover, map_mul, map_inv, map_pow, lift_push, FreeGroup.lift_apply_of] using this


include hl in
/-- The third push carries the twist round the second and third holes to the wide one. -/
private theorem push_three_conj :
    lanternWord x 0 * push x 3 = push x 3 * lanternWord x 2 := by
  have h₁ := hx.lift_eq (k := 200) (w := lanternWord of 0 * push of 3)
    (w' := push of 3 * (of 5 * of 6 * (of 5)⁻¹ * (lanternWord of 1 * lanternWord of 0) * of 6 *
      (of 5 * of 6 * (of 5)⁻¹ * (lanternWord of 1 * lanternWord of 0))⁻¹)) (by decide +kernel)
  have hz : HasPattern (pattern 7) (Function.update x 7 (lanternWord x 2)) := by
    obtain ⟨b, c, b₀, c₀⟩ := hasPattern_iff_chain.1 hx
    have hw {i : ℕ} (hi : i ≠ 6) (hi' : i ≤ 8) := commute_wide hx (by omega) hl hi hi'
    refine hasPattern_iff_chain.2 ⟨fun i hi hin => ?_, fun i j hi hij hj => ?_, fun _ => ?_,
      fun i hi hi4 hin => ?_⟩
    · rcases eq_or_ne i 6 with rfl | h6
      · simpa using (braid_wide hx (by omega)).symm
      · simpa [show i ≠ 7 by omega, show i + 1 ≠ 7 by omega] using b i hi (by omega)
    · rcases eq_or_ne j 7 with rfl | h7
      · simpa [show i ≠ 7 by omega] using (hw (i := i) (by omega) (by omega)).symm
      · simpa [show i ≠ 7 by omega, h7] using c i j hi hij (by omega)
    · simpa using b₀ (by omega)
    · rcases eq_or_ne i 7 with rfl | h7
      · simpa using (hw (i := 0) (by omega) (by omega)).symm
      · simpa [h7] using c₀ i hi hi4 (by omega)
  have h₂ := hz.lift_eq (k := 200) (w := of 5 * of 6 * (of 5)⁻¹ * ((of 0)⁻¹ * (of 1 * of 3 * of 5 *
    of 7)) * of 6 * (of 5 * of 6 * (of 5)⁻¹ * ((of 0)⁻¹ * (of 1 * of 3 * of 5 * of 7)))⁻¹)
    (w' := of 7) (by decide +kernel)
  have h₃ : lanternWord x 1 * lanternWord x 0 = (x 0)⁻¹ * (x 1 * x 3 * x 5 * lanternWord x 2) := by
    rw [← hl]; group
  have hv (i : ℕ) (hi : i ≠ 7) : Function.update x 7 (lanternWord x 2) i = x i :=
    Function.update_of_ne hi _ _
  simp only [map_mul, map_inv, lift_push, lift_lanternWord, FreeGroup.lift_apply_of, h₃,
    Function.update_self, hv 0 (by decide), hv 1 (by decide), hv 3 (by decide), hv 5 (by decide),
    hv 6 (by decide)] at h₁ h₂
  rw [h₁, h₂]

include hl in
/-- The twist round the second and third holes commutes with the fifth push. -/
private theorem commute_push_five : Commute (lanternWord x 0) (push x 5) := by
  have h₄ : push x 4 = x 7 * push x 3 * (x 7)⁻¹ * (push x 3)⁻¹ := by
    have := hx.lift_eq (k := 200) (w := push of 4)
      (w' := of 7 * push of 3 * (of 7)⁻¹ * (push of 3)⁻¹) (by decide +kernel)
    simpa only [map_mul, map_inv, lift_push, FreeGroup.lift_apply_of] using this
  have h (i : ℕ) (hi : 7 ≤ i) (hi' : i ≤ 8) : Commute (lanternWord x 0) (x i) :=
    (commute_lanternWord fun a ha => (hasPattern_iff.1 hx i hi' a (by omega)).2
      (by simp only [Surface.humphriesMeets]; omega)).1.symm
  have h₇ : Commute (lanternWord x 2) (x 7) := commute_wide hx (by omega) hl (by omega) (by omega)
  have hp := push_three_conj hx hl
  have h₄' : Commute (lanternWord x 0) (push x 4) := by
    rw [h₄]
    calc lanternWord x 0 * (x 7 * push x 3 * (x 7)⁻¹ * (push x 3)⁻¹)
        = x 7 * (lanternWord x 0 * push x 3) * (x 7)⁻¹ * (push x 3)⁻¹ := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, (h 7 le_rfl (by omega)).eq, mul_assoc (x 7)]
      _ = x 7 * push x 3 * (lanternWord x 2 * (x 7)⁻¹) * (push x 3)⁻¹ := by rw [hp]; group
      _ = x 7 * push x 3 * (x 7)⁻¹ * ((push x 3)⁻¹ * (push x 3 * lanternWord x 2)) *
          (push x 3)⁻¹ := by rw [h₇.inv_right.eq]; group
      _ = _ := by rw [← hp]; group
  exact (((h 7 le_rfl (by omega)).mul_right (h 8 (by omega) le_rfl)).mul_right h₄').mul_right
    ((h 7 le_rfl (by omega)).mul_right (h 8 (by omega) le_rfl)).inv_right

include hl in
/-- The mover carries the curve `0` to the outer boundary circle of the lantern. -/
private theorem mover_mul_zero : mover x * x 0 = lanternWord x 2 * mover x := by
  have h₁ : (x 1 * x 2 * x 3 * x 4 * x 5 * x 6 * x 7 * x 8) ^ 2 * x 0 =
      lanternWord x 0 * (x 1 * x 2 * x 3 * x 4 * x 5 * x 6 * x 7 * x 8) ^ 2 := by
    have := hx.lift_eq (k := 200)
      (w := (of 1 * of 2 * of 3 * of 4 * of 5 * of 6 * of 7 * of 8) ^ 2 * of 0)
      (w' := lanternWord of 0 * (of 1 * of 2 * of 3 * of 4 * of 5 * of 6 * of 7 * of 8) ^ 2)
      (by decide +kernel)
    simpa only [map_mul, map_pow, lift_lanternWord, FreeGroup.lift_apply_of] using this
  have hw (i : ℕ) (hi : i ≠ 6) (hi' : i ≤ 8) : Commute (lanternWord x 2) (x i) :=
    commute_wide hx (by omega) hl hi hi'
  have hw₁ : Commute (lanternWord x 2) (push x 1) := by
    have h34 := (hw 3 (by omega) (by omega)).mul_right (hw 4 (by omega) (by omega))
    exact (h34.mul_right ((hw 3 (by omega) (by omega)).mul_right
      (hw 0 (by omega) (by omega)).inv_right)).mul_right h34.inv_right
  have hO : lanternWord x 0 * (push x 5 * push x 3 * push x 1) =
      push x 5 * push x 3 * push x 1 * lanternWord x 2 := by
    rw [← mul_assoc, ← mul_assoc, (commute_push_five hx hl).eq, mul_assoc (push x 5),
      push_three_conj hx hl, mul_assoc, mul_assoc (push x 3), hw₁.eq]
    simp only [mul_assoc]
  rw [mover, mul_assoc, h₁, inv_mul_eq_iff_eq_mul, ← mul_assoc _ (lanternWord x 2), ← hO]
  group

omit hx in
/-- **The configuration one hole on satisfies the lantern relation.** -/
theorem lantern_shift (hx : HasPattern (pattern 8) x)
    (hl : x 0 * lanternWord x 1 * lanternWord x 0 = x 1 * x 3 * x 5 * lanternWord x 2) :
    shift x 0 * lanternWord (shift x) 1 * lanternWord (shift x) 0 =
      shift x 1 * shift x 3 * shift x 5 * lanternWord (shift x) 2 := by
  have hf {i : ℕ} {a : G} (h : mover x * x i = a * mover x) : MulAut.conj (mover x) (x i) = a := by
    rw [MulAut.conj_apply, h, mul_inv_cancel_right]
  have h₀ : MulAut.conj (mover x) (x 0) = shift x 0 := hf (mover_mul_zero hx hl)
  have h₁ : MulAut.conj (mover x) (x 1) = shift x 1 := hf (mover_mul hx (by decide +kernel))
  have h₂ : MulAut.conj (mover x) (x 2) = shift x 2 := hf (mover_mul hx (by decide +kernel))
  have h₃ : MulAut.conj (mover x) (x 3) = shift x 3 := hf (mover_mul hx (by decide +kernel))
  have h₄ : MulAut.conj (mover x) (x 4) = shift x 4 := hf (mover_mul hx (by decide +kernel))
  have h₅ : MulAut.conj (mover x) (x 5) = shift x 5 := hf (mover_mul hx (by decide +kernel))
  have h₆ : MulAut.conj (mover x) (x 6) = shift x 6 := hf (mover_mul hx (by decide +kernel))
  have h := congrArg (MulAut.conj (mover x)) hl
  simp only [lanternWord, shiftMover, skipMover, widenMover, Matrix.cons_val, map_mul, map_inv, h₀,
    h₁, h₂, h₃, h₄, h₅, h₆] at h ⊢
  exact h

end Published2.Links.Wajnryb
