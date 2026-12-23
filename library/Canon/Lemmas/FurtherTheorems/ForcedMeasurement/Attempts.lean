/-
Bounds for a forced measurement from the probability of success of one attempt.
-/
import Canon.Lemmas.Anyon.TeleportAttempt

/-!
# Attempts of a forced measurement

A forced measurement measures the wanted pair and, after a failure, the other pair, and so on. Let
`S e v` say that the unnormalised state `v` was left by the outcome `e` of the other pair. If an
attempt from such a state succeeds with probability at least `r`, then the first `N` attempts all
fail with probability at most `(1 - r)^N`.

## Main results

* `FurtherTheorems.ForcedMeasurement.notHaltedWeight_le`: the bound for `N` failures.
* `FurtherTheorems.ForcedMeasurement.reached_finalState`: where the protocol stands before an attempt.
* `FurtherTheorems.ForcedMeasurement.expectedSteps_eq`: the mean number of attempts as a sum of
  probabilities of failure.
-/

universe v u w

open CategoryTheory TensorCat
open Anyon Anyon.AdaptiveProtocol

namespace FurtherTheorems.ForcedMeasurement

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]
variable {V : Type w} [AddCommGroup V] [Module ℂ V] {normSq : V → ℝ} {ip : V → V → ℂ}
  {act : Bool → SimpleClass C → V → V} {S : SimpleClass C → V → Prop}

/-- If every attempt from a state left by the other pair succeeds with probability at least `r`,
the weight of `N` failed attempts is at most `(1 - r)^N` of the whole. -/
theorem notHaltedWeight_le [Fintype (SimpleClass C)] {r : ℝ} (hr : r ≤ 1) (h0 : normSq 0 = 0)
    (hsum : ∀ b v, ∑ c, normSq (act b c v) = normSq v)
    (hstep : ∀ e v, S e v → ∀ f e', S e' (act false e' (act true f v)))
    (hvac : ∀ e v, S e v → r * normSq v ≤ normSq (act true (SimpleClass.unit ℂ C) v)) :
    ∀ (N : ℕ) (e : SimpleClass C) (v : V), S e v →
      notHaltedWeight normSq act (forcedMeasurement C) (2 * N) v ≤ (1 - r) ^ N * normSq v
  | 0, _, v, _ => by simp [notHaltedWeight, applyHistory, forcedMeasurement]
  | N + 1, e, v, hv => by
    classical
    set z₀ := SimpleClass.unit ℂ C
    have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, notHaltedWeight_succ h0,
      show (forcedMeasurement C).next [] = some true by simp [forcedMeasurement],
      Option.elim_some]
    have hterm : ∀ f, notHaltedWeight normSq act ((forcedMeasurement C).afterFirst f) (2 * N + 1)
        (act true f v) ≤ if f = z₀ then 0 else (1 - r) ^ N * normSq (act true f v) := by
      intro f
      rw [notHaltedWeight_succ h0]
      by_cases hf : f = z₀
      · simp [forcedMeasurement, AdaptiveProtocol.afterFirst, hf, z₀]
      rw [show ((forcedMeasurement C).afterFirst f).next [] = some false by
          simpa [forcedMeasurement, AdaptiveProtocol.afterFirst, z₀] using hf,
        Option.elim_some, if_neg hf]
      simp only [forcedMeasurement_afterFirst (C := C)]
      calc _ ≤ ∑ o, (1 - r) ^ N * normSq (act false o (act true f v)) :=
          Finset.sum_le_sum fun o _ => notHaltedWeight_le hr h0 hsum hstep hvac N o _
            (hstep e v hv f o)
        _ = _ := by rw [← Finset.mul_sum, hsum]
    refine (Finset.sum_le_sum fun f _ => hterm f).trans ?_
    have hs := hsum true v
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr' N)
    rw [Finset.filter_ne', ← sub_nonneg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)] at hs
    linarith [hvac e v hv]

/-- After a possible record before an attempt the state is a unit state left by the last outcome
of the other pair on record, or by the outcome `e` of the start. -/
theorem reached_finalState (hpos : ∀ v, 0 ≤ normSq v)
    (hsmul : ∀ (c : ℂ) v, normSq (c • v) = ‖c‖ ^ 2 * normSq v)
    (hact : ∀ m o (c : ℂ) v, act m o (c • v) = c • act m o v)
    (hproj : ∀ m o v, (ip v (act m o v)).re = normSq (act m o v))
    (hstep : ∀ e v, S e v → ∀ (c : ℂ) f e', S e' (c • act false e' (act true f v))) :
    ∀ (h : List (SimpleClass C)) (e : SimpleClass C) (v : V), S e v → normSq v = 1 →
      (forcedMeasurement C).next h = some true →
      0 < (forcedMeasurement C).probability ip act h v →
      S (h.getLast?.getD e) ((forcedMeasurement C).finalState ip act h v) ∧
        normSq ((forcedMeasurement C).finalState ip act h v) = 1
  | [], _, _, hs, hu, _, _ => ⟨hs, hu⟩
  | [o], _, _, _, _, hn, _ => by
    by_cases ho : o = SimpleClass.unit ℂ C <;> simp [forcedMeasurement, ho] at hn
  | f :: o :: h, e, v, hs, hu, hn, hp => by
    have hf : f ≠ SimpleClass.unit ℂ C := fun hf => by
      simp [AdaptiveProtocol.probability, AdaptiveProtocol.afterFirst, forcedMeasurement, hf]
        at hp
    have h2 : ((forcedMeasurement C).afterFirst f).next [] = some false := by
      simp [forcedMeasurement, AdaptiveProtocol.afterFirst, hf]
    have h1 : (forcedMeasurement C).next [] = some true := by simp [forcedMeasurement]
    simp only [AdaptiveProtocol.probability, AdaptiveProtocol.finalState, h1, h2,
      Option.elim_some, forcedMeasurement_afterFirst (C := C)] at hp ⊢
    have unit : ∀ {b : Bool} {c : SimpleClass C} {v : V},
        0 < outcomeProbability ip (act b c) v → normSq (postMeasurement ip (act b c) v) = 1 := by
      intro b c v hv
      rw [outcomeProbability, hproj] at hv
      rw [postMeasurement, outcomeProbability, hproj, hsmul, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
    have nn : ∀ (b : Bool) (c : SimpleClass C) (v : V), 0 ≤ outcomeProbability ip (act b c) v :=
      fun b c v => by rw [outcomeProbability, hproj]; exact hpos _
    have hp1 := (nn true f v).lt_of_ne fun h0 => by rw [← h0, zero_mul] at hp; exact hp.false
    have hp' := pos_of_mul_pos_right hp hp1.le
    have hp2 := (nn false o _).lt_of_ne fun h0 => by rw [← h0, zero_mul] at hp'; exact hp'.false
    have hnext : (forcedMeasurement C).next h = some true := by
      rw [← forcedMeasurement_afterFirst (C := C) f o]; exact hn
    have hst : S o (postMeasurement ip (act false o) (postMeasurement ip (act true f) v)) := by
      simp only [postMeasurement, hact, smul_smul]
      exact hstep e v hs _ f o
    have := reached_finalState hpos hsmul hact hproj hstep h o _ hst (unit hp2) hnext
      (pos_of_mul_pos_right hp' hp2.le)
    cases h with
    | nil => exact this
    | cons x l =>
      simp only [List.getLast?_cons, Option.getD_some] at this ⊢
      exact this

/-- The mean number of attempts is the sum over `N` of the probabilities that the first `N` attempts
all fail. -/
theorem expectedSteps_eq (ip : V → V → ℂ) (act : Bool → SimpleClass C → V → V) (v : V) :
    (forcedMeasurement C).expectedSteps ip act v (· = true) =
      ∑' N : ℕ, ENNReal.ofReal ((forcedMeasurement C).notHaltedProbability ip act (2 * N) v) := by
  have hset : ∀ n, {h : List (SimpleClass C) | h.length = n ∧
      ∃ m ∈ (forcedMeasurement C).next h, m = true} =
      if Even n then {h | h.length = n ∧ ((forcedMeasurement C).next h).isSome} else ∅ :=
    fun n => by
      ext h
      split_ifs with he <;> rw [Nat.even_iff] at he <;>
        simp +contextual [forcedMeasurement, he]
  rw [AdaptiveProtocol.expectedSteps]
  simp only [hset]
  rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).tsum_eq fun n hn => ?_]
  · simp only [even_two_mul, if_true, AdaptiveProtocol.notHaltedProbability]
  · by_contra h
    have hodd : ¬ Even n := fun ⟨k, hk⟩ => h ⟨k, by simp; omega⟩
    simp [hodd] at hn

end FurtherTheorems.ForcedMeasurement
