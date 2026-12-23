/-
Reversing the directions of some components of a tangle.
-/
import Canon.Knot.BalancedTangle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Reversing components of a tangle

The components of a balanced tangle may be run through backwards without changing its points.  So a
tangle whose arcs all join the two end discs may be oriented upwards.

## Main results

* `FurtherTheorems.BraidDetection.exists_reversed`: some components run through backwards.
* `FurtherTheorems.BraidDetection.exists_isUpwardOriented`: the upward orientation.
-/

open Set Knot
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c : ℕ}

/-- The parameter of an arc, run through backwards if the flag is set. -/
def turn (b : Bool) (t : ℝ) : ℝ := bif b then 1 - t else t

/-- The turned parameters stay in the unit interval. -/
theorem turn_mem (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : turn b t ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ht
  · exact ⟨by simpa [turn] using ht.2, by simpa [turn] using ht.1⟩

/-- The turned inner parameters stay in the open unit interval. -/
theorem turn_mem_Ioo (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : turn b t ∈ Ioo (0 : ℝ) 1 := by
  cases b
  · exact ht
  · exact ⟨by simpa [turn] using ht.2, by simpa [turn] using ht.1⟩

/-- Turning twice gives back the parameter. -/
theorem turn_turn (b : Bool) (t : ℝ) : turn b (turn b t) = t := by
  cases b <;> simp [turn]

/-- The ends of the unit interval are turned into one another. -/
theorem turn_end (b b' : Bool) : turn b (bif b' then 1 else 0) = bif xor b b' then 1 else 0 := by
  cases b <;> cases b' <;> simp [turn]

/-- The parameter of a closed component, run through backwards if the flag is set. -/
def back (b : Bool) (t : ℝ) : ℝ := bif b then -t else t

/-- The sign of a direction. -/
def sign (b : Bool) : ℝ := bif b then -1 else 1

/-- Signs do not vanish. -/
theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by
  cases b <;> simp [sign]

/-- The velocity of a curve run through backwards. -/
theorem deriv_comp_turn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (b : Bool)
    (t : ℝ) : deriv (fun t => f (turn b t)) t = sign b • deriv f (turn b t) := by
  cases b
  · exact (one_smul ℝ _).symm
  · exact (deriv_comp_const_sub (f := f) 1 t).trans (neg_one_smul ℝ _).symm

/-- The velocity of a closed curve run through backwards. -/
theorem deriv_comp_back {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (b : Bool)
    (t : ℝ) : deriv (fun t => f (back b t)) t = sign b • deriv f (back b t) := by
  cases b
  · exact (one_smul ℝ _).symm
  · exact (deriv_comp_neg f t).trans (neg_one_smul ℝ _).symm

/-- Equal points of closed components have equal parameters up to whole numbers. -/
theorem circle_eq (T : BalancedTangle n c) {j j' : Fin c} {s t : ℝ}
    (h : T.circle j s = T.circle j' t) : j = j' ∧ ∃ k : ℤ, s - t = k := by
  have hf : ∀ l u, T.circle l (Int.fract u) = T.circle l u := fun l u => by
    rw [← Int.self_sub_floor, ← mul_one (⌊u⌋ : ℝ), (T.circle_periodic l).sub_int_mul_eq]
  obtain ⟨hj, hst⟩ := T.circle_injective j j' _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ((hf j s).trans (h.trans (hf j' t).symm))
  refine ⟨hj, ⌊s⌋ - ⌊t⌋, ?_⟩
  rw [Int.fract, Int.fract] at hst
  push_cast
  linarith

/-- **Some components of a tangle run through backwards.** -/
theorem exists_reversed (T : BalancedTangle n c) (ρ : Fin n → Bool) (κ : Fin c → Bool) :
    ∃ S : BalancedTangle n c, (∀ i, S.arc i = fun t => T.arc i (turn (ρ i) t)) ∧
      (∀ j, S.circle j = fun t => T.circle j (back (κ j) t)) ∧ S.carrier = T.carrier := by
  have hturn : ∀ b, ContDiff ℝ ∞ (turn b) := fun b => by
    cases b
    exacts [contDiff_id, contDiff_const.sub contDiff_id]
  have hback : ∀ b, ContDiff ℝ ∞ (back b) := fun b => by
    cases b
    exacts [contDiff_id, contDiff_neg]
  have hinj : ∀ b t t', turn b t = turn b t' → t = t' := fun b t t' h => by
    rw [← turn_turn b t, h, turn_turn]
  have hend : ∀ i b b', T.arc i (turn b (bif b' then 1 else 0)) ∈ endDiscs ∧
      (deriv (T.arc i) (turn b (bif b' then 1 else 0))).2 ≠ 0 := fun i b b' => by
    rw [turn_end]
    cases xor b b'
    exacts [⟨T.arc_zero_mem i, T.arc_zero_transverse i⟩, ⟨T.arc_one_mem i, T.arc_one_transverse i⟩]
  refine ⟨{
      arc := fun i t => T.arc i (turn (ρ i) t)
      circle := fun j t => T.circle j (back (κ j) t)
      arc_contDiff := fun i => (T.arc_contDiff i).comp (hturn (ρ i))
      circle_contDiff := fun j => (T.circle_contDiff j).comp (hback (κ j))
      circle_periodic := fun j t => by
        cases κ j
        · exact T.circle_periodic j t
        · show T.circle j (-(t + 1)) = T.circle j (-t)
          rw [← T.circle_periodic j (-(t + 1))]
          congr 1
          ring
      arc_deriv_ne_zero := fun i t ht => by
        rw [deriv_comp_turn]
        exact smul_ne_zero (sign_ne_zero _) (T.arc_deriv_ne_zero i _ (turn_mem _ ht))
      circle_deriv_ne_zero := fun j t => by
        rw [deriv_comp_back]
        exact smul_ne_zero (sign_ne_zero _) (T.circle_deriv_ne_zero j _)
      arc_injective := fun i i' t ht t' ht' h => by
        obtain ⟨rfl, h'⟩ := T.arc_injective i i' _ (turn_mem _ ht) _ (turn_mem _ ht') h
        exact ⟨rfl, hinj _ _ _ h'⟩
      circle_injective := fun j j' t ht t' ht' h => by
        obtain ⟨rfl, k, hk⟩ := circle_eq T h
        refine ⟨rfl, ?_⟩
        have h1 : |t - t'| < 1 := abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
        have h2 : |t - t'| = |(k : ℝ)| := by
          rw [← hk]
          cases κ j
          · rfl
          · rw [← abs_neg]
            congr 1
            simp only [back, cond_true]
            ring
        rw [h2] at h1
        have h3 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
        rw [h3, Int.cast_zero, abs_zero, abs_eq_zero, sub_eq_zero] at h2
        exact h2
      arc_ne_circle := fun i j t ht t' => T.arc_ne_circle i j _ (turn_mem _ ht) _
      arc_mem_openCylinder := fun i t ht => T.arc_mem_openCylinder i _ (turn_mem_Ioo _ ht)
      circle_mem_openCylinder := fun j t => T.circle_mem_openCylinder j _
      arc_zero_mem := fun i => (hend i (ρ i) false).1
      arc_one_mem := fun i => (hend i (ρ i) true).1
      arc_zero_transverse := fun i => by
        rw [deriv_comp_turn, Prod.smul_snd]
        exact smul_ne_zero (sign_ne_zero _) (hend i (ρ i) false).2
      arc_one_transverse := fun i => by
        rw [deriv_comp_turn, Prod.smul_snd]
        exact smul_ne_zero (sign_ne_zero _) (hend i (ρ i) true).2
      balanced := ?_ }, fun _ => rfl, fun _ => rfl, ?_⟩
  · have he : Function.Involutive fun p : Fin n × Bool => (p.1, xor (ρ p.1) p.2) := fun p => by
      simp
    simp only [turn_end]
    exact (ncard_preimage_of_injective_subset_range he.injective
      (by rw [he.surjective.range_eq]; exact subset_univ _)).trans T.balanced
  · refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (iUnion_congr fun j => ?_)
    · show (fun t => T.arc i (turn (ρ i) t)) '' _ = _
      rw [← image_image (T.arc i)]
      congr 1
      exact Subset.antisymm (image_subset_iff.2 fun t ht => turn_mem _ ht)
        fun t ht => ⟨turn (ρ i) t, turn_mem _ ht, turn_turn _ _⟩
    · have hs : Function.Surjective (back (κ j)) := by
        cases κ j
        exacts [Function.surjective_id, neg_surjective]
      exact hs.range_comp (T.circle j)

/-- **A tangle whose arcs join the two end discs may be oriented upwards.** -/
theorem exists_isUpwardOriented (T : BalancedTangle n c) (h : ∀ i, (T.arc i 0).2 ≠ (T.arc i 1).2) :
    ∃ S : BalancedTangle n c, S.IsUpwardOriented ∧ S.carrier = T.carrier := by
  classical
  obtain ⟨S, hS, -, hcar⟩ := exists_reversed T (fun i => decide ((T.arc i 0).2 = 1)) fun _ => false
  refine ⟨S, fun i => ?_, hcar⟩
  simp only [hS]
  rcases (T.arc_zero_mem i).2 with h0 | h0 <;> rcases (T.arc_one_mem i).2 with h1 | h1
  · exact absurd (h0.trans h1.symm) (h i)
  · simp [turn, show (T.arc i 0).2 = 0 from h0, show (T.arc i 1).2 = 1 from h1]
  · simp [turn, show (T.arc i 0).2 = 1 from h0, show (T.arc i 1).2 = 0 from h1]
  · exact absurd (h0.trans h1.symm) (h i)

end FurtherTheorems.BraidDetection

end
