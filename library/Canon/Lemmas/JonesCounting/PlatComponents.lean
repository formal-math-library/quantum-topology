/-
The number of components of a plat closure: it is positive, and its parity is found by the pass
over the letters that computes the phase.
-/
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.JonesCounting.ExactValue

/-!
# The number of components of a plat closure

For the plat closure of a braid word on `2n` strands the number of components is known without
following the strands in two cases used by the reductions of the Jones polynomial at roots of
unity.

* `JonesCounting.numComponentsB_platClosure_pos`: for `n ≥ 1` the plat closure has a component.
* `JonesCounting.numComponentsB_platClosure_mod_two`: for a word whose strands come back to
  their positions, the number of components has the parity of
  `n + phaseExponent 3 n W / 6`, where `W` is the word with its letters as numbers.

The parity is that of `Diagram.PD.IsPlanar.numCircles_parity` at the state that smooths no
crossing to its `B`-side: its circles are those of the plat closure of the word of the letters
with the flag `false` in the Temperley–Lieb generators, `n` plus their number modulo two
(`JonesApproximation.platLoops_mod_two`); a crossing is positive when its flag differs from the
bit that tells whether the strand leaves at both of its ends `0` and `1` or at neither; and at
`r = 3` the exponent `crossingExponent` of a crossing is six times the sum of these two counts.
-/

namespace JonesCounting

open JonesApproximation LinkPoly Diagram

/-- The plat closure of a braid word on `2n` strands, `n ≥ 1`, has at least one component: a
crossing, or else the `n` circles of the caps and the cups. -/
theorem numComponentsB_platClosure_pos {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (2 * n - 1) × Bool)) :
    0 < (Braid.platClosure n w).numComponentsB := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  obtain ⟨hc, hl⟩ := (PD.numComponents_eq_zero_iff _).1 h0
  rcases platClosure_numCrossings_pos_or_loops_pos hn w with h | h <;> omega

/-- At `r = 3` the exponent of the phase of a crossing is six times the number of the
conditions "the flag is `false`" and "the crossing is positive" that hold. -/
theorem crossingExponent_three (flag same : Bool) :
    crossingExponent 3 flag same =
      6 * ((if false = flag then 1 else 0) + if (same != flag) = true then 1 else 0) := by
  cases flag <;> cases same <;> rfl

/-- **The parity of the number of components of a plat closure.** For a braid word on `2n`
strands whose strands come back to their positions, the number of components of the plat
closure has the parity of `n + E / 6`, where `E` is the exponent of the phase at `r = 3` that
the pass over the letters finds. -/
theorem numComponentsB_platClosure_mod_two {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))
    (h : Braid.platPerm (w.map fun x => x.1.val) = 1) :
    (Braid.platClosure n w).numComponentsB % 2 =
      (n + phaseExponent 3 n (natWord w) / 6) % 2 := by
  have hsign : ∀ c : Fin w.length,
      (Braid.platClosure n w).sign (Braid.platOrientation w h) c =
        if ((Braid.platOrientation w h).out (c, 0) == (Braid.platOrientation w h).out (c, 1)) !=
          (w.get c).2 then 1 else -1 := by
    intro c
    unfold PD.sign
    rw [Braid.PlatModel.oddOver_platClosure]
  -- the circles of the state that smooths no crossing to its `B`-side
  have hcirc : (Braid.platClosure n w).numCircles (fun _ => false) =
      Braid.platLoops n (stateWord w fun _ => false) :=
    Braid.numCircles_platClosure_eq_platLoops w _
  have hloops := platLoops_mod_two n (stateWord w fun _ => false)
  have hlen : (stateWord w fun _ => false).length =
      (Finset.univ.filter fun l : (Braid.platClosure n w).Crossing =>
        false = (w.get l).2).card :=
    length_stateWord w fun _ => false
  -- the exponent of the phase at `r = 3`
  have hph : phaseExponent 3 n (natWord w) =
      ∑ c : (Braid.platClosure n w).Crossing, crossingExponent 3 (w.get c).2
        ((Braid.platOrientation w h).out (c, 0) == (Braid.platOrientation w h).out (c, 1)) :=
    phaseExponent_natWord 3 w h
  have hE : phaseExponent 3 n (natWord w) =
      6 * ((stateWord w fun _ => false).length +
        (Finset.univ.filter fun c : (Braid.platClosure n w).Crossing =>
          (Braid.platClosure n w).sign (Braid.platOrientation w h) c = 1).card) := by
    rw [hph, hlen, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [crossingExponent_three, hsign c]
    congr 2
    cases ((Braid.platOrientation w h).out (c, 0) == (Braid.platOrientation w h).out (c, 1)) !=
      (w.get c).2 <;> simp
  have hpar := (Braid.platClosure n w).isPlanar.numCircles_parity (Braid.platOrientation w h)
    fun _ => false
  have hzero : (Finset.univ.filter fun c : (Braid.platClosure n w).Crossing =>
      (fun _ => false : (Braid.platClosure n w).State) c = true).card = 0 := by
    simp
  rw [hzero, hcirc] at hpar
  rw [hE, Nat.mul_div_cancel_left _ (by norm_num : 0 < 6), ← hpar]
  omega

end JonesCounting
