/-
The edges of the parallel plat datum of a braid word on the round turn.
-/
import Canon.Lemmas.Kontsevich.Plat.ParallelDatum
import Canon.Lemmas.Kontsevich.Plat.CapTrack

/-!
# The edges of the parallel plat datum on the round turn

All tips of the parallel plat datum `Kontsevich.Plat.parallelDatum w c` of a braid word are at
the heights `±2`, and every pair of places is `k - 2i`, `k + 2i`.  Hence an edge of its picture
is, at the height `t`, at the position of its strand with the imaginary part multiplied by the
sum of the profiles of the cup below and of the cap above minus one.  At the height `-2 cos θ`
of a round turn this factor is the track `Kontsevich.Plat.capTrack θ` on the ascending half and
its opposite on the descending half.

## Main statements

* `Kontsevich.Plat.parallelDatum_pos_of_even`, `Kontsevich.Plat.parallelDatum_pos_of_odd`: the
  edges of the parallel datum at any height.
* `Kontsevich.Plat.parallelDatum_pos_even`, `Kontsevich.Plat.parallelDatum_pos_odd`: the edges
  of the parallel datum at the heights of a round turn.
-/

noncomputable section

namespace Kontsevich

namespace Plat

open Braid StrandChord.Plat

variable {n : ℕ}

/-- The two places of a pair of the parallel datum: the even place is `4i` below the odd
place. -/
theorem parallelDatum_x_even_sub_x_odd (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ)
    (a : Fin n) :
    (parallelDatum w c).x (even a) - (parallelDatum w c).x (odd a) = -(4 * Complex.I) := by
  change (((slot (even a) : Fin n) : ℕ) : ℂ) + Datum.shiftVec 2 (even a) -
    ((((slot (odd a) : Fin n) : ℕ) : ℂ) + Datum.shiftVec 2 (odd a)) = _
  rw [slot_even, slot_odd]
  unfold Datum.shiftVec
  rw [if_pos (val_even_mod_two a), if_neg (by rw [val_odd_mod_two]; exact one_ne_zero)]
  push_cast
  ring

/-- **The ascending edges of the parallel datum.**  At the height `t` the edge from the bottom
place of the pair `a` is at the mirror image of the point of the strand of the word from `a` at
the depth `c t`, moved by `-2i` times the sum of the profiles of the cup below and the cap above
minus one. -/
theorem parallelDatum_pos_of_even (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) (a : Fin n)
    (t : ℝ) :
    (parallelDatum w c).pos (even a) t =
      (starRingEnd ℂ) (strand w a (c t)) -
        ((2 * (capProfile (t + 2) + capProfile (2 - t) - 1) : ℝ) : ℂ) * Complex.I := by
  have hτ : (parallelDatum w c).τ (even a) = even (strandPerm w a) := evenPerm_even _ a
  have hZ : (parallelDatum w c).Z (even a) t =
      (starRingEnd ℂ) (strand w a (c t)) - 2 * Complex.I := by
    rw [parallelDatum_Z_of_even w c (val_even_mod_two a), slot_even]
    unfold Datum.shiftVec
    rw [if_pos (val_even_mod_two a)]
    push_cast
    ring
  unfold Datum.pos
  rw [hτ, partner_even, partner_even, parallelDatum_x_even_sub_x_odd,
    parallelDatum_x_even_sub_x_odd, hZ]
  change _ + ((capProfile (t + 2) : ℂ) - 1) * _ + ((capProfile (2 - t) : ℂ) - 1) * _ = _
  push_cast
  ring

/-- **The descending edges of the parallel datum.**  At the height `t` the edge from the top
place of the pair `k` is at `k` moved by `2i` times the sum of the profiles of the cup below and
the cap above minus one. -/
theorem parallelDatum_pos_of_odd (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) (k : Fin n)
    (t : ℝ) :
    (parallelDatum w c).pos (odd k) t =
      ((k : ℕ) : ℂ) +
        ((2 * (capProfile (t + 2) + capProfile (2 - t) - 1) : ℝ) : ℂ) * Complex.I := by
  have hτ : (parallelDatum w c).τ (odd k) = odd k := evenPerm_odd _ k
  have hx : (parallelDatum w c).x (odd k) = ((k : ℕ) : ℂ) + 2 * Complex.I := by
    change (((slot (odd k) : Fin n) : ℕ) : ℂ) + Datum.shiftVec 2 (odd k) = _
    rw [slot_odd]
    unfold Datum.shiftVec
    rw [if_neg (by rw [val_odd_mod_two]; exact one_ne_zero)]
    push_cast
    ring
  have hd : (parallelDatum w c).x (odd k) - (parallelDatum w c).x (even k) = 4 * Complex.I := by
    rw [← neg_sub, parallelDatum_x_even_sub_x_odd, neg_neg]
  unfold Datum.pos
  rw [hτ, partner_odd, hd, parallelDatum_Z_of_odd w c (val_odd_mod_two k), hx]
  change _ + ((capProfile (t + 2) : ℂ) - 1) * _ + ((capProfile (2 - t) : ℂ) - 1) * _ = _
  push_cast
  ring

/-- **The ascending edges of the parallel datum on the round turn.**  At the height `-2 cos θ`
of the ascending half of the turn, the edge from the bottom place of the pair `a` is at the
mirror image of the point of the strand of the word, moved by `-2i` times the track. -/
theorem parallelDatum_pos_even (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) (a : Fin n)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    (parallelDatum w c).pos (even a) (-(2 * Real.cos θ)) =
      (starRingEnd ℂ) (strand w a (c (-(2 * Real.cos θ)))) -
        ((2 * capTrack θ : ℝ) : ℂ) * Complex.I := by
  rw [parallelDatum_pos_of_even, capTrack_of_mem_Icc_zero_pi hθ,
    show -(2 * Real.cos θ) + 2 = 2 - 2 * Real.cos θ by ring,
    show 2 - -(2 * Real.cos θ) = 2 + 2 * Real.cos θ by ring]

/-- **The descending edges of the parallel datum on the round turn.**  At the height
`-2 cos θ` of the descending half of the turn, the edge from the top place of the pair `k` is at
`k` moved by `-2i` times the track, which is negative there. -/
theorem parallelDatum_pos_odd (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) (k : Fin n)
    {θ : ℝ} (hθ : θ ∈ Set.Icc Real.pi (2 * Real.pi)) :
    (parallelDatum w c).pos (odd k) (-(2 * Real.cos θ)) =
      ((k : ℕ) : ℂ) - ((2 * capTrack θ : ℝ) : ℂ) * Complex.I := by
  rw [parallelDatum_pos_of_odd, capTrack_of_mem_Icc_pi_two_pi hθ,
    show -(2 * Real.cos θ) + 2 = 2 - 2 * Real.cos θ by ring,
    show 2 - -(2 * Real.cos θ) = 2 + 2 * Real.cos θ by ring]
  push_cast
  ring

end Plat

end Kontsevich

end
