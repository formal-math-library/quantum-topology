/-
The parallel plat datum of a braid word: the plat of the closed braid of the word.
-/
import Canon.Lemmas.Kontsevich.Plat.DatumMoves
import Canon.Lemmas.Kontsevich.Plat.PlatWord
import Canon.Lemmas.Braid.StrandReverse

/-!
# The parallel plat datum of a braid word

The closed braid of a word `w` on `n` strands, with its axis turned into a horizontal position,
is a plat on `2n` strands: the `n` ascending strands run through the braid, and the `n`
descending strands are parallel straight lines behind it.  Its datum is
`Kontsevich.Plat.parallelDatum w c`.  The pair `k` consists of the places `k - 2i` and `k + 2i`;
the ascending strand from the bottom place of the pair `a` is, at the height `t`, at the mirror
image of the point of the strand of `w` from `a` at the depth `c t`, moved by `-2i`, for a clock
`c`; the descending strands stand at the places `k + 2i`; all tips are at the height `2`.  The
permutation of the places moves the even places as `w` permutes its strands and fixes the odd
places (`Kontsevich.Plat.evenPerm`); this is the permutation of the braid of the plat word of
the reversed word.

The clock is a parameter: the datum is a plat datum for every smooth clock that is at most `0`
below the height `-1` and at least the length of the word above the height `1`, in particular
for the linear clock, which runs through the word at constant speed.

## Main definitions

* `Kontsevich.Plat.evenPerm`: the permutation of the places induced by a permutation of the
  pairs on the even places.
* `Kontsevich.Plat.parallelDatum`: the parallel datum of a word and a clock.
* `Kontsevich.Plat.linearClock`: the clock that runs through the word at constant speed.

## Main statements

* `Kontsevich.Plat.slotPerm_evenPerm`: along the plat the pairs follow each other as the
  permutation of the pairs prescribes.
* `Kontsevich.Plat.toPerm_platWord_reverse`: the permutation of the braid of the plat word of
  the reversed word.
* `Kontsevich.Plat.isPlat_parallelDatum`: the conditions of a plat.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open Braid StrandChord.Plat

variable {n : ℕ}

/-! ### The permutation of the places -/

/-- The even place of a pair has an even number. -/
theorem val_even_mod_two (s : Fin n) : ((even s : Fin (2 * n)) : ℕ) % 2 = 0 := by
  rw [val_even]
  omega

/-- The odd place of a pair has an odd number. -/
theorem val_odd_mod_two (s : Fin n) : ((odd s : Fin (2 * n)) : ℕ) % 2 = 1 := by
  rw [val_odd]
  omega

/-- The permutation of the `2n` places that moves the even places as the permutation `σ` moves
the pairs and fixes the odd places. -/
def evenPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2 * n)) where
  toFun := fun j => if (j : ℕ) % 2 = 0 then even (σ (slot j)) else j
  invFun := fun j => if (j : ℕ) % 2 = 0 then even (σ.symm (slot j)) else j
  left_inv := fun j => by
    by_cases h : (j : ℕ) % 2 = 0
    · simp only [h, if_true, val_even_mod_two, slot_even, Equiv.symm_apply_apply,
        even_slot h]
    · simp only [h, if_false]
  right_inv := fun j => by
    by_cases h : (j : ℕ) % 2 = 0
    · simp only [h, if_true, val_even_mod_two, slot_even, Equiv.apply_symm_apply,
        even_slot h]
    · simp only [h, if_false]

/-- The permutation of the places moves the even place of the pair `s` to the even place of the
image of `s`. -/
theorem evenPerm_even (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    evenPerm σ (even s) = even (σ s) := by
  change (if ((even s : Fin (2 * n)) : ℕ) % 2 = 0 then even (σ (slot (even s)))
    else even s) = _
  rw [if_pos (val_even_mod_two s), slot_even]

/-- The permutation of the places moves an even place to the even place of the image of its
pair. -/
theorem evenPerm_of_even (σ : Equiv.Perm (Fin n)) {j : Fin (2 * n)} (h : (j : ℕ) % 2 = 0) :
    evenPerm σ j = even (σ (slot j)) :=
  if_pos h

/-- The permutation of the places fixes the odd places. -/
theorem evenPerm_of_odd (σ : Equiv.Perm (Fin n)) {j : Fin (2 * n)} (h : (j : ℕ) % 2 = 1) :
    evenPerm σ j = j :=
  if_neg (by omega)

/-- The permutation of the places fixes the odd place of every pair. -/
theorem evenPerm_odd (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    evenPerm σ (odd s) = odd s :=
  evenPerm_of_odd σ (val_odd_mod_two s)

/-- The permutation of the places preserves their parity. -/
theorem evenPerm_mod_two (σ : Equiv.Perm (Fin n)) (j : Fin (2 * n)) :
    ((evenPerm σ j : Fin (2 * n)) : ℕ) % 2 = (j : ℕ) % 2 := by
  rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h
  · rw [evenPerm_of_even σ h, val_even_mod_two, h]
  · rw [evenPerm_of_odd σ h]

/-- Along the plat of the permutation of the places induced by `σ`, the pairs follow each other
as `σ` prescribes. -/
theorem slotPerm_evenPerm (σ : Equiv.Perm (Fin n)) : slotPerm (evenPerm σ) = σ := by
  ext s
  rw [slotPerm_apply (evenPerm_mod_two σ)]
  unfold rho
  rw [evenPerm_even, partner_even,
    (Equiv.symm_apply_eq _).2 (evenPerm_odd σ (σ s)).symm, slot_odd]

/-- The permutation of the braid of the plat word of the reversed word moves the even places as
the word permutes its strands and fixes the odd places. -/
theorem toPerm_platWord_reverse (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk (platWord w.reverse))) =
      evenPerm (strandPerm w) := by
  have hw : BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w.reverse)) = strandPerm w := by
    have h := strandPerm_eq_toPerm_inv w.reverse
    rw [strandPerm_reverse, inv_inj] at h
    exact h.symm
  ext j
  rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h
  · have hj : (j : ℕ) = 2 * ((slot j : Fin n) : ℕ) := by
      change (j : ℕ) = 2 * ((j : ℕ) / 2)
      omega
    rw [toPerm_platWord_even w.reverse (slot j) hj, hw, evenPerm_of_even _ h]
    rfl
  · rw [toPerm_platWord_odd w.reverse h, evenPerm_of_odd _ h]

/-! ### The parallel datum -/

/-- The parallel plat datum of the word `w` on `n` strands with the clock `c`: the pair `k`
consists of the places `k - 2i` and `k + 2i`; the ascending strand from the bottom place of the
pair `a` is at the height `t` at the mirror image of the point at the depth `c t` of the strand
of `w` that starts at `a`, moved by `-2i`; the descending strands stand at the places `k + 2i`;
all tips are at the height `2`; the ascending strand from the pair `a` ends at the pair where
the strand of `w` from `a` ends. -/
def parallelDatum (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) : Datum n where
  x := fun j => (((slot j : Fin n) : ℕ) : ℂ) + Datum.shiftVec 2 j
  H := fun _ => 2
  Z := fun j t =>
    (if (j : ℕ) % 2 = 0 then (starRingEnd ℂ) (strand w (slot j) (c t))
      else (((slot j : Fin n) : ℕ) : ℂ)) + Datum.shiftVec 2 j
  τ := evenPerm (strandPerm w)

/-- The ascending strands of the parallel datum. -/
theorem parallelDatum_Z_of_even (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) {j : Fin (2 * n)}
    (h : (j : ℕ) % 2 = 0) (t : ℝ) :
    (parallelDatum w c).Z j t =
      (starRingEnd ℂ) (strand w (slot j) (c t)) + Datum.shiftVec 2 j := by
  change (if (j : ℕ) % 2 = 0 then (starRingEnd ℂ) (strand w (slot j) (c t))
    else (((slot j : Fin n) : ℕ) : ℂ)) + Datum.shiftVec 2 j = _
  rw [if_pos h]

/-- The descending strands of the parallel datum stand at their places. -/
theorem parallelDatum_Z_of_odd (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) {j : Fin (2 * n)}
    (h : (j : ℕ) % 2 = 1) (t : ℝ) : (parallelDatum w c).Z j t = (parallelDatum w c).x j := by
  change (if (j : ℕ) % 2 = 0 then (starRingEnd ℂ) (strand w (slot j) (c t))
    else (((slot j : Fin n) : ℕ) : ℂ)) + Datum.shiftVec 2 j = _
  rw [if_neg (by omega)]
  rfl

/-- The real part of a place of the parallel datum is the number of its pair. -/
theorem parallelDatum_x_re (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) (j : Fin (2 * n)) :
    ((parallelDatum w c).x j).re = ((slot j : Fin n) : ℕ) := by
  change ((((slot j : Fin n) : ℕ) : ℂ) + Datum.shiftVec 2 j).re = _
  rw [Complex.add_re, Datum.shiftVec_re, add_zero, Complex.natCast_re]

/-- The imaginary part of the shift of a place by the distance `c`: `-c` at the even places and
`c` at the odd places. -/
theorem shiftVec_im (c : ℝ) (j : Fin (2 * n)) :
    (Datum.shiftVec c j).im = if (j : ℕ) % 2 = 0 then -c else c := by
  unfold Datum.shiftVec
  split_ifs <;> simp

/-- The pairs of places of the parallel datum are ordered by their real parts. -/
theorem parallelDatum_x_re_lt (w : List (Fin (n - 1) × Bool)) (c : ℝ → ℝ) {p q : Fin (2 * n)}
    (h : slot p < slot q) : ((parallelDatum w c).x p).re < ((parallelDatum w c).x q).re := by
  rw [parallelDatum_x_re, parallelDatum_x_re]
  exact_mod_cast h

/-- **The parallel datum is a plat datum** for every smooth clock that is at most `0` below the
height `-1` and at least the length of the word above the height `1`. -/
theorem isPlat_parallelDatum (w : List (Fin (n - 1) × Bool)) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (h0 : ∀ t, t ≤ -1 → c t ≤ 0)
    (h1 : ∀ t, 1 ≤ t → (w.length : ℝ) ≤ c t) : (parallelDatum w c).IsPlat where
  two_le_H := fun _ => le_refl 2
  smooth := fun j => by
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h
    · have he : (parallelDatum w c).Z j = fun t =>
          (starRingEnd ℂ) (strand w (slot j) (c t)) + Datum.shiftVec 2 j :=
        funext fun t => parallelDatum_Z_of_even w c h t
      rw [he]
      exact (Complex.conjCLE.contDiff.comp ((contDiff_strand w _).comp hc)).add contDiff_const
    · have he : (parallelDatum w c).Z j = fun _ => (parallelDatum w c).x j :=
        funext fun t => parallelDatum_Z_of_odd w c h t
      rw [he]
      exact contDiff_const
  bot := fun j t ht => by
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h
    · rw [parallelDatum_Z_of_even w c h, strand_of_nonpos w _ (h0 t ht), Complex.conj_natCast]
      rfl
    · exact parallelDatum_Z_of_odd w c h t
  top := fun j t ht => by
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h
    · rw [parallelDatum_Z_of_even w c h, strand_of_length_le w _ (h1 t ht), Complex.conj_natCast]
      change _ = (((slot (evenPerm (strandPerm w) j) : Fin n) : ℕ) : ℂ) +
        Datum.shiftVec 2 (evenPerm (strandPerm w) j)
      have hs : Datum.shiftVec 2 (evenPerm (strandPerm w) j) = Datum.shiftVec 2 j := by
        unfold Datum.shiftVec
        rw [evenPerm_mod_two]
      rw [hs, evenPerm_of_even _ h, slot_even]
    · rw [parallelDatum_Z_of_odd w c h]
      change _ = (parallelDatum w c).x (evenPerm (strandPerm w) j)
      rw [evenPerm_of_odd _ h]
  injective := fun t j j' hjj' => by
    have he : (parallelDatum w c).Z j t = (parallelDatum w c).Z j' t := hjj'
    -- an ascending and a descending strand have different imaginary parts
    have key : ∀ a b : Fin (2 * n), (a : ℕ) % 2 = 0 → (b : ℕ) % 2 = 1 →
        (parallelDatum w c).Z a t = (parallelDatum w c).Z b t → False := by
      intro a b ha hb hab
      rw [parallelDatum_Z_of_even w c ha, parallelDatum_Z_of_odd w c hb] at hab
      have him := congrArg Complex.im hab
      change _ = ((((slot b : Fin n) : ℕ) : ℂ) + Datum.shiftVec 2 b).im at him
      have hb' : ¬(b : ℕ) % 2 = 0 := by omega
      rw [Complex.add_im, Complex.add_im, shiftVec_im, shiftVec_im, if_pos ha, if_neg hb',
        Complex.conj_im, Complex.natCast_im] at him
      have := abs_le.1 (strand_abs_im_le w (slot a) (c t))
      linarith [this.1, this.2]
    rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (j' : ℕ) with h' | h'
    · rw [parallelDatum_Z_of_even w c h, parallelDatum_Z_of_even w c h'] at he
      have hs : Datum.shiftVec 2 j = Datum.shiftVec 2 j' := by
        unfold Datum.shiftVec
        rw [h, h']
      rw [hs] at he
      have h2 := (starRingEnd ℂ).injective (add_right_cancel he)
      exact eq_of_slot_eq_of_mod_two_eq (strand_injective w (c t) h2) (by rw [h, h'])
    · exact (key j j' h h' he).elim
    · exact (key j' j h' h he.symm).elim
    · rw [parallelDatum_Z_of_odd w c h, parallelDatum_Z_of_odd w c h'] at he
      have hre := congrArg Complex.re he
      rw [parallelDatum_x_re, parallelDatum_x_re] at hre
      exact eq_of_slot_eq_of_mod_two_eq (Fin.ext (by exact_mod_cast hre)) (by rw [h, h'])
  parity := evenPerm_mod_two _
  cap_ne := fun p q hpq _ _ _ _ =>
    legPos_ne_of_lt Complex.reLm (fun _ _ hab => parallelDatum_x_re_lt w c hab) hpq _ _

/-! ### Clocks -/

/-- The clock that runs through a word of length `l` at constant speed between the heights `-1`
and `1`. -/
def linearClock (l : ℕ) (t : ℝ) : ℝ :=
  l * (1 + t) / 2

/-- The linear clock is smooth. -/
theorem contDiff_linearClock (l : ℕ) : ContDiff ℝ ∞ (linearClock l) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (l : ℝ) * (1 + t) / 2 :=
    (contDiff_const.mul (contDiff_const.add contDiff_id)).div_const 2
  exact h

/-- The linear clock is at most `0` below the height `-1`. -/
theorem linearClock_nonpos (l : ℕ) {t : ℝ} (ht : t ≤ -1) : linearClock l t ≤ 0 := by
  unfold linearClock
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

/-- The linear clock is at least the length of the word above the height `1`. -/
theorem le_linearClock (l : ℕ) {t : ℝ} (ht : 1 ≤ t) : (l : ℝ) ≤ linearClock l t := by
  unfold linearClock
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  nlinarith

end Plat

end Kontsevich

end
