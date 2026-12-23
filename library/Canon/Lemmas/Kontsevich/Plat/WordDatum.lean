import Canon.Lemmas.Kontsevich.Plat.Datum
import Canon.Lemmas.Kontsevich.Plat.HierParameters

/-!
# The plat datum of a braid word

A word `W` in the Artin generators of the braid group on `2n` strands and their inverses, with
parameters `(x, δ)`, gives a plat datum on `2n` strands: the places are the real base points
`x`, the strands follow the word path `Kontsevich.Plat.wordPath x δ W` between the heights `-1`
and `1`, the permutation is the one of the braid of `W`, and the cap of the pair `s` has its tip
at the height `2 + s`, so that a cap is curved only where the caps of the pairs before it have
ended. For admissible parameters and a word whose permutation preserves the parity of the
places this datum satisfies the conditions of a plat.

The hierarchical datum of `W` at the scale `ε` is the word datum at the hierarchical
parameters.

## Main definitions

* `Kontsevich.Plat.IsPlatWord W`: the permutation of the braid of `W` preserves the parity of
  the places.
* `Kontsevich.Plat.wordDatum x δ W`, `Kontsevich.Plat.hierDatum W ε`: the data.

## Main statements

* `Kontsevich.Plat.isPlat_wordDatum`, `Kontsevich.Plat.isPlat_hierDatum`: the conditions of a
  plat, the latter for `0 < ε < 1 / 2`.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open Braid StrandChord.Plat

variable {n : ℕ}

/-- A word in the Artin generators on `2n` strands is a *plat word* when the permutation of its
braid preserves the parity of the places: strands from even places end at even places. -/
def IsPlatWord (W : List (Fin (2 * n - 1) × Bool)) : Prop :=
  ∀ j : Fin (2 * n),
    ((BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W)) j : Fin (2 * n)) : ℕ) % 2 =
      (j : ℕ) % 2

/-- The plat datum of the word `W` with the parameters `(x, δ)`: places at the real base points
`x`, strands along the word path of `W`, the permutation of the braid of `W`, and the tip of the
cap of the pair `s` at the height `2 + s`. -/
def wordDatum (x : Fin (2 * n) → ℝ) (δ : Fin (2 * n - 1) → ℝ)
    (W : List (Fin (2 * n - 1) × Bool)) : Datum n where
  x := fun j => (x j : ℂ)
  H := fun s => 2 + (s : ℕ)
  Z := wordPath x δ W
  τ := BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))

/-- The hierarchical plat datum of the word `W` at the scale `ε`: the word datum at the
hierarchical parameters `x j = ε ^ (2 * n - 1 - j)`, `δ p = ε ^ (2 * n - p)`. -/
def hierDatum (W : List (Fin (2 * n - 1) × Bool)) (ε : ℝ) : Datum n :=
  wordDatum (hierBase (2 * n) ε) (hierRadius (2 * n) ε) W

/-! ### Legs over real places -/

/-- A leg of a cap over real places is at a real point, a mean of the two places of its pair. -/
theorem legPos_ofReal (x : Fin (2 * n) → ℝ) (p : Fin (2 * n)) (s : ℝ) :
    legPos (fun j => (x j : ℂ)) p s =
      (((1 + capProfile s) / 2 * x p + (1 - capProfile s) / 2 * x (partner p) : ℝ) : ℂ) := by
  rw [legPos]
  push_cast
  ring

/-- Over real places in increasing order, legs of different pairs are at different points:
the leg of the earlier pair lies to the left. -/
theorem legPos_ofReal_ne {x : Fin (2 * n) → ℝ} (hx : StrictMono x) {p q : Fin (2 * n)}
    (hpq : slot p ≠ slot q) (a b : ℝ) :
    legPos (fun j => (x j : ℂ)) p a ≠ legPos (fun j => (x j : ℂ)) q b := by
  have key : ∀ (p q : Fin (2 * n)), (p : ℕ) / 2 < (q : ℕ) / 2 → ∀ a b : ℝ,
      (1 + capProfile a) / 2 * x p + (1 - capProfile a) / 2 * x (partner p) <
        (1 + capProfile b) / 2 * x q + (1 - capProfile b) / 2 * x (partner q) := by
    intro p q h a b
    have hp' : ((partner p : Fin (2 * n)) : ℕ) / 2 = (p : ℕ) / 2 := by
      simp only [partner]
      split_ifs <;> simp only [val_odd, val_even, val_slot] <;> omega
    have hq' : ((partner q : Fin (2 * n)) : ℕ) / 2 = (q : ℕ) / 2 := by
      simp only [partner]
      split_ifs <;> simp only [val_odd, val_even, val_slot] <;> omega
    have h1 : x p < x q := hx (Fin.lt_def.2 (by omega))
    have h2 : x p < x (partner q) := hx (Fin.lt_def.2 (by omega))
    have h3 : x (partner p) < x q := hx (Fin.lt_def.2 (by omega))
    have h4 : x (partner p) < x (partner q) := hx (Fin.lt_def.2 (by omega))
    have ha0 := capProfile_nonneg a
    have ha1 := capProfile_le_one a
    have hb0 := capProfile_nonneg b
    have hb1 := capProfile_le_one b
    obtain ⟨m, hm1, hm2, hm3, hm4⟩ : ∃ m : ℝ, x p < m ∧ x (partner p) < m ∧ m < x q ∧
        m < x (partner q) :=
      ⟨(max (x p) (x (partner p)) + min (x q) (x (partner q))) / 2, by
        have := le_max_left (x p) (x (partner p))
        have := le_max_right (x p) (x (partner p))
        have := min_le_left (x q) (x (partner q))
        have := min_le_right (x q) (x (partner q))
        have : max (x p) (x (partner p)) < min (x q) (x (partner q)) :=
          max_lt (lt_min h1 h2) (lt_min h3 h4)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    have hA : (1 + capProfile a) / 2 * x p + (1 - capProfile a) / 2 * x (partner p) < m := by
      nlinarith
    have hB : m < (1 + capProfile b) / 2 * x q + (1 - capProfile b) / 2 * x (partner q) := by
      nlinarith
    exact hA.trans hB
  have hne : (p : ℕ) / 2 ≠ (q : ℕ) / 2 := fun h => hpq (Fin.ext h)
  rw [legPos_ofReal, legPos_ofReal]
  intro h
  have h' := Complex.ofReal_injective h
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact (key p q h1 a b).ne h'
  · exact (key q p h1 b a).ne' h'

/-! ### The word datum is a plat -/

/-- The word datum of a plat word with admissible parameters satisfies the conditions of a
plat. -/
theorem isPlat_wordDatum {x : Fin (2 * n) → ℝ} {δ : Fin (2 * n - 1) → ℝ}
    (h : IsAdmissible x δ) {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W) :
    (wordDatum x δ W).IsPlat where
  two_le_H := fun s => by
    change (2 : ℝ) ≤ 2 + (s : ℕ)
    linarith [Nat.cast_nonneg (α := ℝ) (s : ℕ)]
  smooth := fun j => contDiff_wordPath (E := ℝ) contDiff_const contDiff_const contDiff_id W j
  bot := fun j _ ht => wordPath_of_le_neg_one x δ W j ht
  top := fun j _ ht => wordPath_of_one_le x δ W j ht
  injective := fun t => h.wordPath_injective W t
  parity := hW
  cap_ne := fun _ _ hpq _ _ _ _ => legPos_ofReal_ne h.strictMono hpq _ _

/-- The hierarchical datum of a plat word satisfies the conditions of a plat at every scale
`0 < ε < 1 / 2`. -/
theorem isPlat_hierDatum {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε < 1 / 2) : (hierDatum W ε).IsPlat :=
  isPlat_wordDatum (isAdmissible_hier hε hε2) hW

end Plat

end Kontsevich

end
