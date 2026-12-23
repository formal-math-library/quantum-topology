/-
Fingers of a turnback at a band, as planar words.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPairs

/-!
# Fingers at a band

A turnback next to a band of nested caps and cups is moved by a saddle onto the strand beyond the
band.  The finger straightens to the band, and with the turnback on the other side it is a saddle
from the band of one more and from the turnback beside the band.  There are four cases, as the
turnback is a cup above or a cap below, to the left or to the right.

## Main definitions

* `FoamCat.capsWordCups`: a word between nested caps and nested cups.

## Main results

* `FoamCat.isApartPair_fingerCup_left`, `FoamCat.isApartPair_fingerCup_right`,
  `FoamCat.isApartPair_fingerCap_left`, `FoamCat.isApartPair_fingerCap_right`: the fingers.
* `FoamCat.wordMove_fingerCup_left`, `FoamCat.wordMove_fingerCup_right`,
  `FoamCat.wordMove_fingerCap_left`, `FoamCat.wordMove_fingerCap_right`: they straighten.
* `FoamCat.isApartPair_fingerCup_left_band`, `FoamCat.isApartPair_fingerCup_right_band`,
  `FoamCat.isApartPair_fingerCap_left_band`, `FoamCat.isApartPair_fingerCap_right_band`: fingers
  and the band of one more.
* `FoamCat.exists_hasSmoothing_fingerCup_left`, `FoamCat.exists_hasSmoothing_fingerCup_right`,
  `FoamCat.exists_hasSmoothing_fingerCap_left`, `FoamCat.exists_hasSmoothing_fingerCap_right`:
  their arcs at the far strand.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece
open TemperleyLiebB (Diagram skipTwo)

variable {k : Type} [CommRing k] {n n' b c d e m : ℕ} {w w' : List PlanarPiece} {δ : ℤ}

/-- A word between `m` nested caps from the place `d` and `m` nested cups from the place `e`. -/
def capsWordCups (d e m : ℕ) (w : List PlanarPiece) : List PlanarPiece :=
  (nestedCaps m).map (PlanarPiece.move d) ++ (w ++ (nestedCups m).map (PlanarPiece.move e))

/-- A band is straight strands between its caps and cups. -/
theorem capsWordCups_nil (c m : ℕ) : capsWordCups c c m [] = bandWord c m := by
  simp [capsWordCups, bandWord]

/-- A band of one more is a cap and a cup between the inner caps and cups. -/
theorem capsWordCups_band (c m : ℕ) :
    capsWordCups (c + 1) (c + 1) m [.cap c, .cup c] = bandWord c (m + 1) := by
  simp [capsWordCups, bandWord_succ_outer]

/-! ### Pieces past nested turnbacks -/

/-- A piece passes nested cups on its right. -/
theorem wordMove_cups_pass_left (p : PlanarPiece) (hp : p.place = c) (h : c + p.ins ≤ n) :
    WordMove n (p :: (nestedCups m).map (PlanarPiece.move (c + p.outs)))
      ((nestedCups m).map (PlanarPiece.move (c + p.ins)) ++ [p]) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + p.ins + f := ⟨n - (c + p.ins), by omega⟩
  have hm := WordMove.interchange (m := c + p.ins) (w := [p]) ⟨by omega, trivial⟩
    (fits_map_move_nestedCups (μ := m) (d := 0) (n := f) (by omega))
  have e₁ : wordAfter (c + p.ins) [p] = c + p.outs := by
    have := after_add_ins (p := p) (n := c + p.ins) (by omega)
    simp only [wordAfter]
    omega
  simpa [e₁] using hm

/-- A piece passes nested caps on its right. -/
theorem wordMove_caps_pass_left (p : PlanarPiece) (hp : p.place = c)
    (h : c + p.ins + 2 * m ≤ n) :
    WordMove n (p :: (nestedCaps m).map (PlanarPiece.move (c + p.outs)))
      ((nestedCaps m).map (PlanarPiece.move (c + p.ins)) ++ [p]) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + p.ins + f := ⟨n - (c + p.ins), by omega⟩
  have hm := WordMove.interchange (m := c + p.ins) (w := [p]) ⟨by omega, trivial⟩
    (fits_map_move_nestedCaps (μ := m) (d := 0) (n := f) (by omega))
  have e₁ : wordAfter (c + p.ins) [p] = c + p.outs := by
    have := after_add_ins (p := p) (n := c + p.ins) (by omega)
    simp only [wordAfter]
    omega
  simpa [e₁] using hm

/-- A piece passes nested cups on its left. -/
theorem wordMove_cups_pass_right (q : PlanarPiece) (h : c + (q.place + q.ins) ≤ n) :
    WordMove n ((nestedCups m).map (PlanarPiece.move c) ++ [q.move (c + 2 * m)])
      (q.move c :: (nestedCups m).map (PlanarPiece.move c)) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + f := ⟨n - c, by omega⟩
  have hm := WordMove.interchange (m := c) (fits_map_move_nestedCups (μ := m) le_rfl)
    (v := [q]) (m' := f) ⟨by omega, trivial⟩
  simpa [wordAfter_map_move_nestedCups le_rfl] using hm

/-- A piece passes nested caps on its left. -/
theorem wordMove_caps_pass_right (q : PlanarPiece) (h : c + 2 * m + (q.place + q.ins) ≤ n) :
    WordMove n ((nestedCaps m).map (PlanarPiece.move c) ++ [q.move c])
      (q.move (c + 2 * m) :: (nestedCaps m).map (PlanarPiece.move c)) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 2 * m + f := ⟨n - (c + 2 * m), by omega⟩
  have hm := WordMove.interchange (m := c + 2 * m) (fits_map_move_nestedCaps (μ := m) le_rfl)
    (v := [q]) (m' := f) ⟨by omega, trivial⟩
  simpa [wordAfter_map_move_nestedCaps le_rfl] using hm

/-- **A move inside nested caps and cups.** -/
theorem WordMove.capsWordCups_congr (hm : WordMove n w w') (hd : d ≤ n) :
    WordMove (n + 2 * m) (capsWordCups d e m w) (capsWordCups d e m w') :=
  WordMove.append_left (fits_map_move_nestedCaps (by omega)) (by
    rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]
    exact hm.append _)

/-- A word between nested caps and cups without crossings has none. -/
theorem wordCrossings_capsWordCups (hw : wordCrossings w = 0) :
    wordCrossings (capsWordCups d e m w) = 0 := by
  simp [capsWordCups, hw, wordCrossings_of_caps (forall_cap_map_move (forall_cap_nestedCaps m) d),
    wordCrossings_of_cups (forall_cup_map_move (forall_cup_nestedCups m) e)]

/-- A pair between nested caps and cups. -/
theorem IsApartPair.nest [Nontrivial k] (h : IsApartPair k n n' w w' δ) (hd : d ≤ n)
    (he : e ≤ n') :
    IsApartPair k (n + 2 * m) (n' + 2 * m) (capsWordCups d e m w) (capsWordCups d e m w') δ :=
  (h.appendCups (forall_cup_map_move (forall_cup_nestedCups m) e)
    (fits_map_move_nestedCups he) (wordAfter_map_move_nestedCups he)).prependCaps
    (forall_cap_map_move (forall_cap_nestedCaps m) d) (fits_map_move_nestedCaps (by omega))
    (by rw [wordAfter_map_move_nestedCaps (by omega)]; omega)

/-! ### The four fingers -/

variable [Nontrivial k]

variable (k) in
/-- **A cup to the left of a band and its finger.** -/
theorem isApartPair_fingerCup_left (h : c + 2 * m + 1 ≤ n) :
    IsApartPair k n (n + 2) (bandWord c m ++ [.cup c])
      (capsWordCups c (c + 2) m [.cup (c + 1)]) (-1) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have h₀ : IsApartPair k (c + 1 + f) (c + 1 + f + 2) [.cup (c + 1)] [.cup c] (-1) :=
    IsApartPair.ofSaddleAbove (j := c) (by omega)
      ⟨⟨by simp [place, ins], trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩
      (isCapsCups_of_forall (u := []) (v := [.cup (c + 1)]) (by simp) (by simp)
        ⟨by simp [place, ins], trivial⟩)
      ((WordMove.zigzag (n := c + 1 + f) (i := c) (j := c + 1) (Or.inr rfl) (by omega)
        (by omega)).append [.cup c]).symm
      (isCapsCups_of_forall (u := []) (v := [.cup c]) (by simp) (by simp)
        ⟨by simp [place, ins]; omega, trivial⟩)
  have hp := h₀.nest (d := c) (e := c + 2) (m := m) (by omega) (by omega)
  rw [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega] at hp
  refine hp.swap.ofWordMove ?_ (.refl _ _) ?_ (wordCrossings_capsWordCups rfl)
  · have hm := (wordMove_cups_pass_left (c := c) (n := c + 1 + f) (m := m) (.cup c) rfl
      (by simp [ins]; omega)).symm
    have key := WordMove.append_left (n := c + 1 + f + 2 * m)
      (fits_map_move_nestedCaps (μ := m) (d := c) (by omega))
      (by rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]; exact hm)
    simpa [capsWordCups, bandWord, ins, outs] using key
  · simp [(isPlanarWord_bandWord (n := c + 1 + f + 2 * m) (by omega : c + 2 * m ≤ _)).crossings,
      PlanarPiece.crossings]

/-- **The finger straightens to the band.** -/
theorem wordMove_fingerCup_left (h : c + 2 * m + 1 ≤ n) :
    WordMove n (capsWordCups c (c + 2) m [.cup (c + 1)] ++ [.cap c]) (bandWord c m) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have hm := (wordMove_cups_pass_left (c := c) (n := c + 1 + f + 2) (m := m) (.cap c) rfl
    (by simp [ins]; omega)).symm
  simp only [ins, outs, Nat.add_zero] at hm
  have hz : WordMove (c + 1 + f)
      (.cup (c + 1) :: ((nestedCups m).map (PlanarPiece.move (c + 2)) ++ [.cap c]))
      ((nestedCups m).map (PlanarPiece.move c)) :=
    (WordMove.cons _ (by simp [place, ins]) (by simpa [PlanarPiece.after] using hm)).trans
      ((WordMove.zigzag (i := c) (j := c + 1) (Or.inr rfl) (by omega) (by omega)).append _)
  have key := WordMove.append_left (n := c + 1 + f + 2 * m)
    (fits_map_move_nestedCaps (μ := m) (d := c) (by omega))
    (by rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]; exact hz)
  simpa [capsWordCups, bandWord, List.append_assoc] using key

variable (k) in
/-- **A cup to the right of a band and its finger.** -/
theorem isApartPair_fingerCup_right (h : c + 1 + 2 * m ≤ n) :
    IsApartPair k n (n + 2) (bandWord (c + 1) m ++ [.cup (c + 1 + 2 * m)])
      (capsWordCups (c + 1) (c + 1) m [.cup c]) (-1) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have h₀ : IsApartPair k (c + 1 + f) (c + 1 + f + 2) [.cup c] [.cup (c + 1)] (-1) :=
    IsApartPair.ofSaddleAbove (j := c + 1) (by omega)
      ⟨⟨by simp [place, ins]; omega, trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩
      (isCapsCups_of_forall (u := []) (v := [.cup c]) (by simp) (by simp)
        ⟨by simp [place, ins]; omega, trivial⟩)
      ((WordMove.zigzag (n := c + 1 + f) (i := c + 1) (j := c) (Or.inl rfl) (by omega)
        (by omega)).append [.cup (c + 1)]).symm
      (isCapsCups_of_forall (u := []) (v := [.cup (c + 1)]) (by simp) (by simp)
        ⟨by simp [place, ins], trivial⟩)
  have hp := h₀.nest (d := c + 1) (e := c + 1) (m := m) (by omega) (by omega)
  rw [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega] at hp
  refine hp.swap.ofWordMove ?_ (.refl _ _) ?_ (wordCrossings_capsWordCups rfl)
  · have hm := wordMove_cups_pass_right (c := c + 1) (n := c + 1 + f) (m := m) (.cup 0)
      (by simp [place, ins])
    have key := WordMove.append_left (n := c + 1 + f + 2 * m)
      (fits_map_move_nestedCaps (μ := m) (d := c + 1) (by omega))
      (by rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]; exact hm)
    simpa [capsWordCups, bandWord] using key
  · simp [(isPlanarWord_bandWord (n := c + 1 + f + 2 * m) (by omega : c + 1 + 2 * m ≤ _)).crossings,
      PlanarPiece.crossings]

/-- **The finger straightens to the band.** -/
theorem wordMove_fingerCup_right (h : c + 1 + 2 * m ≤ n) :
    WordMove n (capsWordCups (c + 1) (c + 1) m [.cup c] ++ [.cap (c + 1 + 2 * m)])
      (bandWord (c + 1) m) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have hm := wordMove_cups_pass_right (c := c + 1) (n := c + 1 + f + 2) (m := m) (.cap 0)
    (by simp [place, ins])
  have hz : WordMove (c + 1 + f)
      (.cup c :: ((nestedCups m).map (PlanarPiece.move (c + 1)) ++ [.cap (c + 1 + 2 * m)]))
      ((nestedCups m).map (PlanarPiece.move (c + 1))) :=
    (WordMove.cons _ (by simp [place, ins]; omega) (by simpa [PlanarPiece.after] using hm)).trans
      ((WordMove.zigzag (i := c + 1) (j := c) (Or.inl rfl) (by omega) (by omega)).append _)
  have key := WordMove.append_left (n := c + 1 + f + 2 * m)
    (fits_map_move_nestedCaps (μ := m) (d := c + 1) (by omega))
    (by rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]; exact hz)
  simpa [capsWordCups, bandWord, List.append_assoc] using key

variable (k) in
/-- **A cap to the left of a band and its finger.** -/
theorem isApartPair_fingerCap_left (h : c + 2 * m + 1 ≤ n) :
    IsApartPair k (n + 2) n (.cap c :: bandWord c m)
      (capsWordCups (c + 2) c m [.cap (c + 1)]) (-1) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have hm₀ : WordMove (c + 1 + f + 2) [.cap c] ([.cap c, .cup c] ++ [.cap (c + 1)]) :=
    WordMove.cons _ (by simp [place, ins]; omega)
      ((WordMove.zigzag (i := c + 1) (j := c) (Or.inl rfl) (by simp [PlanarPiece.after])
        (by simp [PlanarPiece.after]; omega)).symm)
  have h₀ : IsApartPair k (c + 1 + f + 2) (c + 1 + f) [.cap (c + 1)] [.cap c] (-1) :=
    IsApartPair.ofSaddleBelow (j := c) (by omega)
      ⟨⟨by simp [place, ins], trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩
      (isCapsCups_of_forall (u := [.cap (c + 1)]) (v := []) (by simp) (by simp)
        ⟨by simp [place, ins], trivial⟩) hm₀
      (isCapsCups_of_forall (u := [.cap c]) (v := []) (by simp) (by simp)
        ⟨by simp [place, ins]; omega, trivial⟩)
  have hp := h₀.nest (d := c + 2) (e := c) (m := m) (by omega) (by omega)
  rw [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega] at hp
  refine hp.swap.ofWordMove ?_ (.refl _ _) ?_ (wordCrossings_capsWordCups rfl)
  · have hm := (wordMove_caps_pass_left (c := c) (n := c + 1 + f + 2 * m + 2) (m := m) (.cap c) rfl
      (by simp [ins]; omega)).append ((nestedCups m).map (PlanarPiece.move c))
    simpa [capsWordCups, bandWord, ins, outs] using hm
  · simp [(isPlanarWord_bandWord (n := c + 1 + f + 2 * m) (by omega : c + 2 * m ≤ _)).crossings,
      PlanarPiece.crossings]

/-- **The finger straightens to the band.** -/
theorem wordMove_fingerCap_left (h : c + 2 * m + 1 ≤ n) :
    WordMove n (.cup c :: capsWordCups (c + 2) c m [.cap (c + 1)]) (bandWord c m) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have hm := (wordMove_caps_pass_left (c := c) (n := c + 1 + f + 2 * m) (m := m) (.cup c) rfl
    (by simp [ins]; omega)).append (.cap (c + 1) :: (nestedCups m).map (PlanarPiece.move c))
  have key := WordMove.append_left (n := c + 1 + f + 2 * m)
    (fits_map_move_nestedCaps (μ := m) (d := c) (by omega))
    (by
      rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]
      exact (WordMove.zigzag (n := c + 1 + f) (i := c + 1) (j := c) (Or.inl rfl) (by omega)
        (by omega)).append ((nestedCups m).map (PlanarPiece.move c)))
  simp only [ins, outs, Nat.add_zero, List.cons_append, List.append_assoc] at hm
  simpa [capsWordCups, bandWord] using hm.trans key

variable (k) in
/-- **A cap to the right of a band and its finger.** -/
theorem isApartPair_fingerCap_right (h : c + 1 + 2 * m ≤ n) :
    IsApartPair k (n + 2) n (.cap (c + 1 + 2 * m) :: bandWord (c + 1) m)
      (capsWordCups (c + 1) (c + 1) m [.cap c]) (-1) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have hm₀ : WordMove (c + 1 + f + 2) [.cap (c + 1)] ([.cap (c + 1), .cup (c + 1)] ++ [.cap c]) :=
    WordMove.cons _ (by simp [place, ins])
      ((WordMove.zigzag (i := c) (j := c + 1) (Or.inr rfl) (by simp [PlanarPiece.after]; omega)
        (by simp [PlanarPiece.after])).symm)
  have h₀ : IsApartPair k (c + 1 + f + 2) (c + 1 + f) [.cap c] [.cap (c + 1)] (-1) :=
    IsApartPair.ofSaddleBelow (j := c + 1) (by omega)
      ⟨⟨by simp [place, ins]; omega, trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩
      (isCapsCups_of_forall (u := [.cap c]) (v := []) (by simp) (by simp)
        ⟨by simp [place, ins]; omega, trivial⟩) hm₀
      (isCapsCups_of_forall (u := [.cap (c + 1)]) (v := []) (by simp) (by simp)
        ⟨by simp [place, ins], trivial⟩)
  have hp := h₀.nest (d := c + 1) (e := c + 1) (m := m) (by omega) (by omega)
  rw [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega] at hp
  refine hp.swap.ofWordMove ?_ (.refl _ _) ?_ (wordCrossings_capsWordCups rfl)
  · have hm := (wordMove_caps_pass_right (c := c + 1) (n := c + 1 + f + 2 * m + 2) (m := m)
      (.cap 0) (by simp [place, ins])).symm.append
        ((nestedCups m).map (PlanarPiece.move (c + 1)))
    simpa [capsWordCups, bandWord] using hm
  · simp [(isPlanarWord_bandWord (n := c + 1 + f + 2 * m) (by omega : c + 1 + 2 * m ≤ _)).crossings,
      PlanarPiece.crossings]

/-- **The finger straightens to the band.** -/
theorem wordMove_fingerCap_right (h : c + 1 + 2 * m ≤ n) :
    WordMove n (.cup (c + 1 + 2 * m) :: capsWordCups (c + 1) (c + 1) m [.cap c])
      (bandWord (c + 1) m) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have hm := (wordMove_caps_pass_right (c := c + 1) (n := c + 1 + f + 2 * m) (m := m) (.cup 0)
    (by simp [place, ins])).symm.append (.cap c :: (nestedCups m).map (PlanarPiece.move (c + 1)))
  have key := WordMove.append_left (n := c + 1 + f + 2 * m)
    (fits_map_move_nestedCaps (μ := m) (d := c + 1) (by omega))
    (by
      rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]
      exact (WordMove.zigzag (n := c + 1 + f) (i := c) (j := c + 1) (Or.inr rfl) (by omega)
        (by omega)).append ((nestedCups m).map (PlanarPiece.move (c + 1))))
  simp only [move_cup, Nat.add_zero, List.cons_append, List.append_assoc] at hm
  simpa [capsWordCups, bandWord] using hm.trans key

/-! ### The fingers with the turnback on both sides -/

variable (k) in
/-- **Adjacent places**: a cap and a cup at two of them, and at one of them. -/
theorem isApartPair_capCup {i j : ℕ} (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n) (hj : j ≤ n) :
    IsApartPair k (n + 2) (n + 2) [.cap i, .cup j] [.cap j, .cup j] (-1) ∧
      IsApartPair k (n + 2) (n + 2) [.cap i, .cup j] [.cap i, .cup i] (-1) := by
  have pc : ∀ {a b : ℕ}, a ≤ n → b ≤ n →
      IsPlanarWord (n + 2) (n + 2) [PlanarPiece.cap a, .cup b] ∧
        IsCapsCups (n + 2) [PlanarPiece.cap a, .cup b] := fun {a b} ha hb => by
    have hf : Fits (n + 2) [PlanarPiece.cap a, .cup b] :=
      ⟨by simp [place, ins]; omega, by simp [place, ins, PlanarPiece.after]; omega, trivial⟩
    exact ⟨⟨hf, rfl, by simp [wordAfter, PlanarPiece.after]⟩,
      isCapsCups_of_forall (u := [.cap a]) (v := [.cup b]) (by simp) (by simp) hf⟩
  obtain ⟨hw, hc⟩ := pc hi hj
  refine ⟨IsApartPair.ofSaddleBelow (j := j) hj hw hc ?_ (pc hj hj).2,
    IsApartPair.ofSaddleAbove (j := i) hi hw hc ?_ (pc hi hi).2⟩
  · exact (WordMove.cons (n := n + 2) (.cap j) (by simp [place, ins]; omega)
      (by simpa [PlanarPiece.after] using
        (WordMove.zigzag (n := n) hij hi hj).append [.cup j])).symm
  · exact (WordMove.cons (n := n + 2) (.cap i) (by simp [place, ins]; omega)
      (by simpa [PlanarPiece.after] using
        (WordMove.zigzag (n := n) hij hi hj).append [.cup i])).symm

omit [Nontrivial k] in
/-- A cap below a word in nested turnbacks goes inside, from the left. -/
theorem wordMove_cap_capsWordCups_left (h : c + 2 + 2 * m ≤ n) :
    WordMove n (.cap c :: capsWordCups c e m w) (capsWordCups (c + 2) e m (.cap c :: w)) := by
  simpa [capsWordCups, ins, outs, List.append_assoc] using
    (wordMove_caps_pass_left (c := c) (n := n) (m := m) (.cap c) rfl (by simp [ins]; omega)).append
      (w ++ (nestedCups m).map (PlanarPiece.move e))

omit [Nontrivial k] in
/-- A cap below a word in nested turnbacks goes inside, from the right. -/
theorem wordMove_cap_capsWordCups_right (h : c + 2 * m + 2 ≤ n) :
    WordMove n (.cap (c + 2 * m) :: capsWordCups c e m w) (capsWordCups c e m (.cap c :: w)) := by
  simpa [capsWordCups, List.append_assoc] using
    (wordMove_caps_pass_right (c := c) (n := n) (m := m) (.cap 0)
      (by simpa [place, ins] using h)).symm.append (w ++ (nestedCups m).map (PlanarPiece.move e))

omit [Nontrivial k] in
/-- A cup above a word in nested turnbacks goes inside, from the left. -/
theorem wordMove_capsWordCups_cup_left (hw : IsPlanarWord n b w) (hd : d ≤ n) (hc : c ≤ b) :
    WordMove (n + 2 * m) (capsWordCups d c m w ++ [.cup c])
      (capsWordCups d (c + 2) m (w ++ [.cup c])) := by
  have hm := (wordMove_cups_pass_left (c := c) (n := b) (m := m) (.cup c) rfl
    (by simpa [ins] using hc)).symm
  have := WordMove.append_left (n := n + 2 * m)
    (u := (nestedCaps m).map (PlanarPiece.move d) ++ w)
    (fits_append.2 ⟨fits_map_move_nestedCaps (by omega), by
      rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]
      exact hw.fits⟩)
    (by
      rw [wordAfter_append, wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel, hw.after]
      exact hm)
  simpa [capsWordCups, ins, outs] using this

omit [Nontrivial k] in
/-- A cup above a word in nested turnbacks goes inside, from the right. -/
theorem wordMove_capsWordCups_cup_right (hw : IsPlanarWord n b w) (hd : d ≤ n) (hc : c ≤ b) :
    WordMove (n + 2 * m) (capsWordCups d c m w ++ [.cup (c + 2 * m)])
      (capsWordCups d c m (w ++ [.cup c])) := by
  have hm := wordMove_cups_pass_right (c := c) (n := b) (m := m) (.cup 0)
    (by simpa [place, ins] using hc)
  have := WordMove.append_left (n := n + 2 * m)
    (u := (nestedCaps m).map (PlanarPiece.move d) ++ w)
    (fits_append.2 ⟨fits_map_move_nestedCaps (by omega), by
      rw [wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel]
      exact hw.fits⟩)
    (by
      rw [wordAfter_append, wordAfter_map_move_nestedCaps (by omega), Nat.add_sub_cancel, hw.after]
      exact hm)
  simpa [capsWordCups] using this

omit [Nontrivial k] in
/-- The finger of a cup to the left, with the cap below. -/
theorem wordMove_fingerCup_left_end (h : c + 2 * m + 1 ≤ n) :
    WordMove (n + 2) (.cap c :: capsWordCups c (c + 2) m [.cup (c + 1)])
      (capsWordCups (c + 2) (c + 2) m [.cap c, .cup (c + 1)]) :=
  wordMove_cap_capsWordCups_left (by omega)

omit [Nontrivial k] in
/-- The finger of a cup to the right, with the cap below. -/
theorem wordMove_fingerCup_right_end (h : c + 1 + 2 * m ≤ n) :
    WordMove (n + 2) (.cap (c + 1 + 2 * m) :: capsWordCups (c + 1) (c + 1) m [.cup c])
      (capsWordCups (c + 1) (c + 1) m [.cap (c + 1), .cup c]) :=
  wordMove_cap_capsWordCups_right (by omega)

omit [Nontrivial k] in
/-- The finger of a cap to the left, with the cup above. -/
theorem wordMove_fingerCap_left_end (h : c + 2 * m + 1 ≤ n) :
    WordMove (n + 2) (capsWordCups (c + 2) c m [.cap (c + 1)] ++ [.cup c])
      (capsWordCups (c + 2) (c + 2) m [.cap (c + 1), .cup c]) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have := wordMove_capsWordCups_cup_left (n := c + 1 + f + 2) (b := c + 1 + f) (m := m)
    (w := [.cap (c + 1)]) (c := c) (d := c + 2)
    ⟨⟨by simp [place, ins], trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩
    (by omega) (by omega)
  rwa [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega] at this

omit [Nontrivial k] in
/-- The finger of a cap to the right, with the cup above. -/
theorem wordMove_fingerCap_right_end (h : c + 1 + 2 * m ≤ n) :
    WordMove (n + 2) (capsWordCups (c + 1) (c + 1) m [.cap c] ++ [.cup (c + 1 + 2 * m)])
      (capsWordCups (c + 1) (c + 1) m [.cap c, .cup (c + 1)]) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have := wordMove_capsWordCups_cup_right (n := c + 1 + f + 2) (b := c + 1 + f) (m := m)
    (w := [.cap c]) (c := c + 1) (d := c + 1)
    ⟨⟨by simp [place, ins]; omega, trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩
    (by omega) (by omega)
  rwa [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega] at this

variable (k) in
/-- **The finger of a cup to the left, at the end, and the band of one more.** -/
theorem isApartPair_fingerCup_left_band (h : c + 2 * m + 1 ≤ n) :
    IsApartPair k (n + 2) (n + 2) (.cap c :: capsWordCups c (c + 2) m [.cup (c + 1)])
      (bandWord (c + 1) (m + 1)) (-1) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have hp := (isApartPair_capCup k (n := c + 1 + f) (i := c) (j := c + 1) (Or.inr rfl) (by omega)
    (by omega)).1.nest (d := c + 2) (e := c + 2) (m := m) (by omega) (by omega)
  rw [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega,
    show c + 2 = c + 1 + 1 from rfl, capsWordCups_band] at hp
  exact hp.ofWordMove (wordMove_fingerCup_left_end h) (.refl _ _)
    (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings]) hp.planar₁.crossings

variable (k) in
/-- **The finger of a cup to the right, at the end, and the band of one more.** -/
theorem isApartPair_fingerCup_right_band (h : c + 1 + 2 * m ≤ n) :
    IsApartPair k (n + 2) (n + 2)
      (.cap (c + 1 + 2 * m) :: capsWordCups (c + 1) (c + 1) m [.cup c])
      (bandWord c (m + 1)) (-1) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have hp := (isApartPair_capCup k (n := c + 1 + f) (i := c + 1) (j := c) (Or.inl rfl) (by omega)
    (by omega)).1.nest (d := c + 1) (e := c + 1) (m := m) (by omega) (by omega)
  rw [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega, capsWordCups_band] at hp
  exact hp.ofWordMove (wordMove_fingerCup_right_end h) (.refl _ _)
    (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings]) hp.planar₁.crossings

variable (k) in
/-- **The finger of a cap to the left, at the end, and the band of one more.** -/
theorem isApartPair_fingerCap_left_band (h : c + 2 * m + 1 ≤ n) :
    IsApartPair k (n + 2) (n + 2) (capsWordCups (c + 2) c m [.cap (c + 1)] ++ [.cup c])
      (bandWord (c + 1) (m + 1)) (-1) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have hp := (isApartPair_capCup k (n := c + 1 + f) (i := c + 1) (j := c) (Or.inl rfl) (by omega)
    (by omega)).2.nest (d := c + 2) (e := c + 2) (m := m) (by omega) (by omega)
  rw [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega,
    show c + 2 = c + 1 + 1 from rfl, capsWordCups_band] at hp
  exact hp.ofWordMove (wordMove_fingerCap_left_end h) (.refl _ _)
    (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings]) hp.planar₁.crossings

variable (k) in
/-- **The finger of a cap to the right, at the end, and the band of one more.** -/
theorem isApartPair_fingerCap_right_band (h : c + 1 + 2 * m ≤ n) :
    IsApartPair k (n + 2) (n + 2)
      (capsWordCups (c + 1) (c + 1) m [.cap c] ++ [.cup (c + 1 + 2 * m)])
      (bandWord c (m + 1)) (-1) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have hp := (isApartPair_capCup k (n := c + 1 + f) (i := c) (j := c + 1) (Or.inr rfl) (by omega)
    (by omega)).2.nest (d := c + 1) (e := c + 1) (m := m) (by omega) (by omega)
  rw [show c + 1 + f + 2 + 2 * m = c + 1 + f + 2 * m + 2 by omega, capsWordCups_band] at hp
  exact hp.ofWordMove (wordMove_fingerCap_right_end h) (.refl _ _)
    (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings]) hp.planar₁.crossings

/-! ### The arcs at the far strand -/

omit [Nontrivial k] in
/-- One cap below and one cup above a diagram keep its through arcs. -/
theorem capAt_comp_cupAt_inl {D : Diagram n b} {i j : ℕ} (hi : i ≤ n) (hj : j ≤ b) (x : Fin n)
    {y : Fin b} (hxy : D.1 (Sum.inl x) = Sum.inr y) :
    ((Diagram.capAt i hi).comp (D.comp (Diagram.cupAt j hj))).1 (Sum.inl (skipTwo i x)) =
      Sum.inr (skipTwo j y) := by
  obtain ⟨-, hB', -⟩ := TemperleyLiebB.capAtPartner_stack_spec hj D.flip.isPairing
  obtain ⟨-, hB, -⟩ :=
    TemperleyLiebB.capAtPartner_stack_spec hi (D.comp (Diagram.cupAt j hj)).isPairing
  have hE : D.comp (Diagram.cupAt j hj) = ((Diagram.capAt j hj).comp D.flip).flip := by
    rw [Diagram.flip_comp, Diagram.flip_flip]
    rfl
  have eL : (D.comp (Diagram.cupAt j hj)).1 (Sum.inl x) = Sum.inr (skipTwo j y) := by
    rw [hE]
    refine (congrArg Sum.swap (hB' (Sum.inr x))).trans ?_
    show Sum.swap (Sum.map (skipTwo j) id (Sum.swap (D.1 (Sum.inl x)))) = _
    rw [hxy]
    rfl
  refine (hB (Sum.inl x)).trans ?_
  rw [eL]
  rfl

omit [Nontrivial k] in
/-- **Through arcs of a word between nested caps and cups.** -/
theorem exists_hasSmoothing_capsWordCups {D : Diagram n b} (hs : HasSmoothing k n w D 0)
    (hd : d ≤ n) (he : e ≤ b) : ∀ m : ℕ, ∃ D' : Diagram (n + 2 * m) (b + 2 * m),
      HasSmoothing k (n + 2 * m) (capsWordCups d e m w) D' 0 ∧
        ∀ x y, D.1 (Sum.inl x) = Sum.inr y →
          ∀ (x' : Fin (n + 2 * m)) (y' : Fin (b + 2 * m)),
          (x' : ℕ) = (if (x : ℕ) < d then (x : ℕ) else x + 2 * m) →
          (y' : ℕ) = (if (y : ℕ) < e then (y : ℕ) else y + 2 * m) →
          D'.1 (Sum.inl x') = Sum.inr y'
  | 0 => ⟨D, by simpa [capsWordCups, nestedCaps, nestedCups] using hs, fun x y h x' y' hx hy => by
      obtain rfl : x' = x := Fin.ext (by simpa using hx)
      obtain rfl : y' = y := Fin.ext (by simpa using hy)
      exact h⟩
  | m + 1 => by
    obtain ⟨D', hD', hxy⟩ := exists_hasSmoothing_capsWordCups hs hd he m
    refine ⟨(Diagram.capAt (d + m) (show d + m ≤ n + 2 * m by omega)).comp
      (D'.comp (Diagram.cupAt (e + m) (show e + m ≤ b + 2 * m by omega))), ?_,
      fun x y h x' y' hx hy => ?_⟩
    · have e₁ : capsWordCups d e (m + 1) w =
          .cap (d + m) :: (capsWordCups d e m w ++ [.cup (e + m)]) := by
        simp [capsWordCups, nestedCaps_succ, nestedCups_succ, List.append_assoc]
      rw [e₁]
      exact (hD'.snoc_cup (show e + m ≤ b + 2 * m by omega)).cons_cap
        (show d + m ≤ n + 2 * m by omega)
    · let X : Fin (n + 2 * m) := ⟨if (x : ℕ) < d then (x : ℕ) else x + 2 * m, by
        split_ifs <;> omega⟩
      let Y : Fin (b + 2 * m) := ⟨if (y : ℕ) < e then (y : ℕ) else y + 2 * m, by
        split_ifs <;> omega⟩
      have ex : x' = skipTwo (d + m) X := Fin.ext (by
        simp only [X, TemperleyLiebB.skipTwo_val, hx]; split_ifs <;> omega)
      have ey : y' = skipTwo (e + m) Y := Fin.ext (by
        simp only [Y, TemperleyLiebB.skipTwo_val, hy]; split_ifs <;> omega)
      rw [ex, ey]
      exact capAt_comp_cupAt_inl (show d + m ≤ n + 2 * m by omega)
        (show e + m ≤ b + 2 * m by omega) X (hxy x y h X Y rfl rfl)

omit [Nontrivial k] in
/-- **The through arcs of a cap and a cup**, between nested turnbacks. -/
theorem exists_hasSmoothing_capCup {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hd : d ≤ n + 2)
    (he : e ≤ n + 2) :
    ∃ D : Diagram (n + 2 + 2 * m) (n + 2 + 2 * m),
      HasSmoothing k (n + 2 + 2 * m) (capsWordCups d e m [.cap i, .cup j]) D 0 ∧
        ∀ t, t < n → ∀ (x y : Fin (n + 2 + 2 * m)), ∀ X Y : ℕ, X = (if t < i then t else t + 2) →
          Y = (if t < j then t else t + 2) →
          (x : ℕ) = (if X < d then X else X + 2 * m) →
          (y : ℕ) = (if Y < e then Y else Y + 2 * m) → D.1 (Sum.inl x) = Sum.inr y := by
  obtain ⟨E, hE, hxy⟩ := exists_hasSmoothing_capsWordCups (k := k) (HasSmoothing.nil n) hi hj 1
  obtain ⟨D, hD, hXY⟩ := exists_hasSmoothing_capsWordCups hE hd he m
  refine ⟨D, by simpa [capsWordCups, nestedCaps, nestedCups] using hD,
    fun t ht x y X Y hX hY hx hy => ?_⟩
  exact hXY ⟨X, by subst hX; split_ifs <;> omega⟩ ⟨Y, by subst hY; split_ifs <;> omega⟩
    (hxy ⟨t, ht⟩ ⟨t, ht⟩ rfl _ _ (by simpa using hX) (by simpa using hY)) x y hx hy

variable (k) in
omit [Nontrivial k] in
/-- **The finger of a cup to the left at the end**: the far strand goes up to the place of the
turnback, and in the band of one more back down to the place next to it. -/
theorem exists_hasSmoothing_fingerCup_left (h : c + 2 * m + 1 ≤ n) :
    ∃ D D' : Diagram (n + 2) (n + 2),
      HasSmoothing k (n + 2) (.cap c :: capsWordCups c (c + 2) m [.cup (c + 1)]) D 0 ∧
      HasSmoothing k (n + 2) (bandWord (c + 1) (m + 1)) D' 0 ∧
      IsBandDiagram (c + 1) (m + 1) D' ∧
      D.1 (Sum.inl ⟨c + 2 * m + 2, by omega⟩) = Sum.inr ⟨c, by omega⟩ ∧
      D'.1 (Sum.inl ⟨c + 2 * m + 2, by omega⟩) = Sum.inl ⟨c + 1, by omega⟩ ∧
      D'.1 (Sum.inl ⟨c, by omega⟩) = Sum.inr ⟨c, by omega⟩ := by
  obtain ⟨D', hD', hb⟩ := exists_hasSmoothing_bandWord k (show c + 1 + 2 * (m + 1) ≤ n + 2 by omega)
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have hm := wordMove_fingerCup_left_end h
  have key : ∀ {N : ℕ}, c + 1 + f + 2 + 2 * m = N →
      ∃ D : Diagram N N,
        HasSmoothing k N (capsWordCups (c + 2) (c + 2) m [.cap c, .cup (c + 1)]) D 0
        ∧ ∀ x y : Fin N, (x : ℕ) = c + 2 * m + 2 → (y : ℕ) = c → D.1 (Sum.inl x) = Sum.inr y := by
    rintro _ rfl
    obtain ⟨D, hD, ha⟩ := exists_hasSmoothing_capCup (k := k) (n := c + 1 + f) (i := c)
      (j := c + 1) (d := c + 2) (e := c + 2) (m := m) (by omega) (by omega) (by omega) (by omega)
    exact ⟨D, hD, fun x y hx hy => ha c (by omega) x y (c + 2) c (by simp) (by simp)
      (by simp; omega) (by simp [hy])⟩
  obtain ⟨D, hD, ha⟩ := key (N := c + 1 + f + 2 * m + 2) (by omega)
  exact ⟨D, D', hD.of_wordMove hm (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings]),
    hD', hb, ha _ _ rfl rfl, hb.bottom _ _ (by simp only; omega) le_rfl (by simp only; omega),
    hb.straight _ (Or.inl (by simp))⟩

variable (k) in
omit [Nontrivial k] in
/-- **The finger of a cup to the right at the end.** -/
theorem exists_hasSmoothing_fingerCup_right (h : c + 1 + 2 * m ≤ n) :
    ∃ D D' : Diagram (n + 2) (n + 2),
      HasSmoothing k (n + 2)
        (.cap (c + 1 + 2 * m) :: capsWordCups (c + 1) (c + 1) m [.cup c]) D 0 ∧
      HasSmoothing k (n + 2) (bandWord c (m + 1)) D' 0 ∧ IsBandDiagram c (m + 1) D' ∧
      D.1 (Sum.inl ⟨c, by omega⟩) = Sum.inr ⟨c + 2 * m + 2, by omega⟩ ∧
      D'.1 (Sum.inl ⟨c, by omega⟩) = Sum.inl ⟨c + 2 * m + 1, by omega⟩ ∧
      D'.1 (Sum.inl ⟨c + 2 * m + 2, by omega⟩) = Sum.inr ⟨c + 2 * m + 2, by omega⟩ := by
  obtain ⟨D', hD', hb⟩ := exists_hasSmoothing_bandWord k (show c + 2 * (m + 1) ≤ n + 2 by omega)
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have hm := wordMove_fingerCup_right_end h
  have key : ∀ {N : ℕ}, c + 1 + f + 2 + 2 * m = N →
      ∃ D : Diagram N N,
        HasSmoothing k N (capsWordCups (c + 1) (c + 1) m [.cap (c + 1), .cup c]) D 0
        ∧ ∀ x y : Fin N, (x : ℕ) = c → (y : ℕ) = c + 2 * m + 2 → D.1 (Sum.inl x) = Sum.inr y := by
    rintro _ rfl
    obtain ⟨D, hD, ha⟩ := exists_hasSmoothing_capCup (k := k) (n := c + 1 + f) (i := c + 1)
      (j := c) (d := c + 1) (e := c + 1) (m := m) (by omega) (by omega) (by omega) (by omega)
    exact ⟨D, hD, fun x y hx hy => ha c (by omega) x y c (c + 2) (by simp) (by simp)
      (by simp [hx]) (by simp; omega)⟩
  obtain ⟨D, hD, ha⟩ := key (N := c + 1 + f + 2 * m + 2) (by omega)
  exact ⟨D, D', hD.of_wordMove hm (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings]),
    hD', hb, ha _ _ rfl rfl, hb.bottom _ _ le_rfl (by simp only; omega) (by simp only; omega),
    hb.straight _ (Or.inr (by simp only; omega))⟩

variable (k) in
omit [Nontrivial k] in
/-- **The finger of a cap to the left at the end.** -/
theorem exists_hasSmoothing_fingerCap_left (h : c + 2 * m + 1 ≤ n) :
    ∃ D D' : Diagram (n + 2) (n + 2),
      HasSmoothing k (n + 2) (capsWordCups (c + 2) c m [.cap (c + 1)] ++ [.cup c]) D 0 ∧
      HasSmoothing k (n + 2) (bandWord (c + 1) (m + 1)) D' 0 ∧
      IsBandDiagram (c + 1) (m + 1) D' ∧
      D.1 (Sum.inr ⟨c + 2 * m + 2, by omega⟩) = Sum.inl ⟨c, by omega⟩ ∧
      D'.1 (Sum.inr ⟨c + 2 * m + 2, by omega⟩) = Sum.inr ⟨c + 1, by omega⟩ ∧
      D'.1 (Sum.inl ⟨c, by omega⟩) = Sum.inr ⟨c, by omega⟩ := by
  obtain ⟨D', hD', hb⟩ := exists_hasSmoothing_bandWord k (show c + 1 + 2 * (m + 1) ≤ n + 2 by omega)
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 2 * m + 1), by omega⟩
  have hm := wordMove_fingerCap_left_end h
  have key : ∀ {N : ℕ}, c + 1 + f + 2 + 2 * m = N →
      ∃ D : Diagram N N,
        HasSmoothing k N (capsWordCups (c + 2) (c + 2) m [.cap (c + 1), .cup c]) D 0
        ∧ ∀ x y : Fin N, (x : ℕ) = c → (y : ℕ) = c + 2 * m + 2 → D.1 (Sum.inl x) = Sum.inr y := by
    rintro _ rfl
    obtain ⟨D, hD, ha⟩ := exists_hasSmoothing_capCup (k := k) (n := c + 1 + f) (i := c + 1)
      (j := c) (d := c + 2) (e := c + 2) (m := m) (by omega) (by omega) (by omega) (by omega)
    exact ⟨D, hD, fun x y hx hy => ha c (by omega) x y c (c + 2) (by simp) (by simp)
      (by simp [hx]) (by simp; omega)⟩
  obtain ⟨D, hD, ha⟩ := key (N := c + 1 + f + 2 * m + 2) (by omega)
  refine ⟨D, D', hD.of_wordMove hm (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings]),
    hD', hb, ?_, hb.top _ _ (by simp only; omega) le_rfl (by simp only; omega),
    hb.straight _ (Or.inl (by simp))⟩
  rw [← ha ⟨c, by omega⟩ ⟨c + 2 * m + 2, by omega⟩ rfl rfl, D.2.1]

variable (k) in
omit [Nontrivial k] in
/-- **The finger of a cap to the right at the end.** -/
theorem exists_hasSmoothing_fingerCap_right (h : c + 1 + 2 * m ≤ n) :
    ∃ D D' : Diagram (n + 2) (n + 2),
      HasSmoothing k (n + 2)
        (capsWordCups (c + 1) (c + 1) m [.cap c] ++ [.cup (c + 1 + 2 * m)]) D 0 ∧
      HasSmoothing k (n + 2) (bandWord c (m + 1)) D' 0 ∧ IsBandDiagram c (m + 1) D' ∧
      D.1 (Sum.inr ⟨c, by omega⟩) = Sum.inl ⟨c + 2 * m + 2, by omega⟩ ∧
      D'.1 (Sum.inr ⟨c, by omega⟩) = Sum.inr ⟨c + 2 * m + 1, by omega⟩ ∧
      D'.1 (Sum.inl ⟨c + 2 * m + 2, by omega⟩) = Sum.inr ⟨c + 2 * m + 2, by omega⟩ := by
  obtain ⟨D', hD', hb⟩ := exists_hasSmoothing_bandWord k (show c + 2 * (m + 1) ≤ n + 2 by omega)
  obtain ⟨f, rfl⟩ : ∃ f, n = c + 1 + f + 2 * m := ⟨n - (c + 1 + 2 * m), by omega⟩
  have hm := wordMove_fingerCap_right_end h
  have key : ∀ {N : ℕ}, c + 1 + f + 2 + 2 * m = N →
      ∃ D : Diagram N N,
        HasSmoothing k N (capsWordCups (c + 1) (c + 1) m [.cap c, .cup (c + 1)]) D 0
        ∧ ∀ x y : Fin N, (x : ℕ) = c + 2 * m + 2 → (y : ℕ) = c → D.1 (Sum.inl x) = Sum.inr y := by
    rintro _ rfl
    obtain ⟨D, hD, ha⟩ := exists_hasSmoothing_capCup (k := k) (n := c + 1 + f) (i := c)
      (j := c + 1) (d := c + 1) (e := c + 1) (m := m) (by omega) (by omega) (by omega) (by omega)
    exact ⟨D, hD, fun x y hx hy => ha c (by omega) x y (c + 2) c (by simp) (by simp)
      (by simp; omega) (by simp [hy])⟩
  obtain ⟨D, hD, ha⟩ := key (N := c + 1 + f + 2 * m + 2) (by omega)
  refine ⟨D, D', hD.of_wordMove hm (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings]),
    hD', hb, ?_, hb.top _ _ le_rfl (by simp only; omega) (by simp only; omega),
    hb.straight _ (Or.inr (by simp only; omega))⟩
  rw [← ha ⟨c + 2 * m + 2, by omega⟩ ⟨c, by omega⟩ rfl rfl, D.2.1]

end FoamCat

end
