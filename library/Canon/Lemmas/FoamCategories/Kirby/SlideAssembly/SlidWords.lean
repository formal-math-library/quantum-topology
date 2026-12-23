/-
The words of a turnback of the slid component at a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandBridges
import Canon.Lemmas.FoamCategories.Kirby.CabledCurl

/-!
# A turnback of the slid component at a band

A band joins `w` parallels beside `N` to as many of them.  A turnback of the slid component among
the `w` leaves `j` of them between itself and the boundary, so that it makes them `w + 2`.  Its
words are those of the band with the turnback in it, at `j + o` caps, and the bridges through which
the other component goes on from it, which start at the parallel next to the band of `j` caps.
There are four cases: the other component is on the left or on the right, and it runs up or down.

At the start of the way the bridge of `o` outer caps straightens to the band with the turnback, and
at the end it is a saddle away from the band of one cap more and is no band of the same caps.
Bridges of one outer cap more are a saddle apart; so are the bridge of no outer cap and the ring of
the other component beside the band, and the band of all caps continued by the turnback and the
bridge of all outer caps.

## Main definitions

* `FoamCat.slidTurn`: the band with the turnback in it, two parallels more beside `N`.
* `FoamCat.slidBridge`: the bridges.
* `FoamCat.slidContinued`: the band of all caps continued by the turnback.

## Main results

* `FoamCat.wordMove_turned_slidTurn`: the band with the turnback in it is a turnback in a band.
* `FoamCat.wordMove_start_slidBridge`: bridges straighten at the start.
* `FoamCat.isApartPair_slidTurn`, `FoamCat.isApartPair_slidBridge`,
  `FoamCat.isApartPair_ring_slidBridge`, `FoamCat.isApartPair_slidContinued`,
  `FoamCat.isApartPair_end_slidBridge`: the saddles.
* `FoamCat.IsBandDiagram.ne_end_slidBridge`: at the end a bridge is no band of the same caps.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece
open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {N w j o n : ℕ}

/-- The band with a turnback of the slid component in it: `j` caps inside, `o` outside, the
turnback among them if there is one outside, the other component on the left if `left`. -/
def slidTurn (left : Bool) (N w j o : ℕ) : List PlanarPiece :=
  capsWordCups (if left then N - j else w + 2 - j) (if left then N - j else w + 2 - j) j
    (bandWord (if left then N + 1 - (j + o) else w + 1 - (j + o)) o)

/-- The bridge of the other component, running up if `up`, from the parallel next to the band of
`j` caps, around `o` outer caps. -/
def slidBridge (left up : Bool) (N w j o : ℕ) : List PlanarPiece :=
  let e := if left then N - j else w + 2 - j
  let c := if left then N + 1 - (j + o) else w + 1 - (j + o)
  let s := if left then 2 else 0
  if up then capsWordCups e (e + s) j (bandWord c o ++ [.cup (c + o)])
  else capsWordCups (e + s) e j (.cap (c + o) :: bandWord c o)

/-- The band of all caps, two more on one side, continued by the turnback of the slid component. -/
def slidContinued (left up : Bool) (N w j : ℕ) : List PlanarPiece :=
  let g := if left then N - w else 0
  let x := if left then N + j else w - j
  if up then .cap x :: (nestedCaps w ++ nestedCups (w + 2)).map (PlanarPiece.move g)
  else (nestedCaps (w + 2) ++ nestedCups w).map (PlanarPiece.move g) ++ [.cup x]

/-- Without outer caps the band with the turnback in it is the band. -/
theorem slidTurn_zero (left : Bool) (N w j : ℕ) :
    slidTurn left N w j 0 = bandWord (if left then N - j else w + 2 - j) j := by
  simp [slidTurn, capsWordCups_nil]

/-- **The band with the turnback in it** is the band with a turnback of the slid component. -/
theorem wordMove_turned_slidTurn (left : Bool) (hN : j + o ≤ N) (hw : j + o ≤ w) :
    WordMove (N + w + 2)
      (.cap (if left then N + j else w - j) ::
        bandWord (if left then N - (j + o) else w - (j + o)) (j + o) ++
          [.cup (if left then N + j else w - j)])
      (slidTurn left N w j (o + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, N + w = n + 2 * j := ⟨N + w - 2 * j, by omega⟩
  rw [show N + w + 2 = n + 2 + 2 * j by omega, Nat.add_comm j o, slidTurn]
  cases left <;> simp only [Bool.false_eq_true, if_false, if_true]
  · have := wordMove_turnedBand_left (c := w - (o + j)) (o := o) (m := j) (n := n) (by omega)
    simpa [show w - (o + j) + o = w - j by omega, show w - j + 2 = w + 2 - j by omega,
      show w + 1 - (j + (o + 1)) = w - (o + j) by omega] using this
  · have := wordMove_turnedBand_right (c := N - (o + j)) (o := o) (m := j) (n := n) (by omega)
    simpa [show N - (o + j) + o = N - j by omega, show N - j + 2 * j = N + j by omega,
      show N + 1 - (j + (o + 1)) = N - (o + j) by omega] using this

/-- **A bridge straightens** at the start of the way. -/
theorem wordMove_start_slidBridge (left up : Bool) (hN : j ≤ N) (hw : j ≤ w)
    (hNo : j + o ≤ N + 1) (hwo : j + o ≤ w + 1) :
    WordMove (N + w + 2)
      (if up then slidBridge left up N w j o ++ [.cap (if left then N - j else w + 2 + j)]
        else .cup (if left then N - j else w + 2 + j) :: slidBridge left up N w j o)
      (slidTurn left N w j o) := by
  obtain ⟨n, hn⟩ : ∃ n, N + w + 2 = n + 2 * j := ⟨N + w + 2 - 2 * j, by omega⟩
  rw [hn, slidTurn]
  cases left <;> cases up <;>
    simp only [slidBridge, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
  · have := wordMove_bridgeCap_right (c := w + 1 - (j + o)) (o := o) (m := j) (n := n) (by omega)
    simpa [show w + 1 - (j + o) + o + 1 = w + 2 - j by omega,
      show w + 2 - j + 2 * j = w + 2 + j by omega] using this
  · have := wordMove_bridgeCup_right (c := w + 1 - (j + o)) (o := o) (m := j) (n := n) (by omega)
      (by omega)
    simpa [show w + 1 - (j + o) + o + 1 = w + 2 - j by omega,
      show w + 2 - j + 2 * j = w + 2 + j by omega] using this
  · have := wordMove_bridgeCap_left (c := N + 1 - (j + o)) (o := o) (m := j) (n := n) (q := N - j)
      (by omega) (by omega)
    simpa [show N + 1 - (j + o) + o = N - j + 1 by omega] using this
  · have := wordMove_bridgeCup_left (c := N + 1 - (j + o)) (o := o) (m := j) (n := n) (q := N - j)
      (by omega) (by omega)
    simpa [show N + 1 - (j + o) + o = N - j + 1 by omega] using this

variable [Nontrivial k]

variable (k) in
/-- **Bands with the turnback in them, one outer cap more**, are a saddle apart. -/
theorem isApartPair_slidTurn (left : Bool) (hN : j + o ≤ N) (hw : j + o ≤ w) :
    IsApartPair k (N + w + 2) (N + w + 2) (slidTurn left N w j o) (slidTurn left N w j (o + 1))
      (-1) := by
  obtain ⟨n, hn⟩ : ∃ n, N + w + 2 = n + 2 * j := ⟨N + w + 2 - 2 * j, by omega⟩
  rw [hn, slidTurn, slidTurn]
  cases left <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rw [show w + 1 - (j + o) = w - (j + o) + 1 by omega,
      show w + 1 - (j + (o + 1)) = w - (j + o) by omega]
    exact (isApartPair_bandWord k (by omega)).nest (by omega) (by omega)
  · rw [show N + 1 - (j + o) = N - (j + o) + 1 by omega,
      show N + 1 - (j + (o + 1)) = N - (j + o) by omega]
    exact (isApartPair_bandWord k (by omega)).nest (by omega) (by omega)

variable (k) in
/-- **Bridges of one outer cap more** are a saddle apart. -/
theorem isApartPair_slidBridge (left up : Bool) (hN : j + o ≤ N) (hw : j + o ≤ w) :
    IsApartPair k (N + w + 2 + if up then 0 else 2) (N + w + 2 + if up then 2 else 0)
      (slidBridge left up N w j o) (slidBridge left up N w j (o + 1)) (-1) := by
  obtain ⟨n, hn⟩ : ∃ n, N + w + 2 = n + 2 * j := ⟨N + w + 2 - 2 * j, by omega⟩
  rw [hn]
  have e₁ : w + 1 - (j + o) = w - (j + o) + 1 := by omega
  have e₂ : w + 1 - (j + (o + 1)) = w - (j + o) := by omega
  have e₃ : N + 1 - (j + o) = N - (j + o) + 1 := by omega
  have e₄ : N + 1 - (j + (o + 1)) = N - (j + o) := by omega
  have e₅ : w - (j + o) + (o + 1) = w - (j + o) + 1 + o := by omega
  have e₆ : N - (j + o) + (o + 1) = N - (j + o) + 1 + o := by omega
  have e₇ : n + 2 * j + 2 = n + 2 + 2 * j := by omega
  cases left <;> cases up <;>
    simp only [slidBridge, Bool.false_eq_true, if_false, if_true, Nat.add_zero, e₁, e₂, e₃, e₄,
      e₅, e₆, e₇]
  · exact isApartPair_bridgeCap k (by omega) (by omega) (by omega) (by omega)
  · exact isApartPair_bridgeCup k (by omega) (by omega) (by omega) (by omega)
  · exact isApartPair_bridgeCap k (by omega) (by omega) (by omega) (by omega)
  · exact isApartPair_bridgeCup k (by omega) (by omega) (by omega) (by omega)

variable (k) in
/-- **The ring beside the band and the bridge of no outer cap** are a saddle apart. -/
theorem isApartPair_ring_slidBridge (left up : Bool) (hN : j ≤ N) (hw : j ≤ w) :
    IsApartPair k (N + w + 2 + if up then 0 else 2) (N + w + 2 + if up then 2 else 0)
      (if up then bandWord (if left then N - j else w + 2 - j) j ++
          [.cup (if left then N - j else w + 2 + j)]
        else .cap (if left then N - j else w + 2 + j) ::
          bandWord (if left then N - j else w + 2 - j) j)
      (slidBridge left up N w j 0) (-1) := by
  have e₁ : w + 1 - j + 1 = w + 2 - j := by omega
  have e₂ : w + 2 - j + 2 * j = w + 2 + j := by omega
  have e₃ : N + 1 - j = N - j + 1 := by omega
  cases left <;> cases up <;>
    simp only [slidBridge, Bool.false_eq_true, if_false, if_true, Nat.add_zero, bandWord_zero,
      List.nil_append]
  · have := isApartPair_fingerCap_right k (c := w + 1 - j) (m := j) (n := N + w + 2) (by omega)
    rwa [e₁, e₂] at this
  · have := isApartPair_fingerCup_right k (c := w + 1 - j) (m := j) (n := N + w + 2) (by omega)
    rwa [e₁, e₂] at this
  · have := isApartPair_fingerCap_left k (c := N - j) (m := j) (n := N + w + 2) (by omega)
    rwa [e₃]
  · have := isApartPair_fingerCup_left k (c := N - j) (m := j) (n := N + w + 2) (by omega)
    rwa [e₃]

omit [Nontrivial k] in
/-- The band of all caps continued by the turnback is the bridge around all of it. -/
theorem wordMove_slidContinued (left up : Bool) (hN : w ≤ N) (hw : j ≤ w) :
    WordMove (N + w + 2 + if up then 0 else 2) (slidContinued left up N w j)
      (slidBridge left up N w j (w + 1 - j)) := by
  obtain ⟨o, rfl⟩ : ∃ o, w = o + j := ⟨w - j, by omega⟩
  rw [show o + j + 1 - j = o + 1 by omega]
  -- the caps and cups of the continued band in the parts of the bridge
  have eA : ∀ g, (nestedCaps (o + j)).map (PlanarPiece.move g) =
      (nestedCaps j).map (PlanarPiece.move (g + o)) ++
        (nestedCaps o).map (PlanarPiece.move g) := fun g => by
    simp [nestedCaps_add o j, List.map_map]
  have eA₂ : ∀ g, (nestedCaps (o + j + 2)).map (PlanarPiece.move g) =
      (nestedCaps j).map (PlanarPiece.move (g + o + 2)) ++
        .cap (g + o + 1) :: (nestedCaps (o + 1)).map (PlanarPiece.move g) := fun g => by
    rw [show o + j + 2 = o + 1 + 1 + j by omega, nestedCaps_add (o + 1 + 1) j,
      nestedCaps_succ (o + 1)]
    simp [List.map_map, Nat.add_assoc]
  have eU : ∀ g, (nestedCups (o + j)).map (PlanarPiece.move g) =
      (nestedCups o).map (PlanarPiece.move g) ++
        (nestedCups j).map (PlanarPiece.move (g + o)) := fun g => by
    simp [nestedCups_add o j, List.map_map]
  have eU₂ : ∀ g, (nestedCups (o + j + 2)).map (PlanarPiece.move g) =
      (nestedCups (o + 1)).map (PlanarPiece.move g) ++
        .cup (g + o + 1) :: (nestedCups j).map (PlanarPiece.move (g + o + 2)) := fun g => by
    rw [show o + j + 2 = o + 1 + 1 + j by omega, nestedCups_add (o + 1 + 1) j,
      nestedCups_succ (o + 1)]
    simp [List.map_map, Nat.add_assoc]
  -- the caps and the outer cups come first
  have down : ∀ g {x x' : List PlanarPiece}, g + 2 * (o + j + 2) ≤ N + (o + j) + 2 + 2 →
      g ≤ N + o - j - 2 * o →
      WordMove (N + o - j) x x' →
      WordMove (N + (o + j) + 2 + 2)
        ((nestedCaps (o + j + 2)).map (PlanarPiece.move g) ++
          ((nestedCups o).map (PlanarPiece.move g) ++ x))
        ((nestedCaps (o + j + 2)).map (PlanarPiece.move g) ++
          ((nestedCups o).map (PlanarPiece.move g) ++ x')) := fun g {x x'} h₁ h₂ hm => by
    refine WordMove.append_left (fits_map_move_nestedCaps h₁) ?_
    rw [wordAfter_map_move_nestedCaps h₁]
    refine WordMove.append_left (fits_map_move_nestedCups (by omega)) ?_
    rw [wordAfter_map_move_nestedCups (by omega)]
    rwa [show N + (o + j) + 2 + 2 - 2 * (o + j + 2) + 2 * o = N + o - j by omega]
  cases left <;> cases up <;>
    simp only [slidContinued, slidBridge, capsWordCups, Bool.false_eq_true, if_false, if_true,
      Nat.add_zero, List.map_append, bandWord]
  · have hm := down 0 (by omega) (by omega) (wordMove_cups_pass_left (c := o) (n := N + o - j)
      (m := j) (.cup o) rfl (by simp [ins]; omega)).symm
    rw [show o + j + 2 - j = o + 2 by omega, show o + j + 1 - (j + (o + 1)) = 0 by omega,
      show o + j - j = o by omega, eA₂, eU, nestedCaps_succ, nestedCups_succ]
    rw [eA₂, nestedCaps_succ] at hm
    simpa [ins, outs] using hm
  · rw [show o + j + 2 - j = o + 2 by omega, show o + j + 1 - (j + (o + 1)) = 0 by omega,
      show o + j - j = o by omega, eA, eU₂, nestedCaps_succ, nestedCups_succ]
    have hm := (wordMove_caps_pass_left (c := o) (n := N + (o + j) + 2) (m := j) (.cap o) rfl
      (by simp [ins]; omega)).append
        (nestedCaps o ++ (nestedCups o ++ .cup o :: .cup (o + 1) ::
          (nestedCups j).map (PlanarPiece.move (o + 2))))
    simpa [ins, outs] using hm
  · obtain ⟨g, rfl⟩ : ∃ g, N = g + (o + j) := ⟨N - (o + j), by omega⟩
    have hm := down g (by omega) (by omega) (wordMove_cups_pass_right (c := g + o)
      (n := g + (o + j) + o - j) (m := j) (.cup 0) (by simp [place, ins]; omega))
    rw [show g + (o + j) + 1 - (j + (o + 1)) = g by omega,
      show g + (o + j) - j = g + o by omega, show g + (o + j) - (o + j) = g by omega, eA₂, eU,
      nestedCaps_succ, nestedCups_succ, show g + (o + j) + j = g + o + 2 * j by omega]
    rw [eA₂, nestedCaps_succ] at hm
    simpa [Nat.add_assoc] using hm
  · obtain ⟨g, rfl⟩ : ∃ g, N = g + (o + j) := ⟨N - (o + j), by omega⟩
    rw [show g + (o + j) + 1 - (j + (o + 1)) = g by omega,
      show g + (o + j) - j = g + o by omega, show g + (o + j) - (o + j) = g by omega, eA, eU₂,
      nestedCaps_succ, nestedCups_succ, show g + (o + j) + j = g + o + 2 * j by omega]
    have hm := (wordMove_caps_pass_right (c := g + o) (n := g + (o + j) + (o + j) + 2) (m := j)
      (.cap 0) (by simp [place, ins]; omega)).symm.append
        ((nestedCaps o).map (PlanarPiece.move g) ++ ((nestedCups o).map (PlanarPiece.move g) ++
          .cup (g + o) :: .cup (g + o + 1) :: (nestedCups j).map (PlanarPiece.move (g + o + 2))))
    simpa [Nat.add_assoc] using hm

variable (k) in
/-- **The band of all caps continued by the turnback and the bridge of all outer caps** are a
saddle apart. -/
theorem isApartPair_slidContinued (left up : Bool) (hN : w ≤ N) (hw : j ≤ w) :
    IsApartPair k (N + w + 2 + if up then 0 else 2) (N + w + 2 + if up then 2 else 0)
      (slidContinued left up N w j) (slidBridge left up N w j (w - j)) (-1) := by
  have hp := (isApartPair_slidBridge k left up (N := N) (w := w) (j := j) (o := w - j) (by omega)
    (by omega)).swap
  rw [show w - j + 1 = w + 1 - j by omega] at hp
  refine hp.ofWordMove (wordMove_slidContinued left up hN hw) (.refl _ _) ?_ hp.planar₁.crossings
  cases left <;> cases up <;>
    simp [slidContinued, PlanarPiece.crossings, wordCrossings_move,
      wordCrossings_of_caps (forall_cap_nestedCaps _),
      wordCrossings_of_cups (forall_cup_nestedCups _)]

variable (k) in
/-- **A bridge at the end of the way is a saddle away from the band of one more.** -/
theorem isApartPair_end_slidBridge (left up : Bool) (hN : j ≤ N) (hw : j ≤ w)
    (hNo : j + o ≤ N + 1) (hwo : j + o ≤ w + 1) :
    IsApartPair k (N + w + 4) (N + w + 4)
      (if up then .cap (if left then N - j else w + 2 + j) :: slidBridge left up N w j o
        else slidBridge left up N w j o ++ [.cup (if left then N - j else w + 2 + j)])
      (bandWord (if left then N + 1 - (j + o) else w + 1 - (j + o)) (j + o + 1)) (-1) := by
  obtain ⟨n, hn⟩ : ∃ n, N + w + 2 = n + 2 * j := ⟨N + w + 2 - 2 * j, by omega⟩
  rw [show N + w + 4 = n + 2 + 2 * j by omega, show j + o + 1 = o + 1 + j by omega]
  cases left <;> cases up <;>
    simp only [slidBridge, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
  · have := isApartPair_bridgeCap_right_band k (c := w + 1 - (j + o)) (o := o) (m := j) (n := n)
      (by omega) (by omega)
    simpa [show w + 1 - (j + o) + o + 1 = w + 2 - j by omega,
      show w + 2 - j + 2 * j = w + 2 + j by omega] using this
  · have := isApartPair_bridgeCup_right_band k (c := w + 1 - (j + o)) (o := o) (m := j) (n := n)
      (by omega) (by omega)
    simpa [show w + 1 - (j + o) + o + 1 = w + 2 - j by omega,
      show w + 2 - j + 2 * j = w + 2 + j by omega] using this
  · have := isApartPair_bridgeCap_left_band k (c := N + 1 - (j + o)) (o := o) (m := j) (n := n)
      (q := N - j) (by omega) (by omega)
    simpa [show N + 1 - (j + o) + o = N - j + 1 by omega] using this
  · have := isApartPair_bridgeCup_left_band k (c := N + 1 - (j + o)) (o := o) (m := j) (n := n)
      (q := N - j) (by omega) (by omega)
    simpa [show N + 1 - (j + o) + o = N - j + 1 by omega] using this

/-- **A bridge at the end of the way is no band of the same caps.** -/
theorem IsBandDiagram.ne_end_slidBridge (left up : Bool) (hN : j ≤ N) (hw : j ≤ w)
    (hNo : j + o ≤ N + 1) (hwo : j + o ≤ w + 1) {off : ℕ} (hn : off + (N + w + 4) ≤ n)
    {D D' : Diagram n n}
    (hD : HasSmoothing k n
      ((if up then .cap (if left then N - j else w + 2 + j) :: slidBridge left up N w j o
        else slidBridge left up N w j o ++ [.cup (if left then N - j else w + 2 + j)]).map
          (PlanarPiece.move off)) D 0)
    (hD' : IsBandDiagram (off + if left then N + 2 - (j + o) else w + 2 - (j + o)) (j + o) D') :
    D ≠ D' := by
  obtain ⟨d, rfl⟩ : ∃ d, n = off + (N + w + 2 + d) + 2 := ⟨n - (off + (N + w + 4)), by omega⟩
  set q := if left then N - j else w + 2 + j with hq
  have hqN : q ≤ N + w + 2 := by rw [hq]; split_ifs <;> omega
  have hb : IsPlanarWord (N + w + 2 + if up then 0 else 2) (N + w + 2 + if up then 2 else 0)
      (slidBridge left up N w j o) := by
    rcases Nat.eq_zero_or_pos o with rfl | ho
    · exact (isApartPair_ring_slidBridge k left up hN hw).planar₁
    · obtain ⟨o, rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
      exact (isApartPair_slidBridge k left up (by omega) (by omega)).planar₁
  have moved : ∀ {a b : ℕ}, IsPlanarWord a b (slidBridge left up N w j o) →
      IsPlanarWord (off + (a + d)) (off + (b + d))
        ((slidBridge left up N w j o).map (PlanarPiece.move off)) := fun {a b} hp =>
    ⟨(hp.fits.pad d).move off, by rw [wordCrossings_move]; exact hp.crossings,
      by rw [(hp.fits.pad d).wordAfter_move, hp.fits.wordAfter_pad, hp.after]⟩
  refine hD'.ne_of_turn (x := off + q) (by omega) ?_ ?_ ?_
  · cases up <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero] at hb hD
    · right
      have hm := moved hb
      rw [show N + w + 2 + 2 = N + w + 4 by omega] at hm
      exact HasSmoothing.inr_cup (b := off + (N + w + 2 + d)) (p := off + q)
        (by simpa [show off + (N + w + 4 + d) = off + (N + w + 2 + d) + 2 by omega] using hm)
        (by simpa [List.map_append, PlanarPiece.move] using hD) (by omega)
    · left
      have hm := moved hb
      rw [show N + w + 2 + 2 = N + w + 4 by omega] at hm
      exact HasSmoothing.inl_cap (n := off + (N + w + 2 + d)) (p := off + q)
        (by simpa [show off + (N + w + 4 + d) = off + (N + w + 2 + d) + 2 by omega] using hm)
        (by simpa [PlanarPiece.move] using hD) (by omega)
  · rw [hq]
    split_ifs <;> omega
  · split_ifs <;> omega

end FoamCat

end
