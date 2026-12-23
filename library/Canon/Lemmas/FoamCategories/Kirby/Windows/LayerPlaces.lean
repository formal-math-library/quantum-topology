/-
The places of the parallels of a cabled layer, and the slides of dots between them.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.WordSlide
import Canon.Lemmas.FoamCategories.Kirby.SegmentEnds
import Canon.Lemmas.FoamCategories.Kirby.States.LayerNormal

/-!
# Places of parallels in a cabled layer

The parallels at a level stand slot by slot, counted from the left.  In a cabled layer the `c`-th
parallel of a segment goes from below to the `c`-th above, across the parallels of the strand
crossed if there is one, and at a cup or a cap the `c`-th goes to the `c`-th from the other side.
A dot slides along each with the sign of the crossings.

## Main definitions

* `FoamCat.slotOffset`: the parallels to the left of a slot.
* `FoamCat.crossedSlot`: the parallels crossed by a segment of a layer.

## Main results

* `FoamCat.slidesPlaces_layer_up`, `FoamCat.slidesPlaces_layer_below`,
  `FoamCat.slidesPlaces_layer_above`: slides along the parallels of a segment.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable (ν : ℕ → ℕ)

/-- The parallels to the left of the slot `P`, when `ν s` parallels stand in each slot of the
segment `s`. -/
def slotOffset (slots : List ℕ) (P : ℕ) : ℕ := ((slots.take P).map ν).sum

variable {p c P i t : ℕ} {mid : List ℕ} {q : ℕ}

/-- A slot left of the piece. -/
theorem slotOffset_left (hP : P ≤ p) :
    slotOffset ν (List.range p ++ mid ++ List.range' c q) P = ((List.range P).map ν).sum := by
  rw [slotOffset, List.append_assoc, List.take_append_of_le_length (by simpa using hP),
    List.take_range, Nat.min_eq_left hP]

/-- A slot of the piece. -/
theorem slotOffset_mid (hi : i ≤ mid.length) :
    slotOffset ν (List.range p ++ mid ++ List.range' c q) (p + i) =
      ((List.range p).map ν).sum + ((mid.take i).map ν).sum := by
  rw [slotOffset, List.append_assoc, List.take_append, List.take_of_length_le (by simp),
    List.take_append_of_le_length (by simp; omega)]
  simp

/-- A slot right of the piece. -/
theorem slotOffset_right :
    slotOffset ν (List.range p ++ mid ++ List.range' c q) (p + mid.length + t) =
      ((List.range p).map ν).sum + (mid.map ν).sum + slotOffset ν (List.range' c q) t := by
  rw [slotOffset, List.take_append, List.take_of_length_le (by simp),
    show p + mid.length + t - (List.range p ++ mid).length = t by simp]
  simp [slotOffset, Nat.add_assoc]

/-- The parallels of all slots. -/
theorem sum_map_slots :
    ((List.range p ++ mid ++ List.range' c q).map ν).sum =
      ((List.range p).map ν).sum + (mid.map ν).sum + ((List.range' c q).map ν).sum := by
  simp [Nat.add_assoc]

variable {ν}

/-- The parallels of a slot have room. -/
theorem slotOffset_add_lt {slots : List ℕ} {s : ℕ} (h : slots[P]? = some s) {a : ℕ}
    (ha : a < ν s) :
    slotOffset ν slots P + a < (slots.map ν).sum := by
  obtain ⟨hP, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_rhs => rw [← List.take_append_drop P slots, List.drop_eq_getElem_cons hP]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, slotOffset]
  omega

variable {r : ℕ}

/-- The parallels crossed by the segment `s` of a layer. -/
def crossedSlot (ν : ℕ → ℕ) (l : TangleLayer r) (s : ℕ) : ℕ :=
  match l.2.1 with
  | .inr (.inr (.inr _)) =>
    if s = l.1.length then ν (l.1.length + 1) else if s = l.1.length + 1 then ν l.1.length else 0
  | _ => 0

variable {k : Type} [CommRing k] {l : TangleLayer r} {e : ℕ → List (TangleStrand r)}
  {s P' a : ℕ}

/-- The parallels left of a piece have room there. -/
theorem range_add_lt (hs : s < p) (ha : a < ν s) :
    ((List.range s).map ν).sum + a < ((List.range p).map ν).sum := by
  have h := slotOffset_add_lt (ν := ν) (slots := List.range p) (List.getElem?_range hs) ha
  rwa [slotOffset, List.take_range, Nat.min_eq_left hs.le] at h

/-- **A parallel that goes up through a layer.** -/
theorem slidesPlaces_layer_up (he : ∀ t < segmentCount l, (e t).length = ν t)
    (hb : (bottomSlots l)[P]? = some s) (ht : (topSlots l)[P']? = some s) (ha : a < ν s) :
    SlidesPlaces (wordComplex k ((bottomSlots l).map ν).sum
        ((cableLayer e l).map PlanarPiece.ofLayer))
      (.inl (slotOffset ν (bottomSlots l) P + a)) (.inr (slotOffset ν (topSlots l) P' + a))
      (crossedSlot ν l s) := by
  have hlt := slotOffset_add_lt hb ha
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    simp only [bottomSlots, topSlots, crossedSlot, segmentCount, layerSegments,
      List.length_append, List.length_mapIdx, List.length_cons, List.length_nil] at *
    generalize hp : pw.length = p at *
    generalize hq : qw.length = q at *
    have he₀ : List.range p ++ List.range' (p + 1) q =
        List.range p ++ ([] : List ℕ) ++ List.range' (p + 1) q := by simp
  · -- a cap
    rw [map_ofLayer_cableLayer_cap, hp, he p (by omega), leftCount_eq (by omega) he]
    generalize hd : ((List.range p).map ν).sum = d
    rw [sum_map_slots, hd] at hlt ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hlt ⊢
    obtain ⟨-, hs⟩ := (getElem?_doubleSlots p q P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_straightSlots p q P' s).1 ht
    have hw := wordAfter_map_move_nestedCaps (μ := ν p) (d := d)
      (n := d + (ν p + (ν p + 0)) + ((List.range' (p + 1) q).map ν).sum) (by omega)
    by_cases hP : P < p
    · obtain rfl : P = s := by rw [hs, if_pos hP]
      obtain rfl : P' = P := by split_ifs at hs' <;> omega
      have hd' := hd ▸ range_add_lt hP ha
      rw [slotOffset_left ν hP.le] at hlt ⊢
      rw [he₀, slotOffset_left ν hP.le]
      have h := upThrough_nestedCaps (k := k) (μ := ν p) (d := d)
        (n := d + (ν p + (ν p + 0)) + ((List.range' (p + 1) q).map ν).sum) (by omega) hlt
        (Or.inl hd')
      rw [if_pos hd'] at h
      exact h.slides (by omega)
    · have hP₂ : p + 2 ≤ P := by split_ifs at hs hs' <;> omega
      obtain ⟨t, rfl⟩ : ∃ t, P = p + [p, p].length + t := ⟨P - (p + 2), by simp; omega⟩
      obtain rfl : P' = p + ([] : List ℕ).length + t := by
        simp at *; split_ifs at hs hs' <;> omega
      rw [slotOffset_right, hd] at hlt ⊢
      rw [he₀, slotOffset_right, hd]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hlt ⊢
      have h := upThrough_nestedCaps (k := k) (μ := ν p) (d := d)
        (n := d + (ν p + (ν p + 0)) + ((List.range' (p + 1) q).map ν).sum) (by omega) hlt
        (Or.inr (by omega))
      rw [if_neg (by omega),
        show d + (ν p + (ν p + 0)) + slotOffset ν (List.range' (p + 1) q) t + a - 2 * ν p =
          d + 0 + slotOffset ν (List.range' (p + 1) q) t + a by omega] at h
      exact h.slides (by omega)
  · -- a cup
    rw [map_ofLayer_cableLayer_cup, hp, he p (by omega), leftCount_eq (by omega) he]
    generalize hd : ((List.range p).map ν).sum = d
    rw [he₀, sum_map_slots, hd] at hlt ⊢
    simp only [List.map_nil, List.sum_nil] at hlt ⊢
    obtain ⟨-, hs⟩ := (getElem?_straightSlots p q P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_doubleSlots p q P' s).1 ht
    have hw := wordAfter_map_move_nestedCups (μ := ν p) (d := d)
      (n := d + 0 + ((List.range' (p + 1) q).map ν).sum) (by omega)
    have h := upThrough_nestedCups (k := k) (μ := ν p) (d := d)
      (n := d + 0 + ((List.range' (p + 1) q).map ν).sum) (by omega) hlt
    by_cases hP : P < p
    · obtain rfl : P = s := by rw [hs, if_pos hP]
      obtain rfl : P' = P := by split_ifs at hs' <;> omega
      rw [slotOffset_left ν hP.le] at hlt h ⊢
      rw [if_pos (hd ▸ range_add_lt hP ha)] at h
      rw [slotOffset_left ν hP.le]
      exact h.slides (by have := hd ▸ range_add_lt (ν := ν) hP ha; omega)
    · obtain ⟨t, rfl⟩ : ∃ t, P = p + ([] : List ℕ).length + t := ⟨P - p, by simp; omega⟩
      obtain rfl : P' = p + [p, p].length + t := by simp at *; split_ifs at hs hs' <;> omega
      rw [slotOffset_right, hd] at hlt h ⊢
      simp only [List.map_nil, List.sum_nil] at hlt h ⊢
      rw [if_neg (by omega),
        show d + 0 + slotOffset ν (List.range' (p + 1) q) t + a + 2 * ν p =
          d + (ν p + (ν p + 0)) + slotOffset ν (List.range' (p + 1) q) t + a by omega] at h
      rw [slotOffset_right, hd]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      exact h.slides (by omega)
  · -- a crossing
    rw [map_ofLayer_cableLayer_cross, hp, he p (by omega), he (p + 1) (by omega),
      leftCount_eq (by omega) he]
    generalize hd : ((List.range p).map ν).sum = d
    rw [sum_map_slots, hd] at hlt ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hlt ⊢
    obtain ⟨-, hs⟩ := (getElem?_crossBottom p q P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_crossTop p q P' s).1 ht
    subst hs
    have h := upThrough_grid (k := k) o (A := ν p) (B := ν (p + 1)) (d := d)
      (n := d + (ν p + (ν (p + 1) + 0)) + ((List.range' (p + 2) q).map ν).sum) (by omega) hlt
    have hw := wordAfter_map_move_grid o (A := ν p) (B := ν (p + 1)) (d := d)
      (n := d + (ν p + (ν (p + 1) + 0)) + ((List.range' (p + 2) q).map ν).sum) (by omega)
    simp only [Nat.add_zero] at hlt h hw ⊢
    rcases (show s < p ∨ s = p ∨ s = p + 1 ∨ p + 2 ≤ s by omega) with hP | hP | hP | hP
    · obtain rfl : P' = s := by split_ifs at hs' <;> omega
      have hd' := hd ▸ range_add_lt hP ha
      rw [slotOffset_left ν hP.le] at hlt h ⊢
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
      rw [slotOffset_left ν hP.le, if_neg (by omega), if_neg (by omega)]
      exact h.slides (by omega)
    · obtain rfl : P' = p + 1 := by split_ifs at hs' <;> omega
      rw [show s = p + 0 by omega, slotOffset_mid ν (by simp), hd] at hlt h ⊢
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at hlt h ⊢
      rw [if_pos (by subst hP; omega), if_pos (by subst hP; omega)] at h
      rw [slotOffset_mid ν (by simp), hd, if_pos trivial]
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      rw [show d + a + ν (p + 1) = d + ν (p + 1) + a by omega] at h
      exact h.slides (by subst hP; omega)
    · obtain rfl : P' = p + 0 := by split_ifs at hs' <;> omega
      subst hP
      rw [slotOffset_mid ν (by simp), hd] at hlt h ⊢
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero] at hlt h ⊢
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)] at h
      rw [slotOffset_left ν le_rfl, hd, if_neg (by omega), if_pos trivial]
      rw [show d + ν P' + a - ν P' = d + a by omega] at h
      exact h.slides (by omega)
    · obtain ⟨t, rfl⟩ : ∃ t, s = p + [p, p + 1].length + t := ⟨s - (p + 2), by simp; omega⟩
      obtain rfl : P' = p + [p + 1, p].length + t := by simp at *; split_ifs at hs' <;> omega
      rw [slotOffset_right, hd] at hlt h ⊢
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        at hlt h ⊢
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
      rw [slotOffset_right, hd, if_neg (by simp; omega), if_neg (by simp; omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [show d + (ν p + ν (p + 1)) = d + (ν (p + 1) + ν p) by omega] at h hw ⊢
      rw [show d + (List.map ν [p, p + 1]).sum = d + (ν (p + 1) + ν p) by simp; omega]
      exact h.slides (by omega)

/-- **A parallel that turns back below a layer.** -/
theorem slidesPlaces_layer_below (he : ∀ t < segmentCount l, (e t).length = ν t)
    (hb : (bottomSlots l)[P]? = some s) (hb' : (bottomSlots l)[P']? = some s) (hlt : P < P')
    (ha : a < ν s) :
    SlidesPlaces (wordComplex k ((bottomSlots l).map ν).sum
        ((cableLayer e l).map PlanarPiece.ofLayer))
      (.inl (slotOffset ν (bottomSlots l) P + a))
      (.inl (slotOffset ν (bottomSlots l) P' + (ν s - 1 - a))) 0 := by
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp only [bottomSlots, segmentCount, layerSegments, List.length_append,
    List.length_mapIdx, List.length_cons, List.length_nil] at *
  · obtain ⟨-, hs⟩ := (getElem?_doubleSlots _ _ P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_doubleSlots _ _ P' s).1 hb'
    generalize hp : pw.length = p at *
    obtain ⟨rfl, rfl, rfl⟩ : p = s ∧ P = p ∧ P' = p + 1 := by
      split_ifs at hs hs' <;> omega
    rw [map_ofLayer_cableLayer_cap, hp, he P (by omega), leftCount_eq (by omega) he,
      slotOffset_mid ν (i := 1) (by simp)]
    rw [slotOffset_left ν le_rfl]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.add_assoc]
    have h := slidesPlaces_nestedCaps (k := k) (μ := ν P) (d := ((List.range P).map ν).sum)
      (n := ((List.range P ++ [P, P] ++ List.range' (P + 1) qw.length).map ν).sum) (t := a)
      (by rw [sum_map_slots]; simp; omega) ha
    rwa [show 2 * ν P - 1 - a = ν P + (ν P - 1 - a) by omega] at h
  · obtain ⟨-, hs⟩ := (getElem?_straightSlots _ _ P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_straightSlots _ _ P' s).1 hb'
    split_ifs at hs hs' <;> omega
  · obtain ⟨-, hs⟩ := (getElem?_crossBottom _ _ P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_crossBottom _ _ P' s).1 hb'
    omega

/-- **A parallel that turns back above a layer.** -/
theorem slidesPlaces_layer_above (he : ∀ t < segmentCount l, (e t).length = ν t)
    (hb : (topSlots l)[P]? = some s) (hb' : (topSlots l)[P']? = some s) (hlt : P < P')
    (ha : a < ν s) :
    SlidesPlaces (wordComplex k ((bottomSlots l).map ν).sum
        ((cableLayer e l).map PlanarPiece.ofLayer))
      (.inr (slotOffset ν (topSlots l) P + a))
      (.inr (slotOffset ν (topSlots l) P' + (ν s - 1 - a))) 0 := by
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp only [bottomSlots, topSlots, segmentCount, layerSegments, List.length_append,
    List.length_mapIdx, List.length_cons, List.length_nil] at *
  · obtain ⟨-, hs⟩ := (getElem?_straightSlots _ _ P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_straightSlots _ _ P' s).1 hb'
    split_ifs at hs hs' <;> omega
  · obtain ⟨-, hs⟩ := (getElem?_doubleSlots _ _ P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_doubleSlots _ _ P' s).1 hb'
    generalize hp : pw.length = p at *
    obtain ⟨rfl, rfl, rfl⟩ : p = s ∧ P = p ∧ P' = p + 1 := by
      split_ifs at hs hs' <;> omega
    rw [map_ofLayer_cableLayer_cup, hp, he P (by omega), leftCount_eq (by omega) he,
      slotOffset_mid ν (i := 1) (by simp)]
    rw [slotOffset_left ν le_rfl]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.add_assoc]
    have h := slidesPlaces_nestedCups (k := k) (μ := ν P) (d := ((List.range P).map ν).sum)
      (n := ((List.range P ++ List.range' (P + 1) qw.length).map ν).sum) (t := a)
      (by simp) ha
    rwa [show 2 * ν P - 1 - a = ν P + (ν P - 1 - a) by omega] at h
  · obtain ⟨-, hs⟩ := (getElem?_crossTop _ _ P s).1 hb
    obtain ⟨-, hs'⟩ := (getElem?_crossTop _ _ P' s).1 hb'
    split_ifs at hs hs' <;> omega

end FoamCat

end
