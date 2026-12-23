/-
Rotating the plat closure of a braid word in the plane.
-/
import Canon.Lemmas.Links3.Braid.PlatTop

/-!
# Rotating a plat closure

A rotation of the plane by half a turn exchanges the caps and the cups of a plat closure. It carries
the picture of a braid word on `2n` strands to that of the word read backwards, in which the strands
are numbered from the other side.

## Main results

* `Braid.rotateWord`: the rotated word.
* `Braid.PlatModel.iso_rotateWord`: its plat closure is the same diagram.
-/

namespace Braid

variable {n : ℕ}

/-- The braid word read backwards, with the strands numbered from the other side. -/
def rotateWord (w : List (Fin (2 * n - 1) × Bool)) : List (Fin (2 * n - 1) × Bool) :=
  (w.map fun x => (x.1.rev, x.2)).reverse

/-- The rotated word has as many letters. -/
theorem length_rotateWord (w : List (Fin (2 * n - 1) × Bool)) :
    (rotateWord w).length = w.length := by
  simp [rotateWord]

/-- The rotation exchanges the parts of a word. -/
theorem rotateWord_append (u v : List (Fin (2 * n - 1) × Bool)) :
    rotateWord (u ++ v) = rotateWord v ++ rotateWord u := by
  simp [rotateWord]

namespace PlatModel

open Diagram

variable (w : List (Fin (2 * n - 1) × Bool))

/-- The half-edge that a half-edge of the picture becomes after the rotation. -/
def rotateHalf (x : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  (w.length - x.1, 2 * n - 1 - x.2.1, !x.2.2)

/-- The letters of the rotated word. -/
theorem getElem?_rotateWord {l : ℕ} (hl : l < w.length) :
    (rotateWord w)[w.length - 1 - l]? = some (w[l].1.rev, w[l].2) := by
  rw [rotateWord, List.getElem?_reverse (by simp; omega)]
  have : (w.map fun x => (x.1.rev, x.2)).length - 1 - (w.length - 1 - l) = l := by simp; omega
  rw [this]
  simp [hl]

/-- The positions that the letters of the rotated word touch. -/
theorem platTouches_rotateWord {l p : ℕ} (hl : l < w.length) (hp : p < 2 * n) :
    platTouches (rotateWord w) (w.length - 1 - l) (2 * n - 1 - p) = platTouches w l p := by
  have h := w[l].1.isLt
  simp only [platTouches, getElem?_rotateWord w hl, List.getElem?_eq_getElem hl, Fin.val_rev]
  rw [Bool.eq_iff_iff]
  simp
  omega

/-- The ends of the crossings after the rotation. -/
theorem platIsDart_rotateHalf {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) :
    platIsDart (rotateWord w) (rotateHalf w x) = platIsDart w x := by
  obtain ⟨l, p, s⟩ := x
  obtain ⟨hl, hp⟩ := (mem_platPoints w _).1 hx
  simp only at hl hp
  cases s
  · by_cases h0 : l = 0
    · subst h0
      change platTouches (rotateWord w) (w.length - 0) (2 * n - 1 - p) = false
      exact platTouches_of_le _ (length_rotateWord w).le _
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [platIsDart_succ_false, ← platTouches_rotateWord w hl hp]
      exact congrArg (fun a => platTouches (rotateWord w) a (2 * n - 1 - p))
        (show w.length - (l + 1) = w.length - 1 - l by omega)
  · by_cases h0 : l = w.length
    · subst h0
      change platIsDart (rotateWord w) (w.length - w.length, _, false) = platTouches w w.length p
      rw [Nat.sub_self, platTouches_of_le w le_rfl]
      rfl
    · have h1 : w.length - l = (w.length - 1 - l) + 1 := by omega
      rw [platIsDart_true, ← platTouches_rotateWord w (lt_of_le_of_ne hl h0) hp]
      change platIsDart (rotateWord w) (w.length - l, _, false) = _
      rw [h1, platIsDart_succ_false]

/-- The partner of a position counted from the other side. -/
theorem platMate_rev {p : ℕ} (hp : p < 2 * n) :
    platMate (2 * n - 1 - p) = 2 * n - 1 - platMate p := by
  unfold platMate
  split_ifs <;> omega

/-- The steps of the walks after the rotation. -/
theorem platStep_rotateHalf {x : ℕ × ℕ × Bool} (hx : x ∈ platPoints w) :
    platStep (rotateWord w) (rotateHalf w x) = rotateHalf w (platStep w x) := by
  obtain ⟨l, p, s⟩ := x
  obtain ⟨hl, hp⟩ := (mem_platPoints w _).1 hx
  simp only at hl hp
  cases s
  · change platStep (rotateWord w) (w.length - l, 2 * n - 1 - p, true) = _
    rw [platStep_true, platStep_false, length_rotateWord]
    by_cases h0 : 0 < l
    · rw [if_pos h0, if_pos (by omega)]
      exact Prod.ext (by simp [rotateHalf]; omega) rfl
    · obtain rfl : l = 0 := by omega
      rw [if_neg h0, if_neg (by omega), platMate_rev hp]
      rfl
  · change platStep (rotateWord w) (w.length - l, 2 * n - 1 - p, false) = _
    rw [platStep_true, platStep_false]
    by_cases h0 : l < w.length
    · rw [if_pos h0, if_pos (by omega)]
      exact Prod.ext (by simp [rotateHalf]; omega) rfl
    · rw [if_neg h0, if_neg (by omega), platMate_rev hp]
      rfl

variable {w}

/-- The walks after the rotation. -/
theorem Reach.rotate {x y : ℕ × ℕ × Bool} (h : Reach w x y) (hx : x ∈ platPoints w) :
    Reach (rotateWord w) (rotateHalf w x) (rotateHalf w y) := by
  revert hx
  refine h.induction (motive := fun x => x ∈ platPoints w →
    Reach (rotateWord w) (rotateHalf w x) (rotateHalf w y)) (fun hy => ?_) fun z hz _ ih hz' => ?_
  · exact .refl ((platIsDart_rotateHalf w hy).trans h.isDart)
  · refine .step ((platIsDart_rotateHalf w hz').trans hz) ?_
    rw [platStep_rotateHalf w hz']
    exact ih (platFlip_mem w (platAcross_mem w hz'))

variable (w)

/-- The crossing that a crossing becomes after the rotation. -/
def rotateCrossing : Fin w.length ≃ Fin (rotateWord w).length :=
  Fin.revPerm.trans (finCongr (length_rotateWord w).symm)

/-- The letters at the crossings after the rotation. -/
theorem get_rotateCrossing (c : Fin w.length) :
    (rotateWord w).get (rotateCrossing w c) = ((w.get c).1.rev, (w.get c).2) := by
  have h := getElem?_rotateWord w c.isLt
  have h1 : (rotateCrossing w c).val = w.length - 1 - c.val := by
    change w.length - (c.val + 1) = _
    omega
  rw [← h1, List.getElem?_eq_getElem (rotateCrossing w c).isLt] at h
  exact Option.some.inj h

/-- The signs of the letters after the rotation. -/
theorem get_rotateCrossing_snd (c : Fin w.length) :
    ((rotateWord w).get (rotateCrossing w c)).2 = (w.get c).2 := by
  rw [get_rotateCrossing]

/-- The ends of the crossings after the rotation, as half-edges. -/
theorem platDart_rotateCrossing (d : Fin w.length × ZMod 4) :
    platDart (rotateWord w) (rotateCrossing w d.1, d.2 + 2) = rotateHalf w (platDart w d) := by
  obtain ⟨c, s⟩ := d
  have hg := get_rotateCrossing w c
  have h1 : (rotateCrossing w c).val = w.length - (c.val + 1) := rfl
  have hc := c.isLt
  have hi := (w.get c).1.isLt
  have e1 : (w.get c).1.rev.val = 2 * n - 1 - ((w.get c).1.val + 1) := Fin.val_rev _
  have e2 : (w.get c).1.rev.val + 1 = 2 * n - 1 - (w.get c).1.val := by omega
  have e3 : w.length - (c.val + 1) + 1 = w.length - c.val := by omega
  have h4 : ∀ s : ZMod 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  rcases h4 s with rfl | rfl | rfl | rfl
  · change platDart (rotateWord w) (rotateCrossing w c, 2) = _
    rw [platDart_two, hg, h1]
    exact Prod.ext rfl (Prod.ext e1 rfl)
  · change platDart (rotateWord w) (rotateCrossing w c, 3) = _
    rw [platDart_three, hg, h1]
    exact Prod.ext e3 (Prod.ext e1 rfl)
  · change platDart (rotateWord w) (rotateCrossing w c, 0) = _
    rw [platDart_zero, hg, h1]
    exact Prod.ext e3 (Prod.ext e2 rfl)
  · change platDart (rotateWord w) (rotateCrossing w c, 1) = _
    rw [platDart_one, hg, h1]
    exact Prod.ext rfl (Prod.ext e2 rfl)

/-- The arcs after the rotation. -/
theorem Reach.rotateCrossing {d d' : Fin w.length × ZMod 4}
    (h : Reach w (platFlip (platDart w d)) (platDart w d')) :
    Reach (rotateWord w) (platFlip (platDart (rotateWord w) (rotateCrossing w d.1, d.2 + 2)))
      (platDart (rotateWord w) (rotateCrossing w d'.1, d'.2 + 2)) := by
  rw [platDart_rotateCrossing, platDart_rotateCrossing]
  exact h.rotate (platFlip_mem w (platDart_spec w d).1)

/-- **Rotation of a plat closure.** If every position is touched by a letter, the plat closures of a
word and of the rotated word are the same diagram. -/
theorem iso_rotateWord (hw : ∀ p < 2 * n, ∃ l, platTouches w l p = true) :
    (platClosure n w).Iso (platClosure n (rotateWord w)) := by
  have hw' : ∀ p < 2 * n, ∃ l, platTouches (rotateWord w) l p = true := fun p hp => by
    obtain ⟨l, hl⟩ := hw (2 * n - 1 - p) (by omega)
    have hlt : l < w.length := by
      by_contra h
      rw [platTouches_of_le w (not_lt.1 h)] at hl
      exact Bool.noConfusion hl
    refine ⟨w.length - 1 - l, ?_⟩
    rw [← platTouches_rotateWord w hlt (by omega), show 2 * n - 1 - (2 * n - 1 - p) = p by omega]
      at hl
    exact hl
  refine ⟨by rw [loops_eq_zero hw, loops_eq_zero hw'], rotateCrossing w, fun _ => 2,
    fun c i => ?_, fun c i => ?_⟩
  · exact edge_eq_of_reach (reach_edge w (c, i)).rotateCrossing
  · have h : ∀ i : ZMod 4, decide (i + 2 = 1 ∨ i + 2 = 3) = decide (i = 1 ∨ i = 3) := by decide
    exact congrArg₂ (fun a b : Bool => a == b) (h i) (get_rotateCrossing_snd w c)

end PlatModel

end Braid
