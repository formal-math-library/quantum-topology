/-
Old parallels pass the junctions of a cable straight.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnbackDots
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MarkedSlides
import Canon.Lemmas.FoamCategories.Kirby.BlockForms

/-!
# Straight strands

A strand that passes all the turnbacks of a word has the same dots at both ends.  In the junctions
of a cable the old parallels are such strands.

## Main definitions

* `FoamCat.RunsStraight`: straight strands of a word.
* `FoamCat.oldPlace`, `FoamCat.rowPlace`: the places of old parallels.

## Main results

* `FoamCat.RunsStraight.topDot_eq`: the dots at their ends agree.
* `FoamCat.runsStraight_rowWord`: old parallels pass a junction.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat
open PlanarPiece
variable {k : Type} [CommRing k] {n : ℕ}

/-- A strand passes a word straight, from the place `x` below to `y` above. -/
def RunsStraight : List PlanarPiece → ℕ → ℕ → Prop
  | [], x, y => x = y
  | t :: w, x, y => ∃ z, (x < t.place ∧ z = x ∨ t.place + t.ins ≤ x ∧ z + t.ins = x + t.outs) ∧
      RunsStraight w z y

namespace RunsStraight

theorem append : ∀ {v w : List PlanarPiece} {x y z : ℕ}, RunsStraight v x y → RunsStraight w y z →
    RunsStraight (v ++ w) x z
  | [], _, _, _, _, h, h' => h.symm ▸ h'
  | _ :: _, _, _, _, _, ⟨t, ht, h⟩, h' => ⟨t, ht, h.append h'⟩

theorem move (c : ℕ) : ∀ {w : List PlanarPiece} {x y : ℕ}, RunsStraight w x y →
    RunsStraight (w.map (PlanarPiece.move c)) (c + x) (c + y)
  | [], _, _, h => congrArg (c + ·) h
  | t :: w, x, y, ⟨z, hz, h⟩ =>
    ⟨c + z, by simp only [place_move, ins_move, outs_move]; omega, h.move c⟩

theorem of_lt {c x : ℕ} (hx : x < c) : ∀ w : List PlanarPiece,
    RunsStraight (w.map (PlanarPiece.move c)) x x
  | [] => rfl
  | t :: w => ⟨x, Or.inl ⟨by rw [place_move]; omega, rfl⟩, of_lt hx w⟩

/-- The dots at the two ends of a straight strand agree. -/
theorem topDot_eq : ∀ {n : ℕ} {w : List PlanarPiece} {x y : ℕ}, RunsStraight w x y → Fits n w →
    (∀ t ∈ w, t.crossings = 0) → x < n →
      topRimDot (wordComplex k n w) y = bottomDot (wordComplex k n w) x
  | _, [], _, _, h, _, _, _ => h ▸ topDot_straight _
  | n, t :: w, x, y, ⟨z, hz, h⟩, hf, hc, hx => by
    have ht := hc t List.mem_cons_self
    have ha := after_add_ins hf.1
    have hf₁ := hf.1
    have h₁ := h.topDot_eq hf.2 (fun t h => hc t (List.mem_cons_of_mem _ h)) (by omega)
    have h₂ := topDot_turnback (k := k) ht hf.1 hx hz
    refine Sum.inr_injective ((upper_topDot _ _ y).symm.trans ((congrArg
      (fun A => Spot.upper (.inr A) _) h₁).trans ((upper_bottomDot _ _ z).trans ((congrArg
        (fun A => Spot.lower _ (.inr A)) h₂).trans (lower_bottomDot _ _ x)))))

end RunsStraight

/-! ### Old parallels -/

variable {r a : ℕ}

/-- The place of the old parallel `u` among `n` parallels of a strand with `b` old ones. -/
def oldPlace (a : ℕ) (x : TangleStrand r) (b n u : ℕ) : ℕ :=
  if n = b ∨ u < turnbackPlace a x b n then u else u + 2

theorem runsStraight_slotWord (x : TangleStrand r) {b A B u : ℕ} (hA : A = b ∨ A = b + 2 ∧ a ≤ b)
    (hB : B = b ∨ B = b + 2 ∧ a ≤ b) :
    RunsStraight (slotWord a x A B) (oldPlace a x b A u) (oldPlace a x b B u) := by
  rcases hA with rfl | ⟨rfl, ha⟩ <;> rcases hB with rfl | ⟨rfl, hb⟩
  · simp [slotWord, turnback, RunsStraight]
  · simp only [slotWord, turnback, if_true, oldPlace, true_or, Nat.add_eq_left, OfNat.ofNat_ne_zero,
      false_or]
    refine ⟨_, ?_, rfl⟩
    simp only [place, ins, outs]
    split_ifs <;> omega
  · have e := (turnbackPlace_le ha x).2
    simp only [slotWord, turnback, e, oldPlace, Nat.add_eq_left, OfNat.ofNat_ne_zero, false_or,
      true_or, if_true, show B ≠ B + 2 + 2 by omega, if_false]
    refine ⟨_, ?_, rfl⟩
    simp only [place, ins, outs]
    split_ifs <;> omega
  · simp [slotWord, turnback, RunsStraight]

/-- The multiplicity `n` of a strand with `b` old parallels: they are all, or there is one new pair
after the first `a` of them. -/
def IsOldCount (a b n : ℕ) : Prop := n = b ∨ n = b + 2 ∧ a ≤ b

theorem oldPlace_lt (x : TangleStrand r) {b n u : ℕ} (h : IsOldCount a b n) (hu : u < b) :
    oldPlace a x b n u < n := by
  rcases h with rfl | ⟨rfl, -⟩ <;> unfold oldPlace <;> split_ifs <;> omega

theorem isOldCount_of_isGrown {b : Option (Fin r) → ℕ} {i : Fin r} {c : Option (Fin r)} {A : ℕ}
    (ha : a ≤ b (some i)) (h : IsGrown b i c A) : IsOldCount a (b c) A := by
  rcases h with h | ⟨rfl, h⟩
  exacts [Or.inl h, Or.inr ⟨h, ha⟩]

/-- The strands on the right pass a turnback. -/
theorem runsStraight_slotWord_right (x : TangleStrand r) {A B : ℕ} (h : IsTurnback a A B) (z : ℕ) :
    RunsStraight (slotWord a x A B) (A + z) (B + z) := by
  have hp := h.turnbackPlace x
  rcases hp with e | ⟨e, h⟩ | ⟨e, h⟩
  · rw [slotWord, turnback, if_neg (by omega), if_neg (by omega)]
    exact congrArg (· + z) e.symm
  · rw [slotWord, turnback, if_pos e]
    exact ⟨_, Or.inr ⟨by simp only [place, ins]; omega, by simp only [ins, outs]; omega⟩, rfl⟩
  · rw [slotWord, turnback, if_neg (by omega), if_pos e]
    exact ⟨_, Or.inr ⟨by simp only [place, ins]; omega, by simp only [ins, outs]; omega⟩, rfl⟩

/-- The place of the old parallel `u` of the strand number `s` in a row with multiplicities, where
a strand of the component `c` has `b c` old parallels. -/
def rowPlace (a : ℕ) (b : Option (Fin r) → ℕ) : List (TangleStrand r) → List ℕ → ℕ → ℕ → ℕ
  | x :: _, A :: _, 0, u => oldPlace a x (b x.1) A u
  | _ :: w, A :: As, s + 1, u => A + rowPlace a b w As s u
  | _, _, _, _ => 0

theorem rowPlace_lt {b : Option (Fin r) → ℕ} : ∀ {w : List (TangleStrand r)} {A : List ℕ},
    List.Forall₂ (fun x A => IsOldCount a (b x.1) A) w A → ∀ {s U : ℕ} {x : TangleStrand r},
      w[s]? = some x → U < b x.1 → rowPlace a b w A s U < A.sum
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | x :: w, A :: As, .cons hA hAs, 0, U, y, h, hU => by
    obtain rfl : x = y := by simpa using h
    have := oldPlace_lt x hA hU
    rw [rowPlace, List.sum_cons]
    omega
  | x :: w, A :: As, .cons hA hAs, s + 1, U, y, h, hU => by
    rw [rowPlace, List.sum_cons]
    exact Nat.add_lt_add_left (rowPlace_lt hAs (by simpa using h) hU) A

/-- Old parallels pass a junction. -/
theorem runsStraight_rowWord {b : Option (Fin r) → ℕ} : ∀ {w : List (TangleStrand r)}
    {A B : List ℕ},
    List.Forall₂ (fun x A => IsOldCount a (b x.1) A) w A →
    List.Forall₂ (fun x A => IsOldCount a (b x.1) A) w B → ∀ {s u : ℕ} {x : TangleStrand r},
      w[s]? = some x → u < b x.1 →
        RunsStraight (rowWord a w A B) (rowPlace a b w A s u) (rowPlace a b w B s u)
  | _, _, _, .nil, .nil, _, _, _, h, _ => by simp at h
  | x :: w, A :: As, B :: Bs, .cons hA hAs, .cons hB hBs, 0, u, y, h, hu => by
    obtain rfl : x = y := by simpa using h
    rw [rowWord_cons]
    exact (runsStraight_slotWord x hA hB).append (.of_lt (oldPlace_lt x hB hu) _)
  | x :: w, A :: As, B :: Bs, .cons hA hAs, .cons hB hBs, s + 1, u, y, h, hu => by
    rw [rowWord_cons]
    refine (runsStraight_slotWord_right x ?_ _).append
      ((runsStraight_rowWord hAs hBs (by simpa using h) hu).move B)
    rcases hA with rfl | ⟨rfl, ha⟩ <;> rcases hB with rfl | ⟨rfl, hb⟩
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨rfl, hb⟩), Or.inr (Or.inr ⟨rfl, ha⟩), Or.inl rfl]

end FoamCat

end
