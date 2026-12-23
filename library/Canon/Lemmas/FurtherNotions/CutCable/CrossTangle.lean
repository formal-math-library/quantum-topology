/-
The tangle in which two bands of parallel strands cross.
-/
import Canon.Lemmas.FurtherNotions.CutCable.Absorption

/-!
# The crossing of two bands

Here `n` strands from the left cross `m` strands from the right.  The crossings are the letters of a
word, one for each pair of strands, and every strand runs from each of its crossings to the next.

## Main definitions

* `FurtherNotions.CutCable.crossWord`, `FurtherNotions.CutCable.crossArcs`: the word and its diagram.
* `FurtherNotions.CutCable.crossLetter`: the letter of a pair of strands.

## Main results

* `FurtherNotions.CutCable.crossArcs_cases`: the arcs between the crossings.
* `FurtherNotions.CutCable.isLinked_crossArcs`: the crossings are connected.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram

variable {n m : ℕ}

/-- The word of the crossings of `n` strands with `m` strands. -/
def crossWord (n m : ℕ) : List (Fin (n + m - 1)) := finWord (n + m - 1) (gridWord n m)

/-- The values of its letters. -/
theorem map_val_crossWord (n m : ℕ) : (crossWord n m).map Fin.val = gridWord n m :=
  map_val_finWord fun x hx => by have := lt_of_mem_gridWord x hx; omega

/-- There are `m * n` crossings. -/
theorem length_crossWord (n m : ℕ) : (crossWord n m).length = m * n := by
  rw [← List.length_map Fin.val, map_val_crossWord, length_gridWord]

/-- The letter of the crossing of the strand `a` from the right with the strand `b` from the
left. -/
def crossLetter : Fin m × Fin n ≃ Fin (crossWord n m).length :=
  ((Fin.revPerm.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans
    (finCongr (length_crossWord n m).symm)

/-- Its place in the word. -/
theorem val_crossLetter (a : Fin m) (b : Fin n) :
    (crossLetter (a, b) : ℕ) = b + n * (m - (a + 1)) := by
  simp [crossLetter, finProdFinEquiv, Fin.val_rev]

/-- The value of a letter. -/
theorem val_get_crossLetter (a : Fin m) (b : Fin n) :
    (((crossWord n m).get (crossLetter (a, b)) : Fin (n + m - 1)) : ℕ) = a + b := by
  have h := getElem?_gridWord (n := n) (show m - (a + 1 : ℕ) < m by omega) b.isLt
  rw [← map_val_crossWord, ← val_crossLetter a b, List.getElem?_map,
    List.getElem?_eq_getElem (crossLetter (a, b)).isLt, Option.map_some, Option.some_inj] at h
  refine h.trans ?_
  have := a.isLt
  omega

/-- The order of the letters. -/
theorem crossLetter_lt_iff {a a' : Fin m} {b b' : Fin n} :
    crossLetter (a, b) < crossLetter (a', b') ↔ (a' : ℕ) < a ∨ (a' : ℕ) = a ∧ (b : ℕ) < b' := by
  have key : ∀ {u v : Fin m} (x y : Fin n), (u : ℕ) < v →
      (crossLetter (v, x) : ℕ) < crossLetter (u, y) := fun {u v} x y huv => by
    rw [val_crossLetter, val_crossLetter]
    have h := Nat.mul_le_mul_left n (show m - (v + 1 : ℕ) + 1 ≤ m - (u + 1 : ℕ) by omega)
    rw [Nat.mul_succ] at h
    have := x.isLt
    omega
  rw [Fin.lt_def]
  constructor
  · intro h
    rcases lt_trichotomy (a' : ℕ) a with h' | h' | h'
    · exact Or.inl h'
    · obtain rfl : a' = a := Fin.ext h'
      rw [val_crossLetter, val_crossLetter] at h
      exact Or.inr ⟨rfl, by omega⟩
    · exact absurd (key b' b h') (by omega)
  · rintro (h | ⟨h, h'⟩)
    · exact key b b' h
    · obtain rfl : a' = a := Fin.ext h
      rw [val_crossLetter, val_crossLetter]
      omega

/-- The corner at the upper left or right of a letter. -/
theorem upperCorner_crossLetter (a : Fin m) (b : Fin n) (c : ℕ) :
    upperCorner (N := n + m) ((crossWord n m).get (crossLetter (a, b))) c =
      if c = a + b then 3 else 2 := by
  rw [upperCorner, val_get_crossLetter]

/-- The corner at the lower left or right of a letter. -/
theorem lowerCorner_crossLetter (a : Fin m) (b : Fin n) (c : ℕ) :
    lowerCorner (N := n + m) ((crossWord n m).get (crossLetter (a, b))) c =
      if c = a + b then 0 else 1 := by
  rw [lowerCorner, val_get_crossLetter]

/-- The columns of a letter. -/
theorem touches_crossLetter {a : Fin m} {b : Fin n} {c : ℕ} :
    Touches (N := n + m) ((crossWord n m).get (crossLetter (a, b))) c ↔
      c = a + b ∨ c = a + b + 1 := by
  rw [Touches, val_get_crossLetter]

/-- The tangle in which `n` strands from the left cross `m` strands from the right. -/
abbrev crossArcs (n m : ℕ) : ArcDiagram (Fin (crossWord n m).length) (fun _ => 4)
    ((n + m) + (n + m)) :=
  wordArcs (crossWord n m)

/-- A point of a crossing. -/
abbrev crossEnd (a : Fin m) (b : Fin n) (q : Fin 4) :
    ArcEnd (Fin (crossWord n m).length) (fun _ => 4) ((n + m) + (n + m)) :=
  Sum.inr ⟨crossLetter (a, b), q⟩

/-- The strands from the left start at the strand `0` from the right. -/
theorem crossArcs_pair_bottom_left (b : Fin n) {a : Fin m} (ha : (a : ℕ) = 0) :
    (crossArcs n m).pair (Sum.inl (boundaryEquiv (n + m) (n + m) (Sum.inl (b.castAdd m)))) =
      crossEnd a b 0 := by
  rw [wordArcs_pair_bottom (p := crossLetter (a, b))
    (touches_crossLetter.2 (Or.inl (by simp [ha]))) fun r hr ht => ?_, lowerCorner_crossLetter,
    if_pos (by simp [ha])]
  obtain ⟨⟨a', b'⟩, rfl⟩ := crossLetter.surjective r
  rcases crossLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
    rcases touches_crossLetter.1 ht with e | e <;> rw [Fin.val_castAdd] at e <;> omega

/-- The strands from the right end at the strand `0` from the left. -/
theorem crossArcs_pair_top_left (a : Fin m) {b : Fin n} (hb : (b : ℕ) = 0) {c : Fin (n + m)}
    (hc : (c : ℕ) = a) : (crossArcs n m).pair
      (Sum.inl (boundaryEquiv (n + m) (n + m) (Sum.inr c))) = crossEnd a b 3 := by
  rw [wordArcs_pair_top (p := crossLetter (a, b))
    (touches_crossLetter.2 (Or.inl (by simp [hb, hc]))) fun r hr ht => ?_, upperCorner_crossLetter,
    if_pos (by simp [hb, hc])]
  obtain ⟨⟨a', b'⟩, rfl⟩ := crossLetter.surjective r
  rcases crossLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
    rcases touches_crossLetter.1 ht with e | e <;> rw [hc] at e <;> omega

/-- The strands from the right start at the last strand from the left. -/
theorem crossArcs_pair_bottom_right (t : Fin m) {b : Fin n} (hb : (b : ℕ) + 1 = n) :
    (crossArcs n m).pair (Sum.inl (boundaryEquiv (n + m) (n + m) (Sum.inl (t.natAdd n)))) =
      crossEnd t b 1 := by
  rw [wordArcs_pair_bottom (p := crossLetter (t, b))
    (touches_crossLetter.2 (Or.inr (by simp; omega))) fun r hr ht => ?_, lowerCorner_crossLetter,
    if_neg (by simp; omega)]
  obtain ⟨⟨a', b'⟩, rfl⟩ := crossLetter.surjective r
  rcases crossLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
    rcases touches_crossLetter.1 ht with e | e <;> rw [Fin.val_natAdd] at e <;> omega

/-- The strands from the left end at the last strand from the right. -/
theorem crossArcs_pair_top_right (t : Fin n) {a : Fin m} (ha : (a : ℕ) + 1 = m) {c : Fin (n + m)}
    (hc : (c : ℕ) = m + t) : (crossArcs n m).pair
      (Sum.inl (boundaryEquiv (n + m) (n + m) (Sum.inr c))) = crossEnd a t 2 := by
  rw [wordArcs_pair_top (p := crossLetter (a, t))
    (touches_crossLetter.2 (Or.inr (by omega))) fun r hr ht => ?_, upperCorner_crossLetter,
    if_neg (by omega)]
  obtain ⟨⟨a', b'⟩, rfl⟩ := crossLetter.surjective r
  rcases crossLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
    rcases touches_crossLetter.1 ht with e | e <;> rw [hc] at e <;> omega

/-- A strand from the right runs on to the next strand from the left. -/
theorem crossArcs_pair_over (a : Fin m) {b b' : Fin n} (hb : (b' : ℕ) = b + 1) :
    (crossArcs n m).pair (crossEnd a b 1) = crossEnd a b' 3 := by
  have hc : (a : ℕ) + b + 1 < n + m := by omega
  have h := wordArcs_pair_between (c := ⟨a + b + 1, hc⟩) (p := crossLetter (a, b))
    (q := crossLetter (a, b')) (crossLetter_lt_iff.2 (Or.inr ⟨rfl, by omega⟩))
    (touches_crossLetter.2 (Or.inr rfl))
    (touches_crossLetter.2 (Or.inl (by simp [hb]; omega))) fun r hr hr' ht => ?_
  · rwa [lowerCorner_crossLetter, upperCorner_crossLetter, if_neg (by simp),
      if_pos (by simp [hb]; omega)] at h
  · obtain ⟨⟨x, y⟩, rfl⟩ := crossLetter.surjective r
    rcases crossLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
      rcases crossLetter_lt_iff.1 hr' with g | ⟨g, g'⟩ <;> omega

/-- A strand from the left runs on to the next strand from the right. -/
theorem crossArcs_pair_under (b : Fin n) {a a' : Fin m} (ha : (a' : ℕ) = a + 1) :
    (crossArcs n m).pair (crossEnd a b 2) = crossEnd a' b 0 := by
  have hc : (a : ℕ) + b + 1 < n + m := by omega
  have h := wordArcs_pair_between (c := ⟨a + b + 1, hc⟩) (p := crossLetter (a', b))
    (q := crossLetter (a, b)) (crossLetter_lt_iff.2 (Or.inl (by omega)))
    (touches_crossLetter.2 (Or.inl (by simp [ha]; omega)))
    (touches_crossLetter.2 (Or.inr rfl)) fun r hr hr' ht => ?_
  · rw [lowerCorner_crossLetter, upperCorner_crossLetter, if_pos (by simp [ha]; omega),
      if_neg (by simp)] at h
    exact (congrArg _ h.symm).trans ((crossArcs n m).pair_pair _)
  · obtain ⟨⟨x, y⟩, rfl⟩ := crossLetter.surjective r
    rcases crossLetter_lt_iff.1 hr with h | ⟨h, h'⟩ <;>
      rcases crossLetter_lt_iff.1 hr' with g | ⟨g, g'⟩ <;>
        rcases touches_crossLetter.1 ht with e | e <;> dsimp only at e <;> omega

/-- Every marked point of the edges runs to a crossing. -/
theorem exists_crossArcs_pair (hn : 0 < n) (hm : 0 < m) (p : Fin ((n + m) + (n + m))) :
    ∃ y, (crossArcs n m).pair (Sum.inl p) = Sum.inr y := by
  obtain ⟨c | c, rfl⟩ := (boundaryEquiv (n + m) (n + m)).surjective p
  · induction c using Fin.addCases with
    | left b => exact ⟨_, crossArcs_pair_bottom_left b (a := ⟨0, hm⟩) rfl⟩
    | right t => exact ⟨_, crossArcs_pair_bottom_right t (b := ⟨n - 1, by omega⟩) (by
        dsimp only
        omega)⟩
  · rcases lt_or_ge (c : ℕ) m with h | h
    · exact ⟨_, crossArcs_pair_top_left ⟨c, h⟩ (b := ⟨0, hn⟩) rfl rfl⟩
    · exact ⟨_, crossArcs_pair_top_right ⟨c - m, by omega⟩ (a := ⟨m - 1, by omega⟩) (by
        dsimp only
        omega) (by
        dsimp only
        omega)⟩

/-- **The arcs between the crossings**: each strand runs from one crossing to the next. -/
theorem crossArcs_cases {motive : (Σ _ : Fin (crossWord n m).length, Fin 4) →
      (Σ _ : Fin (crossWord n m).length, Fin 4) → Prop}
    (symm : ∀ z z', motive z z' → motive z' z)
    (right : ∀ (a : Fin m) (b b' : Fin n), (b' : ℕ) = b + 1 →
      motive ⟨crossLetter (a, b), 1⟩ ⟨crossLetter (a, b'), 3⟩)
    (left : ∀ (b : Fin n) (a a' : Fin m), (a' : ℕ) = a + 1 →
      motive ⟨crossLetter (a, b), 2⟩ ⟨crossLetter (a', b), 0⟩)
    (z z' : Σ _ : Fin (crossWord n m).length, Fin 4)
    (h : (crossArcs n m).pair (Sum.inr z) = Sum.inr z') : motive z z' := by
  have back : ∀ {x y}, (crossArcs n m).pair x = y → (crossArcs n m).pair y = x :=
    fun h => by rw [← h, (crossArcs n m).pair_pair]
  obtain ⟨l, q⟩ := z
  obtain ⟨⟨a, b⟩, rfl⟩ := crossLetter.surjective l
  have off : ∀ {p}, (crossArcs n m).pair (Sum.inl p) = crossEnd a b q →
      motive ⟨crossLetter (a, b), q⟩ z' :=
    fun hp => absurd ((back hp).symm.trans h) Sum.inl_ne_inr
  fin_cases q
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · exact off (crossArcs_pair_bottom_left b ha)
    · have e : (a : ℕ) = (⟨a - 1, by omega⟩ : Fin m) + 1 := by
        dsimp only
        omega
      obtain rfl := Sum.inr_injective ((back (crossArcs_pair_under b e)).symm.trans h)
      exact symm _ _ (left b _ _ e)
  · rcases Nat.lt_or_ge (b + 1) n with hb | hb
    · obtain rfl := Sum.inr_injective
        ((crossArcs_pair_over a (b := b) (b' := ⟨b + 1, hb⟩) rfl).symm.trans h)
      exact right a b _ rfl
    · exact off (crossArcs_pair_bottom_right a (by omega))
  · rcases Nat.lt_or_ge (a + 1) m with ha | ha
    · obtain rfl := Sum.inr_injective
        ((crossArcs_pair_under b (a := a) (a' := ⟨a + 1, ha⟩) rfl).symm.trans h)
      exact left b a _ rfl
    · exact off (crossArcs_pair_top_right b (c := ⟨m + b, by omega⟩) (by omega) rfl)
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · exact off (crossArcs_pair_top_left a (c := ⟨a, by omega⟩) hb rfl)
    · have e : (b : ℕ) = (⟨b - 1, by omega⟩ : Fin n) + 1 := by
        dsimp only
        omega
      obtain rfl := Sum.inr_injective ((back (crossArcs_pair_over a e)).symm.trans h)
      exact symm _ _ (right a _ _ e)

/-- The crossings are connected. -/
theorem isLinked_crossArcs : IsLinked (crossArcs n m) := by
  intro F hF
  have h₁ : ∀ (a : Fin m) (b b' : Fin n), (b' : ℕ) = 0 →
      F (crossLetter (a, b)) = F (crossLetter (a, b')) := by
    rintro a ⟨b, hb⟩ b' h
    induction b with
    | zero => exact congrArg (fun b => F (crossLetter (a, b))) (Fin.ext h.symm)
    | succ b ih =>
      exact (hF _ _ (crossArcs_pair_over a (b := ⟨b, by omega⟩) rfl)).symm.trans (ih (by omega))
  have h₂ : ∀ (b : Fin n) (a a' : Fin m), (a' : ℕ) = 0 →
      F (crossLetter (a, b)) = F (crossLetter (a', b)) := by
    rintro b ⟨a, ha⟩ a' h
    induction a with
    | zero => exact congrArg (fun a => F (crossLetter (a, b))) (Fin.ext h.symm)
    | succ a ih =>
      exact (hF _ _ (crossArcs_pair_under b (a := ⟨a, by omega⟩) rfl)).symm.trans (ih (by omega))
  intro i j
  obtain ⟨⟨a, b⟩, rfl⟩ := crossLetter.surjective i
  obtain ⟨⟨a', b'⟩, rfl⟩ := crossLetter.surjective j
  have hn : 0 < n := Nat.zero_lt_of_lt b.isLt
  have hm : 0 < m := Nat.zero_lt_of_lt a.isLt
  rw [h₁ a b ⟨0, hn⟩ rfl, h₁ a' b' ⟨0, hn⟩ rfl, h₂ _ a ⟨0, hm⟩ rfl, h₂ _ a' ⟨0, hm⟩ rfl]

end FurtherNotions.CutCable
