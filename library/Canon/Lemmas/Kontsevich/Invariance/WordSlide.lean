/-
Moving a foot of a chord of a word over a critical point of the curve.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordOrder
import Canon.Lemmas.ChordDiagram.EndpointsOrder

/-!
# A foot of a chord slides over a critical point

Two consecutive edges of a Morse knot with opposite directions meet at a critical point of the
height.  If a chord of a word has a foot on the first of them and no chord between it and the
critical point touches either edge, then the foot may be pushed over the critical point onto the
second edge: it was the last foot on the first edge and becomes the first foot on the second, so
the cyclic order of all the feet, and with it the chord diagram, is the same, while the sign of
the word changes, because one foot changes its direction.

## Main results

* `Kontsevich.Invariance.wordDiagram_slide_tip`: the chord diagram is kept and the sign is
  reversed.
-/

open ChordDiagram

namespace Kontsevich

namespace Invariance

variable {c m : ℕ}

/-! ### The circle cut at the start of an edge -/

/-- Cutting the circle at another point: adding the length `T` of the circle to the coordinates
below `σ` does not change the chord diagram. -/
private theorem ofEndpoints_add_of_lt {T : ℝ} (σ : ℝ) (X : Fin m → Bool → ℝ)
    (hX : ∀ i b, 0 ≤ X i b ∧ X i b < T) :
    ofEndpoints (fun i b => ((0 : Fin 1), if X i b < σ then X i b + T else X i b)) =
      ofEndpoints fun i b => ((0 : Fin 1), X i b) := by
  unfold ofEndpoints
  refine OnCircles.mk_eq_of_isRotated _ _ fun a => ?_
  refine isRotated_endpointWords (e := fun i b => ((0 : Fin 1), X i b))
    (e' := fun i b => ((0 : Fin 1), if X i b < σ then X i b + T else X i b)) (fun _ _ => rfl) a
    (σ := σ) (T := T) (d := 0) (fun i b _ => (hX i b).1) (fun i b _ => (hX i b).2)
    fun i b _ => ?_
  simp

/-- The chord diagram of the feet of a word may be read from the start of any edge `e`: the feet
on the edges before `e` are put behind all the others. -/
private theorem ofEndpoints_footCoord_from (up : Fin c → Bool) (f : Fin m → Bool → Fin c)
    (e : Fin c) :
    ofEndpoints (fun i b => ((0 : Fin 1),
        footCoord up m i (f i b) + if f i b < e then (c : ℝ) else 0)) =
      ofEndpoints fun i b => ((0 : Fin 1), footCoord up m i (f i b)) := by
  have hX : ∀ (i : Fin m) (b : Bool),
      0 ≤ footCoord up m i (f i b) ∧ footCoord up m i (f i b) < c := by
    intro i b
    have h := footCoord_mem up i.2 (f i b)
    have h1 : ((f i b : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast (f i b).2
    have h0 : (0 : ℝ) ≤ ((f i b : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  rw [← ofEndpoints_add_of_lt (e : ℝ) _ hX]
  congr 1
  funext i b
  have h := footCoord_mem up i.2 (f i b)
  by_cases hlt : f i b < e
  · have h1 : ((f i b : ℕ) : ℝ) + 1 ≤ (e : ℕ) := by exact_mod_cast hlt
    rw [if_pos hlt, if_pos (by linarith)]
  · have h1 : ((e : ℕ) : ℝ) ≤ (f i b : ℕ) := by exact_mod_cast not_lt.1 hlt
    rw [if_neg hlt, if_neg (by linarith), add_zero]

/-- Moving one foot along the circle without passing another foot does not change the chord
diagram. -/
private theorem ofEndpoints_move_foot (X X' : Fin m → Bool → ℝ) (j : Fin m) (s : Bool)
    (hrest : ∀ i b, (i, b) ≠ (j, s) → X' i b = X i b)
    (hsep : ∀ i b, (i, b) ≠ (j, s) →
      (X i b < X j s ∧ X i b < X' j s) ∨ (X j s < X i b ∧ X' j s < X i b)) :
    ofEndpoints (fun i b => ((0 : Fin 1), X' i b)) =
      ofEndpoints fun i b => ((0 : Fin 1), X i b) := by
  refine ofEndpoints_congr (fun _ _ => rfl) fun i b i' b' _ => ?_
  show X' i b ≤ X' i' b' ↔ X i b ≤ X i' b'
  by_cases h1 : (i, b) = (j, s) <;> by_cases h2 : (i', b') = (j, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    simp
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rw [hrest i' b' h2]
    rcases hsep i' b' h2 with h | h
    · exact ⟨fun h' => absurd h' (not_le.2 h.2), fun h' => absurd h' (not_le.2 h.1)⟩
    · exact ⟨fun _ => h.1.le, fun _ => h.2.le⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [hrest i b h1]
    rcases hsep i b h1 with h | h
    · exact ⟨fun _ => h.1.le, fun _ => h.2.le⟩
    · exact ⟨fun h' => absurd h' (not_le.2 h.2), fun h' => absurd h' (not_le.2 h.1)⟩
  · rw [hrest i b h1, hrest i' b' h2]

/-! ### The edges counted from the edge of the foot -/

/-- Counted from the edge `e`, the next edge of the circle is the second one. -/
private theorem finRotate_add_ite (e : Fin c) (hne : finRotate c e ≠ e) :
    ((finRotate c e : Fin c) : ℝ) + (if finRotate c e < e then (c : ℝ) else 0) = (e : ℝ) + 1 := by
  have h1 := val_finRotate e
  have h2 : ((finRotate c e : Fin c) : ℕ) ≠ e := fun h0 => hne (Fin.ext h0)
  have h3 := e.2
  have h : ((finRotate c e : Fin c) : ℕ) + (if finRotate c e < e then c else 0) = (e : ℕ) + 1 := by
    simp only [Fin.lt_def]
    split_ifs at h1 ⊢ <;> omega
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at h'
  exact h'

/-- Counted from the edge `e`, every edge other than `e` and the next one comes after these
two. -/
private theorem add_two_le_add_ite (e a : Fin c) (ha : a ≠ e) (ha' : a ≠ finRotate c e) :
    (e : ℝ) + 2 ≤ (a : ℝ) + (if a < e then (c : ℝ) else 0) := by
  have h1 := val_finRotate e
  have h2 : (a : ℕ) ≠ e := fun h0 => ha (Fin.ext h0)
  have h3 : (a : ℕ) ≠ (finRotate c e : Fin c) := fun h0 => ha' (Fin.ext h0)
  have h4 := e.2
  have h5 := a.2
  have h : (e : ℕ) + 2 ≤ (a : ℕ) + (if a < e then c else 0) := by
    simp only [Fin.lt_def]
    split_ifs at h1 ⊢ <;> omega
  have h' : (((e : ℕ) + 2 : ℕ) : ℝ) ≤ (((a : ℕ) + (if a < e then c else 0) : ℕ) : ℝ) :=
    Nat.cast_le.2 h
  push_cast at h'
  exact h'

/-! ### The slide -/

/-- The slide for feet given by their edges: if the foot `s` of the chord `j` goes from the edge
`e` to the next edge, of the opposite direction, and every other foot on these two edges belongs
to a chord on the far side of the critical point between them, then the chord diagram is the
same. -/
private theorem ofEndpoints_footCoord_slide (up : Fin c → Bool) (f f' : Fin m → Bool → Fin c)
    (e : Fin c) (j : Fin m) (s : Bool) (halt : up (finRotate c e) = !up e)
    (hj : f j s = e) (hj' : f' j s = finRotate c e)
    (hrest : ∀ i b, (i, b) ≠ (j, s) → f' i b = f i b)
    (hside : ∀ i b, (i, b) ≠ (j, s) → f i b = e ∨ f i b = finRotate c e →
      if up e then j < i else i < j) :
    ofEndpoints (fun i b => ((0 : Fin 1), footCoord up m i (f' i b))) =
      ofEndpoints fun i b => ((0 : Fin 1), footCoord up m i (f i b)) := by
  have hne : finRotate c e ≠ e := by
    intro h0
    rw [h0] at halt
    cases hu : up e <;> simp [hu] at halt
  have hrot := finRotate_add_ite e hne
  have hp := footCoord_mem up j.2 e
  have hp' := footCoord_mem up j.2 (finRotate c e)
  rw [← ofEndpoints_footCoord_from up f e, ← ofEndpoints_footCoord_from up f' e]
  refine ofEndpoints_move_foot _ _ j s (fun i b h => ?_) fun i b h => ?_
  · show footCoord up m i (f' i b) + (if f' i b < e then (c : ℝ) else 0) =
      footCoord up m i (f i b) + (if f i b < e then (c : ℝ) else 0)
    rw [hrest i b h]
  · show (footCoord up m i (f i b) + (if f i b < e then (c : ℝ) else 0) <
          footCoord up m j (f j s) + (if f j s < e then (c : ℝ) else 0) ∧
        footCoord up m i (f i b) + (if f i b < e then (c : ℝ) else 0) <
          footCoord up m j (f' j s) + (if f' j s < e then (c : ℝ) else 0)) ∨
      (footCoord up m j (f j s) + (if f j s < e then (c : ℝ) else 0) <
          footCoord up m i (f i b) + (if f i b < e then (c : ℝ) else 0) ∧
        footCoord up m j (f' j s) + (if f' j s < e then (c : ℝ) else 0) <
          footCoord up m i (f i b) + (if f i b < e then (c : ℝ) else 0))
    rw [hj, hj', if_neg (lt_irrefl e), add_zero]
    have hy := footCoord_mem up i.2 (f i b)
    by_cases h1 : f i b = e
    · have hs := hside i b h (Or.inl h1)
      rw [h1, if_neg (lt_irrefl e), add_zero]
      have hy' := footCoord_mem up i.2 e
      refine Or.inl ⟨(footCoord_lt_iff up m i j e).2 ?_, by linarith⟩
      cases hu : up e
      · rw [hu] at hs
        simpa using hs
      · rw [hu] at hs
        simpa using hs
    · by_cases h2 : f i b = finRotate c e
      · have hs := hside i b h (Or.inr h2)
        rw [h2]
        have hy' := footCoord_mem up i.2 (finRotate c e)
        have hlt : footCoord up m j (finRotate c e) < footCoord up m i (finRotate c e) := by
          refine (footCoord_lt_iff up m j i (finRotate c e)).2 ?_
          rw [halt]
          cases hu : up e
          · rw [hu] at hs
            simpa using hs
          · rw [hu] at hs
            simpa using hs
        exact Or.inr ⟨by linarith, by linarith⟩
      · have h3 := add_two_le_add_ite e (f i b) h1 h2
        exact Or.inr ⟨by linarith, by linarith⟩

/-- The slide when the moved foot is the same end, the first (`s = false`) or the second
(`s = true`), of the chord in both words. -/
private theorem wordDiagram_slide_aligned (up : Fin c → Bool) (w w' : Fin m → Fin c × Fin c)
    (e x : Fin c) (j : Fin m) (s : Bool) (halt : up (finRotate c e) = !up e)
    (hx : x ≠ e) (hx' : x ≠ finRotate c e)
    (hj : w j = bif s then (x, e) else (e, x))
    (hj' : w' j = bif s then (x, finRotate c e) else (finRotate c e, x))
    (hrest : ∀ i, i ≠ j → w' i = w i)
    (hfree : ∀ i, (if up e then i < j else j < i) →
      (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ finRotate c e ∧ (w i).2 ≠ finRotate c e) :
    wordDiagram up w' = wordDiagram up w := by
  have hother : ∀ b, (j, b) ≠ (j, s) → (bif b then (w j).2 else (w j).1) = x := by
    intro b hb
    rw [hj]
    cases b <;> cases s <;> first | rfl | exact absurd rfl hb
  refine ofEndpoints_footCoord_slide up (fun i b => bif b then (w i).2 else (w i).1)
    (fun i b => bif b then (w' i).2 else (w' i).1) e j s halt ?_ ?_ (fun i b h => ?_)
    fun i b h hmem => ?_
  · show (bif s then (w j).2 else (w j).1) = e
    rw [hj]
    cases s <;> rfl
  · show (bif s then (w' j).2 else (w' j).1) = finRotate c e
    rw [hj']
    cases s <;> rfl
  · show (bif b then (w' i).2 else (w' i).1) = bif b then (w i).2 else (w i).1
    by_cases hi : i = j
    · subst hi
      rw [hother b h, hj']
      cases b <;> cases s <;> first | rfl | exact absurd rfl h
    · rw [hrest i hi]
  · have hmem' : (bif b then (w i).2 else (w i).1) = e ∨
        (bif b then (w i).2 else (w i).1) = finRotate c e := hmem
    have hi : i ≠ j := by
      rintro rfl
      rw [hother b h] at hmem'
      exact hmem'.elim hx hx'
    by_contra hcon
    have htip : if up e then i < j else j < i := by
      cases hu : up e
      · rw [hu] at hcon
        simp only [Bool.false_eq_true, if_false, not_lt] at hcon ⊢
        exact lt_of_le_of_ne hcon (Ne.symm hi)
      · rw [hu] at hcon
        simp only [if_true, not_lt] at hcon ⊢
        exact lt_of_le_of_ne hcon hi
    obtain ⟨h1, h2, h3, h4⟩ := hfree i htip
    cases b
    · exact hmem'.elim h1 h3
    · exact hmem'.elim h2 h4

/-- Moving one foot of a chord to an edge of the opposite direction reverses the sign of the
word. -/
private theorem wordSign_slide (up : Fin c → Bool) (w w' : Fin m → Fin c × Fin c)
    (e x : Fin c) (j : Fin m) (halt : up (finRotate c e) = !up e)
    (hj : w j = (e, x) ∨ w j = (x, e))
    (hj' : w' j = (finRotate c e, x) ∨ w' j = (x, finRotate c e))
    (hrest : ∀ i, i ≠ j → w' i = w i) : wordSign up w' = -wordSign up w := by
  unfold wordSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun i => (bif up (w i).1 then (1 : ℤ) else -1) * (bif up (w i).2 then 1 else -1))
      (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j,
        ((bif up (w' i).1 then (1 : ℤ) else -1) * (bif up (w' i).2 then 1 else -1)) =
      ∏ i ∈ Finset.univ.erase j,
        ((bif up (w i).1 then (1 : ℤ) else -1) * (bif up (w i).2 then 1 else -1)) :=
    Finset.prod_congr rfl fun i hi => by rw [hrest i (Finset.ne_of_mem_erase hi)]
  rw [h1, ← neg_mul]
  congr 1
  rcases hj with h | h <;> rcases hj' with h' | h' <;> rw [h, h'] <;> simp only [halt] <;>
    cases up e <;> cases up x <;> rfl

/-- **A foot slides over a critical point.**  Let the edge `e` and the next edge of the circle
have opposite directions, so that they meet at a maximum or a minimum of the height, and let
the chord `j` of the word `w` join `e` to another edge `x`.  If no chord between the chord `j`
and the critical point (above `j` when `e` ascends, below `j` when it descends) touches either
of the two edges, then moving the foot of the chord `j` from `e` to the next edge gives a word
with the same chord diagram and the opposite sign. -/
theorem wordDiagram_slide_tip {c m : ℕ} (up : Fin c → Bool) (w w' : Fin m → Fin c × Fin c)
    (e x : Fin c) (j : Fin m) (halt : up (finRotate c e) = !up e)
    (hx : x ≠ e) (hx' : x ≠ finRotate c e)
    (hj : w j = (e, x) ∨ w j = (x, e))
    (hj' : w' j = (finRotate c e, x) ∨ w' j = (x, finRotate c e))
    (hrest : ∀ i, i ≠ j → w' i = w i)
    (hfree : ∀ i, (if up e then i < j else j < i) →
      (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ finRotate c e ∧ (w i).2 ≠ finRotate c e)
    (hw : ∀ i, (w i).1 ≠ (w i).2) :
    wordDiagram up w' = wordDiagram up w ∧ wordSign up w' = -wordSign up w := by
  refine ⟨?_, wordSign_slide up w w' e x j halt hj hj' hrest⟩
  have hne : ∀ i, (if up e then i < j else j < i) → i ≠ j := by
    intro i hi
    rintro rfl
    cases hu : up e <;> simp [hu] at hi
  have hswap : ∀ i, (if up e then i < j else j < i) →
      (Function.update w j ((w j).2, (w j).1) i).1 ≠ e ∧
      (Function.update w j ((w j).2, (w j).1) i).2 ≠ e ∧
      (Function.update w j ((w j).2, (w j).1) i).1 ≠ finRotate c e ∧
      (Function.update w j ((w j).2, (w j).1) i).2 ≠ finRotate c e := by
    intro i hi
    rw [Function.update_of_ne (hne i hi)]
    exact hfree i hi
  have hswap' : ∀ i, i ≠ j → w' i = Function.update w j ((w j).2, (w j).1) i := by
    intro i hi
    rw [Function.update_of_ne hi]
    exact hrest i hi
  rcases hj with h | h <;> rcases hj' with h' | h'
  · exact wordDiagram_slide_aligned up w w' e x j false halt hx hx' h h' hrest hfree
  · rw [← wordDiagram_update_swap up w hw j]
    refine wordDiagram_slide_aligned up _ w' e x j true halt hx hx' ?_ h' hswap' hswap
    rw [Function.update_self, h]
    rfl
  · rw [← wordDiagram_update_swap up w hw j]
    refine wordDiagram_slide_aligned up _ w' e x j false halt hx hx' ?_ h' hswap' hswap
    rw [Function.update_self, h]
    rfl
  · exact wordDiagram_slide_aligned up w w' e x j true halt hx hx' h h' hrest hfree

end Invariance

end Kontsevich
