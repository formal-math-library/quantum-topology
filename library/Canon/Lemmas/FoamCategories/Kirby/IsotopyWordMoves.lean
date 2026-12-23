import Canon.Lemmas.FoamCategories.Kirby.CrossingWordInverse
import Canon.Lemmas.FoamCategories.Kirby.WordMoveSound

/-!
# Isotopy moves of planar words keep the bracket

The moves of planar words are enlarged by the second and the third Reidemeister move and by the
exchange of the two curls of one sign on the two sides of a strand.  They still keep the bracket
up to homotopy and a shift by half the crossings lost.

## Main definitions

* `FoamCat.IsotopyMove`: the equivalence of words.

## Main results

* `FoamCat.IsotopyMove.r3_mixed`: the third move with the last crossing of either kind.
* `FoamCat.IsotopyMove.exists_isShiftEquiv`: **isotopy moves keep the bracket**.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece

/-- **Isotopy moves of planar words** on `n` strands: the moves of `WordMove`, the second and the
third Reidemeister move, a curl carried to the other side of its strand, and what these generate
inside words. -/
inductive IsotopyMove : ℕ → List PlanarPiece → List PlanarPiece → Prop
  | of_wordMove {n : ℕ} {w w' : List PlanarPiece} : WordMove n w w' → IsotopyMove n w w'
  | r2 {n i : ℕ} (o : Bool) (h : i + 1 < n) : IsotopyMove n [.cross i o, .cross i (!o)] []
  | r3 {n i : ℕ} (o : Bool) (h : i + 2 < n) :
      IsotopyMove n [.cross i o, .cross (i + 1) o, .cross i o]
        [.cross (i + 1) o, .cross i o, .cross (i + 1) o]
  | curl {n i : ℕ} (o : Bool) (h : i < n) :
      IsotopyMove n [.cup (i + 1), .cross i o, .cap (i + 1)] [.cup i, .cross (i + 1) o, .cap i]
  | symm {n : ℕ} {w w' : List PlanarPiece} : IsotopyMove n w w' → IsotopyMove n w' w
  | trans {n : ℕ} {u v w : List PlanarPiece} :
      IsotopyMove n u v → IsotopyMove n v w → IsotopyMove n u w
  | cons {n : ℕ} (p : PlanarPiece) {w w' : List PlanarPiece} :
      p.place + p.ins ≤ n → IsotopyMove (p.after n) w w' → IsotopyMove n (p :: w) (p :: w')
  | append {n : ℕ} {w w' : List PlanarPiece} (v : List PlanarPiece) :
      IsotopyMove n w w' → IsotopyMove n (w ++ v) (w' ++ v)

namespace IsotopyMove

variable {n : ℕ} {u w w' : List PlanarPiece}

/-- A word is equivalent to itself. -/
theorem refl (n : ℕ) (w : List PlanarPiece) : IsotopyMove n w w :=
  of_wordMove (.refl n w)

/-- Equal words are equivalent. -/
theorem of_eq (h : w = w') : IsotopyMove n w w' := h ▸ refl n w

/-- The moves keep the number of strands above. -/
theorem wordAfter_eq (h : IsotopyMove n w w') : wordAfter n w' = wordAfter n w := by
  induction h with
  | of_wordMove h => exact h.wordAfter_eq
  | r2 => rfl
  | r3 => rfl
  | curl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih'.trans ih
  | cons p _ _ ih => exact ih
  | append v _ ih => rw [wordAfter_append, wordAfter_append, ih]

/-- A move above a word with room. -/
theorem append_left : ∀ {n : ℕ} {u w w' : List PlanarPiece}, Fits n u →
    IsotopyMove (wordAfter n u) w w' → IsotopyMove n (u ++ w) (u ++ w')
  | _, [], _, _, _, h => h
  | _, p :: _, _, _, hu, h => cons p hu.1 (append_left hu.2 h)

/-- A move inside a longer word. -/
theorem context {n m : ℕ} {u w w' : List PlanarPiece} (v : List PlanarPiece) (hu : Fits n u)
    (hm : wordAfter n u = m) (h : IsotopyMove m w w') :
    IsotopyMove n (u ++ (w ++ v)) (u ++ (w' ++ v)) :=
  append_left hu (hm ▸ h.append v)

/-- Strands may be added on the left. -/
theorem move (c : ℕ) (h : IsotopyMove n w w') :
    IsotopyMove (c + n) (w.map (PlanarPiece.move c)) (w'.map (PlanarPiece.move c)) := by
  induction h with
  | of_wordMove h => exact of_wordMove (h.move c)
  | r2 o h => exact r2 o (by omega)
  | r3 o h => exact r3 o (by omega)
  | @curl n i o h => exact curl (i := c + i) o (by omega)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @cons n p _ _ hp _ ih =>
    refine cons (p.move c) (by simp only [place_move, ins_move]; omega) ?_
    rw [after_move hp]
    exact ih
  | append v _ ih =>
    rw [List.map_append, List.map_append]
    exact ih.append _

/-- Strands may be added on the right. -/
theorem pad (m : ℕ) (h : IsotopyMove n w w') : IsotopyMove (n + m) w w' := by
  induction h with
  | of_wordMove h => exact of_wordMove (h.pad m)
  | r2 o h => exact r2 o (by omega)
  | r3 o h => exact r3 o (by omega)
  | curl o h => exact curl o (by omega)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @cons n p _ _ hp _ ih =>
    refine cons p (by omega) ?_
    rw [after_pad hp]
    exact ih
  | append v _ ih => exact ih.append v

/-- **The third move, the last crossing of either kind**: a strand over both or under both of two
crossing strands passes their crossing. -/
theorem r3_mixed {i : ℕ} (o o' : Bool) (h : i + 2 < n) :
    IsotopyMove n [.cross i o, .cross (i + 1) o, .cross i o']
      [.cross (i + 1) o', .cross i o, .cross (i + 1) o] := by
  rcases Bool.eq_or_eq_not o' o with rfl | rfl
  · exact r3 o' h
  have hp : ∀ b (j : ℕ), j + 1 < n → (PlanarPiece.cross j b).place + 2 ≤ n := fun b j hj => by
    simp only [place]; omega
  have a₁ : IsotopyMove n [.cross i o, .cross (i + 1) o]
      [.cross (i + 1) (!o), .cross (i + 1) o, .cross i o, .cross (i + 1) o] := by
    have e := (r2 (n := n) (!o) (show i + 1 + 1 < n by omega)).symm.append
      [PlanarPiece.cross i o, .cross (i + 1) o]
    rw [Bool.not_not] at e
    simpa using e
  have a₂ : IsotopyMove n [.cross (i + 1) (!o), .cross (i + 1) o, .cross i o, .cross (i + 1) o]
      [.cross (i + 1) (!o), .cross i o, .cross (i + 1) o, .cross i o] :=
    cons _ (hp _ _ (by omega)) (r3 o h).symm
  have a₃ : IsotopyMove n
      [.cross (i + 1) (!o), .cross i o, .cross (i + 1) o, .cross i o, .cross i (!o)]
      [.cross (i + 1) (!o), .cross i o, .cross (i + 1) o] := by
    simpa using context [] (u := [.cross (i + 1) (!o), .cross i o, .cross (i + 1) o])
      ⟨hp _ _ (by omega), hp _ _ (by omega), hp _ _ (by omega), trivial⟩ rfl
      (r2 (n := n) o (show i + 1 < n by omega))
  exact ((a₁.trans a₂).append [.cross i (!o)]).trans a₃

end IsotopyMove

variable {k : Type} [CommRing k] {n : ℕ}

/-- The two crossings of one kind of neighbouring places satisfy the braid relation. -/
theorem mk_crossingKom_braid {i : ℕ} (h : i + 2 < n) (o : Bool) :
    StackClass.mk (crossingKom (k := k) (n := n) i o) *
          StackClass.mk (crossingKom (i + 1) o) * StackClass.mk (crossingKom i o) =
      StackClass.mk (crossingKom (i + 1) o) * StackClass.mk (crossingKom i o) *
          StackClass.mk (crossingKom (i + 1) o) := by
  have b := signedLetter_braid (R := k) (N := n) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
  cases o
  · rw [mk_crossingKom_false (i := i) (show i + 1 < n by omega),
      mk_crossingKom_false (i := i + 1) (show i + 1 + 1 < n by omega)]
    set s := shiftClass k n 1
    set A := StackClass.mk (signedLetter k ((⟨i, by omega⟩ : Fin (n - 1)), true)) with hA
    set B := StackClass.mk (signedLetter k ((⟨i + 1, by omega⟩ : Fin (n - 1)), true)) with hB
    have hs : ∀ x, x * s = s * x := fun x => (shiftClass_commute 1 x).eq.symm
    calc s * A * (s * B) * (s * A) = s * s * s * (A * B * A) := by
          simp only [mul_assoc, ← mul_assoc A s, hs A, ← mul_assoc B s, hs B]
      _ = s * s * s * (B * A * B) := by rw [b]
      _ = s * B * (s * A) * (s * B) := by
          simp only [mul_assoc, ← mul_assoc A s, hs A, ← mul_assoc B s, hs B]
  · rw [mk_crossingKom_true (i := i) (show i + 1 < n by omega),
      mk_crossingKom_true (i := i + 1) (show i + 1 + 1 < n by omega)]
    have u : ∀ j : Fin (n - 1), ∃ v : (StackClass k n)ˣ,
        (v : StackClass k n) = StackClass.mk (signedLetter k (j, true)) ∧
          ((v⁻¹ : (StackClass k n)ˣ) : StackClass k n) =
            StackClass.mk (signedLetter k (j, false)) := fun j =>
      ⟨⟨_, _, signedLetter_cancel j true, signedLetter_cancel j false⟩, rfl, rfl⟩
    obtain ⟨x, hx, hx'⟩ := u ⟨i, by omega⟩
    obtain ⟨y, hy, hy'⟩ := u ⟨i + 1, by omega⟩
    rw [← hx, ← hy, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      Units.val_inj] at b
    rw [← hx', ← hy', ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      Units.val_inj]
    simpa only [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) b

/-- Words of crossings with classes equal up to a shift have equivalent brackets. -/
theorem isShiftEquiv_of_mk_eq {w w' : List PlanarPiece} (hw : IsCrossingWord n w)
    (hw' : IsCrossingWord n w') {d : ℤ}
    (h : StackClass.mk (crossingWordKom (k := k) hw) =
      shiftClass k n d * StackClass.mk (crossingWordKom (k := k) hw')) :
    IsShiftEquiv k d (wordComplex k n w) (wordComplex k n w') := by
  rw [← mk_shift] at h
  obtain ⟨e⟩ := StackClass.mk_eq_mk.1 h
  have cast : ∀ {b b' c : ℕ} (hb : b = c) (hb' : b' = c) {X : TangleKom k (n + b)}
      {Y : TangleKom k (n + b')}, HomotopyEquiv (castTop hb X).1 ((castTop hb' Y).shift d d).1 →
        IsShiftEquiv k d X Y := by
    rintro b b' c rfl rfl X Y e
    exact ⟨rfl, ⟨e⟩⟩
  exact cast hw.wordAfter_eq hw'.wordAfter_eq e

/-- **The second move.** -/
theorem isShiftEquiv_r2 {i : ℕ} (o : Bool) (h : i + 1 < n) :
    IsShiftEquiv k 1 (wordComplex k n [.cross i o, .cross i (!o)]) (wordComplex k n []) := by
  have h₁ : IsCrossingWord n [PlanarPiece.cross i (!o)] :=
    fun q hq => ⟨i, !o, h, List.mem_singleton.1 hq⟩
  have h₀ : IsCrossingWord n ([] : List PlanarPiece) := fun q hq => by simp at hq
  have h₂ : IsCrossingWord n [PlanarPiece.cross i o, .cross i (!o)] := fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    exacts [⟨i, o, h, rfl⟩, h₁ q hq]
  refine isShiftEquiv_of_mk_eq h₂ h₀ ?_
  rw [mk_crossingWordKom_cons h₂ h₁, mk_crossingWordKom_cons h₁ h₀, mk_crossingWordKom_nil,
    one_mul, mul_one]
  simpa using mk_crossing_mul_crossing (k := k) h (!o)

/-- **The third move.** -/
theorem isShiftEquiv_r3 {i : ℕ} (o : Bool) (h : i + 2 < n) :
    IsShiftEquiv k 0 (wordComplex k n [.cross i o, .cross (i + 1) o, .cross i o])
      (wordComplex k n [.cross (i + 1) o, .cross i o, .cross (i + 1) o]) := by
  have hw : ∀ (l : List ℕ), (∀ j ∈ l, j = i ∨ j = i + 1) →
      IsCrossingWord n (l.map fun j => PlanarPiece.cross j o) := fun l hl q hq => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    exact ⟨j, o, by have := hl j hj; omega, rfl⟩
  refine isShiftEquiv_of_mk_eq (hw [i, i + 1, i] (by simp)) (hw [i + 1, i, i + 1] (by simp)) ?_
  rw [shiftClass_zero, one_mul, mk_crossingWordKom_cons (w := [_, _]) _ (hw [i + 1, i] (by simp)),
    mk_crossingWordKom_cons (w := [_]) _ (hw [i] (by simp)),
    mk_crossingWordKom_cons (w := []) _ (hw [] (by simp)),
    mk_crossingWordKom_cons (w := [_, _]) _ (hw [i, i + 1] (by simp)),
    mk_crossingWordKom_cons (w := [_]) _ (hw [i + 1] (by simp)),
    mk_crossingWordKom_cons (w := []) _ (hw [] (by simp)), mk_crossingWordKom_nil, one_mul, one_mul]
  exact mk_crossingKom_braid h o

/-- A crossing passes to the other leg of a cup below it, changing its kind. -/
theorem isShiftEquiv_cup_slide {i j : ℕ} (o : Bool) (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n)
    (hj : j ≤ n) :
    IsShiftEquiv k 0 (wordComplex k n [.cup i, .cross j (!o)])
      (wordComplex k n [.cup j, .cross i o]) := by
  have h₁ := (isShiftEquiv_pairCup (k := k) (n := n) (!o) hij hi hj).stack_word [.cross i o]
  have h₂ := (IsShiftEquiv.stack (d' := 0) (Y := wordComplex k n [.cup i, .cross j (!o)])
    (Y' := wordComplex k n [.cup i, .cross j (!o)]) rfl
    (isShiftEquiv_r2 (k := k) (n := n + 2) (i := i) (!o) (by omega)) (.of_iso (Iso.refl _)))
  rw [Bool.not_not] at h₂
  simpa using (((isShiftEquiv_wordComplex_append n [.cup i, .cross j (!o)] []).trans
      h₂.symm).trans
    (isShiftEquiv_wordComplex_append n [.cup i, .cross j (!o)]
      [.cross i (!o), .cross i o]).symm).trans
    (((isShiftEquiv_wordComplex_append n [.cup i, .cross j (!o), .cross i (!o)]
      [.cross i o]).trans h₁).trans (isShiftEquiv_wordComplex_append n [.cup j] [.cross i o]).symm)

/-- **A kink on a zigzag** is the straight strands, moved in the same way on either side. -/
theorem nonempty_kinked_zigzag {i j : ℕ} (o : Bool) (hij : j + 1 = i ∨ i + 1 = j) (hi : i ≤ n)
    (hj : j ≤ n) :
    Nonempty (HomotopyEquiv (wordComplex k n [.cup j, .cross i o, .cap i]).1
      ((straightKom k n).shift (bif !o then 0 else 1) (bif !o then -1 else 2)).1) := by
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
  obtain ⟨E⟩ := nonempty_kink_oneSummand (R := k) (n := n + 2) hc (!o) 0 h01 (i := i) (by omega)
    (boundedAbove_twoTermOf _ h01) (d := bif !o then 0 else 1) (v := bif !o then -1 else 2) rfl rfl
  let H : ℤ := bif !o then 0 else 1
  let Q : ℤ := bif !o then -1 else 2
  have β : oneSummand (ComplexShape.up ℤ) H (capObj k i (show i + 1 < n + 2 by omega) Q) ≅
      ((pieceComplex k (n + 2) (.cap i)).shift H Q).1 :=
    eqToIso (by rw [add_zero, add_zero]; rfl) ≪≫ (shiftSingleIso (k := k) _ H Q 0 0).symm ≪≫
      shiftMapIso (eqToIso (congrArg Subtype.val (pieceComplex_cap (k := k) hi).symm)) H Q
  have K : Nonempty (HomotopyEquiv
      ((pieceComplex k (n + 2) (.cap i)).stack (pieceComplex k (n + 2) (.cross i o))).1
      ((pieceComplex k (n + 2) (.cap i)).shift H Q).1) := by
    rw [pieceComplex_cross o (show i + 1 < n + 2 by omega)]
    nth_rw 1 [pieceComplex_cap hi]
    exact ⟨E.trans (HomotopyEquiv.ofIso β)⟩
  obtain ⟨h₁, h₂⟩ := cupAt_comp_capAt hi hj hij
  obtain ⟨z⟩ := nonempty_stack_single (k := k) h₁ h₂
  rw [← pieceComplex_cup hj, ← pieceComplex_cap hi] at z
  obtain ⟨y⟩ := nonempty_shift_zero (pieceComplex k n (.cup j))
  obtain ⟨x⟩ := nonempty_stack_shift (pieceComplex k (n + 2) (.cap i)) (pieceComplex k n (.cup j))
    H Q 0 0
  rw [add_zero, add_zero] at x
  obtain ⟨F⟩ := nonempty_homotopyEquiv_stackComplex (hc := hc)
    ((pieceComplex k (n + 2) (.cap i)).stack (pieceComplex k (n + 2) (.cross i o))).2
    (pieceComplex k n (.cup j)).2 ((pieceComplex k (n + 2) (.cap i)).shift H Q).2
    ((pieceComplex k n (.cup j)).shift 0 0).2 K ⟨HomotopyEquiv.ofIso y.symm⟩
  exact ⟨((HomotopyEquiv.ofIso
    (stackMapIso (stackMapIso (stackUnitAboveIso _) (Iso.refl _)) (Iso.refl _))).trans F).trans
      (HomotopyEquiv.ofIso (x ≪≫ shiftMapIso z H Q))⟩

/-- **A curl may be carried to the other side of its strand.** -/
theorem isShiftEquiv_curl {i : ℕ} (o : Bool) (h : i < n) :
    IsShiftEquiv k 0 (wordComplex k n [.cup (i + 1), .cross i o, .cap (i + 1)])
      (wordComplex k n [.cup i, .cross (i + 1) o, .cap i]) := by
  have l := (isShiftEquiv_cup_slide (k := k) (n := n) (i := i + 1) (j := i) (!o) (Or.inl rfl) h
    h.le).stack_word [.cap (i + 1)]
  have r := (isShiftEquiv_cup_slide (k := k) (n := n) (i := i) (j := i + 1) (!o) (Or.inr rfl)
    h.le h).stack_word [.cap i]
  rw [Bool.not_not] at l r
  obtain ⟨e⟩ := nonempty_kinked_zigzag (k := k) (n := n) (i := i + 1) (j := i) (!o) (Or.inl rfl)
    h h.le
  obtain ⟨e'⟩ := nonempty_kinked_zigzag (k := k) (n := n) (i := i) (j := i + 1) (!o) (Or.inr rfl)
    h.le h
  have m : IsShiftEquiv k 0 (wordComplex k n [.cup i, .cross (i + 1) (!o), .cap (i + 1)])
      (wordComplex k n [.cup (i + 1), .cross i (!o), .cap i]) := by
    obtain ⟨z⟩ := nonempty_shift_zero (wordComplex k n [.cup (i + 1), .cross i (!o), .cap i])
    exact ⟨rfl, ⟨(e.trans e'.symm).trans (HomotopyEquiv.ofIso z.symm)⟩⟩
  simpa using ((((isShiftEquiv_wordComplex_append n [.cup (i + 1), .cross i o]
      [.cap (i + 1)]).trans l).trans
        (isShiftEquiv_wordComplex_append n [.cup i, .cross (i + 1) (!o)] [.cap (i + 1)]).symm).trans
      m).trans ((((isShiftEquiv_wordComplex_append n [.cup (i + 1), .cross i (!o)]
      [.cap i]).trans r.symm)).trans
        (isShiftEquiv_wordComplex_append n [.cup i, .cross (i + 1) o] [.cap i]).symm)

/-- **Isotopy moves keep the bracket**, moved in both degrees by half the crossings lost. -/
theorem IsotopyMove.exists_isShiftEquiv {n : ℕ} {w w' : List PlanarPiece}
    (h : IsotopyMove n w w') :
    ∃ d : ℤ, (wordCrossings w : ℤ) = wordCrossings w' + 2 * d ∧
      IsShiftEquiv k d (wordComplex k n w) (wordComplex k n w') := by
  induction h with
  | of_wordMove h => exact h.exists_isShiftEquiv
  | r2 o h => exact ⟨1, rfl, isShiftEquiv_r2 o h⟩
  | r3 o h => exact ⟨0, by simp [PlanarPiece.crossings], isShiftEquiv_r3 o h⟩
  | curl o h => exact ⟨0, by simp [PlanarPiece.crossings], isShiftEquiv_curl o h⟩
  | symm _ ih =>
    obtain ⟨d, hd, e⟩ := ih
    exact ⟨-d, by omega, e.symm⟩
  | trans _ _ ih ih' =>
    obtain ⟨d, hd, e⟩ := ih
    obtain ⟨d', hd', e'⟩ := ih'
    exact ⟨d + d', by omega, e.trans e'⟩
  | @cons n p w w' _ _ ih =>
    obtain ⟨d, hd, e⟩ := ih
    refine ⟨d, by simp only [wordCrossings_cons]; omega, ?_⟩
    exact (add_zero d) ▸ IsShiftEquiv.stack (Y := pieceComplex k n p)
      (Y' := pieceComplex k n p) rfl e (.of_iso (Iso.refl _))
  | @append n w w' v _ ih =>
    obtain ⟨d, hd, e⟩ := ih
    refine ⟨d, by simp only [wordCrossings_append]; omega, ?_⟩
    simpa using ((isShiftEquiv_wordComplex_append n w v).trans (e.stack_word v)).trans
      (isShiftEquiv_wordComplex_append n w' v).symm

end FoamCat

end
