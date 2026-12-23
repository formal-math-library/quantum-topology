/-
Crossingless words pass a cabled curl.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledCurl
import Canon.Lemmas.FoamCategories.Kirby.SpannedRegions
import Canon.Lemmas.FoamCategories.Kirby.States.LayerForm
import Canon.Lemmas.FoamCategories.Kirby.States.TurnedWord

/-!
# Crossingless words pass a cabled curl

A crossingless word passes a cabled curl by isotopy, and a cabled curl is a word of crossings
moved in the two degrees, each kink moving them by itself.  So spanned pairs stay spanned above a
cabled curl.

## Main definitions

* `FoamCat.IsShiftedCrossings`: words equivalent to shifted words of crossings.

## Main results

* `FoamCat.IsotopyMove.curlRight_word`: words pass curls.
* `FoamCat.isShiftedCrossings_curlRight`: cabled curls.
* `FoamCat.IsSpannedPair.prepend_shiftedCrossings`: spanned pairs above curls.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

/-- **A crossingless word passes a cabled curl.** -/
theorem IsotopyMove.curlRight_word (o : Bool) {n : ℕ} {w : List PlanarPiece} (hw : Fits n w)
    (hc : wordCrossings w = 0) :
    IsotopyMove n (curlRight o n ++ w) (w ++ curlRight o (wordAfter n w)) := by
  set n' := wordAfter n w
  obtain ⟨ft, ft', -⟩ := fits_turnWord hw
  set tw := turnWord n w
  have fC := fits_nestedCups n
  have fC' := fits_nestedCups n'
  have fK := fits_nestedCaps n
  have fK' := fits_nestedCaps n'
  have hw' : Fits n w ∧ wordAfter n w = n' := ⟨hw, rfl⟩
  have htw : Fits n' tw ∧ wordAfter n' tw = n := ⟨ft, ft'⟩
  have pC : Fits n ((nestedCups n).map (PlanarPiece.move n)) ∧
      wordAfter n ((nestedCups n).map (PlanarPiece.move n)) = n + n + n :=
    fits_placed fC (y := 0) rfl (by omega)
  have pC' : Fits n ((nestedCups n').map (PlanarPiece.move n)) ∧
      wordAfter n ((nestedCups n').map (PlanarPiece.move n)) = n + n' + n' :=
    fits_placed fC' (y := 0) rfl (by omega)
  -- the word passes the cap
  have s₁ := between (n := n) (c := 0) (y := 0) []
    (fits_comp pC (fits_padded (y := n) (N' := n + n + n) (fits_grid o n n) rfl rfl))
    (far (N := n + n + n) (c := 0) (x := 0) (y := 0) hw' fK.1 (by omega)).symm (by omega)
  -- and the crossing
  have s₂ := between (n := n) (c := 0) (y := n) ((nestedCaps n).map (PlanarPiece.move n'))
    pC (IsotopyMove.grid_word o hw n) (by omega)
  -- it turns around the cup
  have s₃ := between (n := n) (c := n) (y := 0)
    (grid o n n' ++ (nestedCaps n).map (PlanarPiece.move n')) (u := []) (N := n) ⟨trivial, rfl⟩
    (of_wordMove (nestedCups_turnWord hw hc)) (by omega)
  have s₄ := between (n := n) (c := 0) (y := 0) ((nestedCaps n).map (PlanarPiece.move n'))
    pC' (far (N := n + n' + n') (c := 0) (x := 0) (y := 0) (fits_grid o n n') htw.1
      (by omega)).symm (by omega)
  -- and around the cap
  have s₅ := between (n := n) (c := n') (y := 0) []
    (fits_comp pC' (fits_padded (y := n') (N' := n' + (n + n')) (fits_grid o n n') rfl
      (by omega)))
    (of_wordMove (turnWord_nestedCaps hw hc).symm) (by omega)
  -- back through the crossing and out below the cup
  have s₆ := between (n := n) (c := 0) (y := n') ((nestedCaps n').map (PlanarPiece.move n'))
    pC' (of_wordMove (FoamCat.grid_word_left o n' hw hc)) (by omega)
  have s₇ := between (n := n) (c := 0) (y := 0)
    (grid o n' n' ++ (nestedCaps n').map (PlanarPiece.move n')) (u := []) (N := n) ⟨trivial, rfl⟩
    (far (N := n) (c := 0) (x := 0) (y := 0) hw' fC'.1 (by omega)).symm (by omega)
  simp only [curlRight, List.map_append, List.map_map, Function.comp_def, move_move, map_move_zero,
    Nat.zero_add, Nat.add_zero, List.append_assoc, List.nil_append, List.append_nil,
    Nat.add_comm n' n] at s₁ s₂ s₃ s₄ s₅ s₆ s₇ ⊢
  exact s₁.trans (s₂.trans (s₃.trans (s₄.trans (s₅.trans (s₆.trans s₇)))))

variable {k : Type} [CommRing k] {n m : ℕ} {u u' v w : List PlanarPiece}

variable (k) in
/-- The word is equivalent to a word of crossings moved in the two degrees. -/
def IsShiftedCrossings (n : ℕ) (w : List PlanarPiece) : Prop :=
  ∃ (h : wordAfter n w = n) (v : List PlanarPiece) (hv : IsCrossingWord n v) (H Q : ℤ),
    Nonempty (HomotopyEquiv (castTop h (wordComplex k n w)).1
      ((crossingWordKom (k := k) hv).shift H Q).1)

/-- A word of crossings. -/
theorem isShiftedCrossings_of_crossings (h : IsCrossingWord n w) :
    IsShiftedCrossings k n w := by
  obtain ⟨z⟩ := nonempty_shift_zero (crossingWordKom (k := k) h)
  exact ⟨h.wordAfter_eq, w, h, 0, 0, ⟨HomotopyEquiv.ofIso z.symm⟩⟩

/-- Isotopic words. -/
theorem IsShiftedCrossings.of_move (h : IsShiftedCrossings k n w) (e : IsotopyMove n u w) :
    IsShiftedCrossings k n u := by
  obtain ⟨hw, v, hv, H, Q, ⟨E⟩⟩ := h
  obtain ⟨d, -, f⟩ := e.exists_isShiftEquiv (k := k)
  have hu : wordAfter n u = n := e.wordAfter_eq ▸ hw
  obtain ⟨F⟩ := f.shifted hu hw 0 0
  rw [zero_add] at F
  obtain ⟨z⟩ := nonempty_shift_zero (castTop hu (wordComplex k n u))
  obtain ⟨G⟩ := nonempty_homotopyEquiv_shiftedComplex (ShiftedDotted.shiftBy k (n + n) d) d
    (Or.inl rfl) ⟨E⟩
  obtain ⟨S⟩ := nonempty_shift_shift (crossingWordKom (k := k) hv) d d H Q
  exact ⟨hu, v, hv, d + H, d + Q, ⟨((HomotopyEquiv.ofIso z.symm).trans F).trans
    (G.trans (HomotopyEquiv.ofIso S))⟩⟩

/-- One word after another. -/
theorem IsShiftedCrossings.append (h : IsShiftedCrossings k n u) (h' : IsShiftedCrossings k n w) :
    IsShiftedCrossings k n (u ++ w) := by
  obtain ⟨hu, v, hv, H, Q, ⟨E⟩⟩ := h
  obtain ⟨hw, v', hv', H', Q', ⟨E'⟩⟩ := h'
  have hw' : wordAfter (wordAfter n u) w = n := hu.symm ▸ hw
  have huw : wordAfter n (u ++ w) = n := by rw [wordAfter_append, hw']
  have hvv : IsCrossingWord n (v ++ v') := fun p hp =>
    (List.mem_append.1 hp).elim (hv p) (hv' p)
  obtain ⟨F⟩ := nonempty_homotopyEquiv_stackComplex (hc := Or.inl rfl)
    (castTop hw (wordComplex k n w)).2 (castTop hu (wordComplex k n u)).2
    ((crossingWordKom hv').shift H' Q').2 ((crossingWordKom hv).shift H Q).2 ⟨E'⟩ ⟨E⟩
  obtain ⟨S⟩ := nonempty_stack_shift (crossingWordKom (k := k) hv') (crossingWordKom (k := k) hv)
    H' Q' H Q
  obtain ⟨A⟩ := (isShiftEquiv_wordComplex_append (k := k) n u w).shifted huw hw' 0 0
  obtain ⟨B⟩ := (isShiftEquiv_wordComplex_append (k := k) n v v').shifted hvv.wordAfter_eq
    (show wordAfter (wordAfter n v) v' = n by rw [hv.wordAfter_eq, hv'.wordAfter_eq]) (H' + H)
    (Q' + Q)
  simp only [add_zero] at A B
  obtain ⟨z⟩ := nonempty_shift_zero (castTop huw (wordComplex k n (u ++ w)))
  obtain ⟨z'⟩ := nonempty_shift_zero
    (castTop hw' ((wordComplex k (wordAfter n u) w).stack (wordComplex k n u)))
  have key : ∀ {a : ℕ} (ha : a = n) (x : List PlanarPiece) (hx : wordAfter a x = n)
      (hx' : wordAfter n x = n) (Y : TangleKom k (n + a)),
      (castTop hx ((wordComplex k a x).stack Y) : TangleKom k (n + n)) =
        (castTop hx' (wordComplex k n x)).stack (castTop ha Y) := by
    rintro a rfl x hx hx' Y
    exact castTop_stack hx' _ _
  rw [key hu w hw' hw] at A z'
  rw [key hv.wordAfter_eq v' _ hv'.wordAfter_eq] at B
  simp only [crossingWordKom] at F S ⊢
  exact ⟨huw, v ++ v', hvv, H' + H, Q' + Q, ⟨((HomotopyEquiv.ofIso z.symm).trans
    (A.trans (HomotopyEquiv.ofIso z'))).trans (F.trans ((HomotopyEquiv.ofIso S).trans B.symm))⟩⟩

/-- A kink is straight strands moved in the two degrees. -/
theorem isShiftedCrossings_curl {i : ℕ} (o : Bool) (h : i < n) :
    IsShiftedCrossings k n [.cup (i + 1), .cross i o, .cap (i + 1)] := by
  have l := (isShiftEquiv_cup_slide (k := k) (n := n) (i := i + 1) (j := i) (!o) (Or.inl rfl) h
    h.le).stack_word [.cap (i + 1)]
  rw [Bool.not_not] at l
  obtain ⟨e⟩ := nonempty_kinked_zigzag (k := k) (n := n) (i := i + 1) (j := i) (!o) (Or.inl rfl)
    h h.le
  have hn : IsCrossingWord n ([] : List PlanarPiece) := fun p hp => by simp at hp
  have e₁ := (isShiftEquiv_wordComplex_append (k := k) n [.cup (i + 1), .cross i o]
    [.cap (i + 1)]).trans (l.trans (isShiftEquiv_wordComplex_append n [.cup i,
      .cross (i + 1) (!o)] [.cap (i + 1)]).symm)
  have h₀ : wordAfter n [.cup (i + 1), .cross i o, .cap (i + 1)] = n := by
    simp [wordAfter, after]
  obtain ⟨F⟩ := e₁.shifted h₀
    (show wordAfter n ([PlanarPiece.cup i, .cross (i + 1) (!o)] ++ [.cap (i + 1)]) = n by
      simp [wordAfter, after]) 0 0
  simp only [add_zero, neg_zero] at F
  obtain ⟨z⟩ := nonempty_shift_zero
    (castTop h₀ (wordComplex k n [.cup (i + 1), .cross i o, .cap (i + 1)]))
  obtain ⟨z'⟩ := nonempty_shift_zero (wordComplex k n [.cup i, .cross (i + 1) (!o), .cap (i + 1)])
  exact ⟨h₀, [], hn, _, _, ⟨((HomotopyEquiv.ofIso z.symm).trans F).trans
    ((HomotopyEquiv.ofIso z').trans e)⟩⟩

/-- **A cabled curl is a word of crossings moved in the two degrees**, among straight strands. -/
theorem isShiftedCrossings_curlRight (o : Bool) : ∀ n c y : ℕ,
    IsShiftedCrossings k (c + n + y) ((curlRight o n).map (PlanarPiece.move c))
  | 0, _, _ => isShiftedCrossings_of_crossings fun p hp => by
      simp [curlRight, nestedCups, nestedCaps, grid] at hp
  | A + 1, c, y => by
    refine IsShiftedCrossings.of_move ?_
      (((IsotopyMove.curlRight_add o A 1).move c).pad y)
    have h₁ := (isCrossingWord_grid o A 1).move c y
    have h₂ := isShiftedCrossings_curlRight o A (c + 1) y
    have h₃ := (isCrossingWord_grid o 1 A).move c y
    have h₄ : IsShiftedCrossings k (c + (A + 1) + y)
        ((curlRight o 1).map (PlanarPiece.move (c + A))) := by
      simpa [curlRight, nestedCups, nestedCaps, grid, crossingRow] using
        isShiftedCrossings_curl (k := k) (n := c + (A + 1) + y) (i := c + A) o (by omega)
    rw [show c + 1 + A + y = c + (A + 1) + y by omega] at h₂
    rw [Nat.add_comm 1 A] at h₃
    simpa [List.map_map, Function.comp_def] using (isShiftedCrossings_of_crossings h₁).append
      (h₂.append ((isShiftedCrossings_of_crossings h₃).append h₄))

variable {δ : ℤ} {w' : List PlanarPiece}

/-- Spanned pairs stay spanned above words equivalent to moved crossings. -/
theorem IsSpannedPair.prepend_shiftedCrossings (h : IsSpannedPair k δ n w w')
    (hu : IsShiftedCrossings k n u) : IsSpannedPair k δ n (u ++ w) (u ++ w') := by
  obtain ⟨hu, v, hv, a, b, ⟨E⟩⟩ := hu
  intro c hc hc' H H' Q Q' hH hQ
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_crossingWord (k := k) hv
  have e : ∀ {x : List PlanarPiece}, wordAfter n (u ++ x) = c → wordAfter n x = c := fun hx => by
    rwa [wordAfter_append, hu] at hx
  have key : ∀ (x : List PlanarPiece) (hx : wordAfter n (u ++ x) = c) (H Q : ℤ),
      Nonempty (toHtpy.obj ((castTop hx (wordComplex k n (u ++ x))).shift H Q).1 ≅
        toHtpy.obj (((castTop (e hx) (wordComplex k n x)).shift (H + a) (Q + b)).stack
          (crossingWordKom hv)).1) := by
    intro x hx H Q
    obtain ⟨A⟩ := (isShiftEquiv_wordComplex_append (k := k) n u x).shifted hx
      (show wordAfter (wordAfter n u) x = c by rw [hu, e hx]) H Q
    rw [add_zero, add_zero] at A
    have cast : ∀ {m : ℕ} (hm : m = n) (hx₁ : wordAfter m x = c) (hx₂ : wordAfter n x = c)
        (Y : TangleKom k (n + m)),
        (castTop hx₁ ((wordComplex k m x).stack Y) : TangleKom k (n + c)) =
          (castTop hx₂ (wordComplex k n x)).stack (castTop hm Y) := by
      rintro m rfl hx₁ hx₂ Y
      exact castTop_stack hx₂ _ _
    rw [cast hu _ (e hx)] at A
    obtain ⟨z⟩ := nonempty_shift_zero (castTop hu (wordComplex k n u))
    obtain ⟨S⟩ := nonempty_stack_shift (castTop (e hx) (wordComplex k n x))
      (castTop hu (wordComplex k n u)) H Q 0 0
    rw [add_zero, add_zero] at S
    obtain ⟨F⟩ := nonempty_homotopyEquiv_stackComplex (hc := Or.inl rfl)
      ((castTop (e hx) (wordComplex k n x)).shift H Q).2
      ((castTop hu (wordComplex k n u)).shift 0 0).2
      ((castTop (e hx) (wordComplex k n x)).shift H Q).2 ((crossingWordKom hv).shift a b).2
      ⟨HomotopyEquiv.refl _⟩ ⟨(HomotopyEquiv.ofIso z).trans E⟩
    obtain ⟨T⟩ := nonempty_stack_shift (castTop (e hx) (wordComplex k n x))
      (crossingWordKom (k := k) hv) H Q a b
    obtain ⟨U⟩ := nonempty_stack_shift (castTop (e hx) (wordComplex k n x))
      (crossingWordKom (k := k) hv) (H + a) (Q + b) 0 0
    obtain ⟨z'⟩ := nonempty_shift_zero (crossingWordKom (k := k) hv)
    rw [add_zero, add_zero] at U
    exact ⟨HomotopyCategory.isoOfHomotopyEquiv (A.trans ((HomotopyEquiv.ofIso S.symm).trans
      (F.trans (HomotopyEquiv.ofIso (T ≪≫ U.symm ≪≫ stackMapIso (Iso.refl _) z')))))⟩
  obtain ⟨F⟩ := key w hc H Q
  obtain ⟨F'⟩ := key w' hc' H' Q'
  exact ((h _ (e hc) (e hc') (H + a) (H' + a) (Q + b) (Q' + b)
    (by simp only [wordCrossings_append] at hH; omega) (by omega)).stackBelow
      (crossingWordKom hv) C' e₁ e₂).of_iso F F'

end FoamCat

end
