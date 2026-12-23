/-
The complex of a closed planar word as the Khovanov complex of its code.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CodeCube
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ReadingCircles
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.WordCube

/-!
# The complex of a closed planar word

A planar word without ends is read as a code.  The summands of its complex are the states of the
code, the circles of a summand are those of its state, and a dot at a place of the word is the dot
at a marked point of the code.  So over a field of characteristic zero the complex is the Khovanov
complex of the code.

## Main results

* `FoamCat.WordReading.isCodeCube`: the states.
* `FoamCat.WordReading.exists_stateComparison`: the comparison of the complexes.
-/

open CategoryTheory BarNatan Function
open Canon (LinkDiagram)
open Canon.LinkHomology (MarkedPoint markedCircle)

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {w : List PlanarPiece} {D : LinkDiagram} (R : WordReading w D)

namespace WordReading

variable (k) in
/-- The smoothings of the crossings of the code. -/
abbrev state : Fin D.numCrossings → SpotState (wordComplex k 0 w) := fun c =>
  wordState k 0 w (R.piece c)

theorem wordState_eq_true_iff (hw : Fits 0 w) {i : ℤ} {x : ((wordComplex k 0 w).1.X i).ι} {l : ℕ} :
    wordState k 0 w l i x = true ↔ ∃ c ∈ stateSet (R.state k) i x, R.piece c = l := by
  constructor
  · intro h
    obtain ⟨p, o, hl⟩ := exists_cross_of_wordState hw h
    obtain ⟨c, rfl⟩ := R.exists_piece l p o hl
    exact ⟨c, by simpa [stateSet] using h, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    simpa [stateSet] using hc

theorem card_stateSet (hw : Fits 0 w) (i : ℤ) (x : ((wordComplex k 0 w).1.X i).ι) :
    i = (stateSet (R.state k) i x).card := by
  rw [stateSet, Finset.natCast_card_filter]
  refine (degree_wordState hw i x).trans (Finset.sum_of_injOn R.piece R.piece_injective.injOn
    (fun c _ => ?_) (fun l _ hl => if_neg fun h => ?_) fun c _ => rfl).symm
  · obtain ⟨o, h, -⟩ := R.piece_eq c
    simpa using (List.getElem?_eq_some_iff.1 h).1
  · obtain ⟨c, -, rfl⟩ := (R.wordState_eq_true_iff hw).1 h
    exact hl ⟨c, by simp⟩

theorem wordState_eq_update (hw : Fits 0 w) {i j : ℤ} {x : ((wordComplex k 0 w).1.X i).ι}
    {y : ((wordComplex k 0 w).1.X j).ι} {c : Fin D.numCrossings}
    (h : stateSet (R.state k) j y = insert c (stateSet (R.state k) i x)) (l : ℕ) :
    wordState k 0 w l j y = update (fun l => wordState k 0 w l i x) (R.piece c) true l := by
  rw [Bool.eq_iff_iff, R.wordState_eq_true_iff hw, h]
  by_cases hl : l = R.piece c
  · subst hl
    simp
  · rw [update_of_ne hl, R.wordState_eq_true_iff hw]
    simp [Ne.symm hl]

/-- The places on one circle of a state have one dot. -/
theorem wordDot_eq (hw : Fits 0 w) (h0 : wordAfter 0 w = 0) {i : ℤ}
    {x : ((wordComplex k 0 w).1.X i).ι} {s t : ℕ × ℕ} (hs : IsPlace 0 w s) (ht : IsPlace 0 w t)
    {q q' : MarkedPoint D.toUnorientedDiagram} (hsq : R.LiesOn s q) (htq : R.LiesOn t q')
    (h : markedCircle q (stateSet (R.state k) i x) = markedCircle q' (stateSet (R.state k) i x)) :
    wordDot k 0 w s.1 s.2 i x = wordDot k 0 w t.1 t.2 i x :=
  Relation.EqvGen.eq_of_forall_eq (fun s : ℕ × ℕ => wordDot k 0 w s.1 s.2 i x)
    (isTraced_word hw i x).dot_eq (R.eqvGen_strand hw h0 (σ := fun l => wordState k 0 w l i x)
      (fun c => by simp [stateSet]) hs ht hsq htq h)

open scoped Classical in
/-- **The circles of a summand are those of its state.** -/
theorem exists_circles (hw : Fits 0 w) (h0 : wordAfter 0 w = 0)
    (hpl : ∀ p, ∃ s, IsPlace 0 w s ∧ R.LiesOn s p) (i : ℤ) (x : ((wordComplex k 0 w).1.X i).ι) :
    ∃ e : (((wordComplex k 0 w).1.X i).X x).smoothing.Loop ≃ D.Circle (stateSet (R.state k) i x),
      ∀ s p l, IsPlace 0 w s → R.LiesOn s p → e l = markedCircle p (stateSet (R.state k) i x) →
        wordDot k 0 w s.1 s.2 i x = dotAt _ (.inr (.inl l)) := by
  have T := isTraced_word (k := k) hw i x
  set B := stateSet (R.state k) i x
  have hB : ∀ c, c ∈ B ↔ wordState k 0 w (R.piece c) i x = true := fun c => by simp [B, stateSet]
  choose s hs hdot using fun l => T.cover (.inr (.inl l))
  choose q hq using fun l => R.exists_liesOn (s l) (hs l)
  -- every port is one of a loop
  have hport : ∀ z : Port (((wordComplex k 0 w).1.X i).X x).smoothing _,
      ∃ l, dotAt _ z = dotAt (((wordComplex k 0 w).1.X i).X x).smoothing (.inr (.inl l)) := by
    rintro (z | l | l)
    · exact absurd z.isLt (by omega)
    · exact ⟨l, rfl⟩
    · exact ⟨l, addDots_congr (DottedCobordism.id _) (x := .inr (.inr l)) (y := .inr (.inl l))
        rfl 1⟩
  refine ⟨Equiv.ofBijective (fun l => markedCircle (q l) B) ⟨fun l l' h => ?_, fun C => ?_⟩,
    fun t p l ht hp h => ((R.wordDot_eq hw h0 (hs l) ht (hq l) hp h).symm.trans (hdot l))⟩
  · have h1 := (hdot l).symm.trans
      ((R.wordDot_eq hw h0 (hs l) (hs l') (hq l) (hq l') h).trans (hdot l'))
    have h2 : Cobordism.idLabel _ (.inr (.inl l)) = Cobordism.idLabel _ (.inr (.inl l')) :=
      rel_of_dotAt_eq h1
    simpa [Cobordism.idLabel] using h2
  · obtain ⟨p, rfl⟩ := D.circleOf_surjective B C
    obtain ⟨t, ht, hp⟩ := hpl p
    let f : ℕ × ℕ → Option (D.Circle B) := fun s =>
      if h : ∃ q, R.LiesOn s q then some (markedCircle h.choose B) else none
    have hf : ∀ s q, IsPlace 0 w s → R.LiesOn s q → f s = some (markedCircle q B) :=
      fun s q hs hq => by
        have h : ∃ q, R.LiesOn s q := ⟨q, hq⟩
        rw [show f s = _ from dif_pos h, markedCircle_eq_of_samePlace
          ((R.liesOn_iff s _ q hs h.choose_spec).1 hq)]
    obtain ⟨g, hg, hgf⟩ := T.label f fun s t h => by
      obtain ⟨q, hq⟩ := R.exists_liesOn s h.1
      obtain ⟨q', hq'⟩ := R.exists_liesOn t (h.isPlace hw)
      rw [hf s q h.1 hq, hf t q' (h.isPlace hw) hq', R.markedCircle_eq_of_isStrand hw hB h hq hq']
    obtain ⟨z, hz, hgz⟩ := hgf t ht
    obtain ⟨l, hl⟩ := hport z
    obtain ⟨z', hz', hgz'⟩ := hgf (s l) (hs l)
    refine ⟨l, Option.some_injective _ ?_⟩
    rw [← hf (s l) (q l) (hs l) (hq l), ← hgz',
      hg z' z (rel_of_dotAt_eq (hz'.symm.trans ((hdot l).trans hl.symm))), hgz]
    exact hf t p ht hp

/-- **The complex of a closed planar word has the states of its code.** -/
theorem isCodeCube [Nontrivial k] (hw : Fits 0 w) (h0 : wordAfter 0 w = 0)
    (pl : MarkedPoint D.toUnorientedDiagram → ℕ × ℕ)
    (hpl : ∀ p, IsPlace 0 w (pl p) ∧ R.LiesOn (pl p) p) :
    IsCodeCube (wordComplex k 0 w) D (R.state k) (fun p => wordDot k 0 w (pl p).1 (pl p).2)
      0 0 := by
  refine ⟨fun B => ?_, fun i x => ?_, fun i x => ?_, fun i x => ?_, fun i j x y h => ?_,
    fun p i j x y => passes_wordDot _ _ x y, fun c i j x y hx hy => ?_⟩
  · obtain ⟨x, hx⟩ := exists_wordState_eq (k := k) hw (fun l => decide (∃ c ∈ B, R.piece c = l))
      fun l hl => by
        obtain ⟨c, -, rfl⟩ := of_decide_eq_true hl
        obtain ⟨o, h, -⟩ := R.piece_eq c
        exact ⟨_, o, h⟩
    refine ⟨x, Finset.ext fun c => ?_, fun y hy => wordState_injective hw fun l => ?_⟩
    · simp [stateSet, hx, R.piece_injective.eq_iff]
    · rw [hx, Bool.eq_iff_iff, R.wordState_eq_true_iff hw, hy, decide_eq_true_iff]
  · rw [add_zero]
    exact R.card_stateSet hw i x
  · rw [add_zero, shift_word_summand hw]
    exact R.card_stateSet hw i x
  · obtain ⟨e, he⟩ := R.exists_circles hw h0 (fun p => ⟨pl p, hpl p⟩) i x
    exact ⟨e, fun p l h => he (pl p) p l (hpl p).1 (hpl p).2 h⟩
  · obtain ⟨l, h1, h2⟩ := exists_edge_of_d_ne_zero hw h
    obtain ⟨c, hc, rfl⟩ := (R.wordState_eq_true_iff hw).1 ((h2 l).trans (update_self ..))
    refine ⟨c, by simpa [stateSet] using h1, Finset.ext fun c' => ?_⟩
    by_cases hc' : c' = c
    · simp [hc', stateSet, h2]
    · simp [hc', stateSet, h2, update_of_ne (R.piece_injective.ne hc')]
  · obtain ⟨o, hl, ho, hc⟩ := R.piece_eq c
    obtain ⟨g, hg⟩ := splits_word (x := x) (y := y) hw hl (by simpa [stateSet] using hx)
      (R.wordState_eq_update hw hy)
    have key : ∀ z, wordDot k 0 w (R.cornerAt z).1 (R.cornerAt z).2 i x =
        wordDot k 0 w (pl (.inl z)).1 (pl (.inl z)).2 i x := fun z =>
      R.wordDot_eq hw h0 (R.isPlace_cornerAt hw z) (hpl _).1 (R.liesOn_cornerAt z) (hpl _).2 rfl
    have h1 : R.cornerAt (c, R.slot c) = (R.piece c, R.left c) := by
      simp [cornerAt, cornerEnd, wordEndPlace]
    have h2 : R.cornerAt (c, 2 + R.slot c) = (R.piece c + 1, R.left c + 1) := by
      simp [cornerAt, cornerEnd, wordEndPlace]
    refine ⟨.inl (c, R.slot c), .inl (c, 2 + R.slot c), g, hg.trans ?_⟩
    rw [← key, ← key, h1, h2]
    rfl

/-- **The complex of a closed planar word is the Khovanov complex of its code.** -/
theorem exists_stateComparison {k : Type} [Field k] [CharZero k] (hD : D.IsPlanar)
    (hw : Fits 0 w) (h0 : wordAfter 0 w = 0) (q : ℤ) :
    ∃ φ, IsStateComparison (castTop h0 ((wordComplex k 0 w).shift (-D.numNegative) q)) D
        (D.numPositive - 2 * D.numNegative - q) φ ∧
      (∀ c, IsCrossingAt φ
        (((wordState k 0 w (R.piece c)).shift (-D.numNegative) q).castTop h0) c) ∧
      ∀ s p, IsPlace 0 w s → R.LiesOn s p →
        IsPointUnder φ (((wordDot k 0 w s.1 s.2).shift (-D.numNegative) q).castTop h0) p := by
  have hpl : ∀ p, ∃ s, IsPlace 0 w s ∧ R.LiesOn s p := by
    rintro (x | l)
    · exact ⟨_, R.isPlace_cornerAt hw x, R.liesOn_cornerAt x⟩
    · exact R.exists_free l
  choose pl hpl using hpl
  have H := ((R.isCodeCube (k := k) hw h0 pl hpl).shiftBy (-D.numNegative) q).castTop h0
  rw [zero_add (-(D.numNegative : ℤ)), zero_add q] at H
  obtain ⟨φ, h1, h2, h3⟩ := H.exists_stateComparison hD
  refine ⟨φ, h1, h2, fun s p hs hp => ?_⟩
  rw [show wordDot k 0 w s.1 s.2 = wordDot k 0 w (pl p).1 (pl p).2 from funext fun i =>
    funext fun x => R.wordDot_eq hw h0 hs (hpl p).1 hp (hpl p).2 rfl]
  exact h3 p

end WordReading

end FoamCat

end
