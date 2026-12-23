/-
A box in a diagram absorbs into one before it, also across a crossing of two bands.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableGridPlaces
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TurnedCrossing
import Canon.Lemmas.FurtherNotions.CutCable.CrossTangle

/-!
# Boxes behind crossings of bands

In a planar diagram of crossings and boxes there are projectors in some of the boxes and identity
tangles in the others.  A projector on a band absorbs into the one before it on that band, when they
are next to each other or when another band crosses between them.

## Main definitions

* `FurtherNotions.CutCable.keptBoxes`: projectors in some boxes and identity tangles in the others.
* `FurtherNotions.CutCable.IsCross`: the crossings of two bands in a diagram.

## Main results

* `FurtherNotions.CutCable.IsCross.nonempty_homotopyEquiv_left`,
  `FurtherNotions.CutCable.IsCross.nonempty_homotopyEquiv_right`: absorption across a crossing of bands.
* `FurtherNotions.CutCable.nonempty_homotopyEquiv_keptBoxes_next`: absorption into the next box.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory FurtherTheory.ColouredLink HomologicalComplex

noncomputable section

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R]

/-- The complexes in the boxes: `P` in those of `S` and identity tangles in the others. -/
def keptBoxes {κ : Type} [DecidableEq κ] (P : ∀ w, BddTangleComplex R w) (l : κ → ℕ)
    (S : Finset κ) (j : κ) : BddTangleComplex R (l j) :=
  if j ∈ S then P (l j) else BddTangleComplex.id

/-- A box of a part with its points numbered as in the diagram. -/
theorem nonempty_turnedRadial_box {a w : ℕ} (h : a = w) {Y : BddTangleComplex R a}
    (C : ∀ w, BddTangleComplex R w) (hY : Y = C a) (h' : w + w = a + a)
    (hd : (turnedRadial (finCongr h')).IsDrawable) :
    Nonempty (HomotopyEquiv ((turnedRadial (finCongr h')).aboveComplexOp hd
      (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (fun _ => Y.1) fun _ => Y.2) (C w).1) := by
  subst h
  subst hY
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_radial (R := R) hd
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (C a).1 (C a).2
  exact ⟨HomotopyEquiv.ofIso e⟩

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] {l : κ → ℕ}
  {k N w l₀ l₁ : ℕ} {T : ArcDiagram (ι ⊕ₗ κ) (cutSizes (fun _ => 4) l) k} (hT : T.IsDrawable)
  {P : ∀ w, BddTangleComplex R w} (hP : ∀ w, (P w).IsProjectorLike)
  {X : ι → CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ} (hX : ∀ p, boundedAbove (X p))

/-- The point of a crossing of a part, as a point of the diagram. -/
abbrev placedEnd (l : κ → ℕ) (k : ℕ) {L : ℕ} (c : Fin L ↪ ι) (ρ : Fin 4) (y : Σ _ : Fin L, Fin 4) :
    ArcEnd (ι ⊕ₗ κ) (cutSizes (fun _ => 4) l) k :=
  cutOld l (Sum.inr ⟨c y.1, y.2 + ρ⟩)

include hP in
/-- **A box behind a tangle absorbs into one before it.** -/
theorem nonempty_homotopyEquiv_keptBoxes_erase {W : List (Fin (N - 1))}
    {σ₀ : Fin w ⊕ Fin l₀ ≃ Fin N} {σ₁ : Fin w ⊕ Fin l₁ ≃ Fin N} {o₀ o₁ r₀ r₁ : ℕ}
    (h₀ : o₀ + w + r₀ = N) (h₁ : o₁ + w + r₁ = N) (hσ₀ : ∀ i, (σ₀ (Sum.inl i) : ℕ) = o₀ + i)
    (hσ₁ : ∀ i, (σ₁ (Sum.inl i) : ℕ) = o₁ + i) (hd₀ : (padArcs σ₀ σ₀).IsDrawable)
    (hd₁ : (padArcs σ₁ σ₁).IsDrawable) (hS : ∀ i, i + 1 < w → ∃ w' d s,
      TwistSlide.Slide N (o₁ + i) (W.map Fin.val) w' (o₀ + i) d s)
    (hpin : ∀ p, ∃ y, (wordArcs W).pair (Sum.inl p) = Sum.inr y) (hl : IsLinked (wordArcs W))
    (hw : 0 < w) (c : Fin W.length ↪ ι) (ρ : Fin 4)
    (hXc : ∀ p, X (c p) = crossingBracket R (true != decide (ρ = 1 ∨ ρ = 3)))
    {S : Finset κ} {i j : κ} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hwi : l i = w)
    (hwj : l j = w)
    (inner : ∀ y y', (wordArcs W).pair (Sum.inr y) = Sum.inr y' →
      T.pair (placedEnd l k c ρ y) = placedEnd l k c ρ y')
    (lower : ∀ y (s : Fin w) (q : Fin (l i + l i)), (wordArcs W).pair
        (Sum.inl (boundaryEquiv N N (Sum.inl (σ₀ (Sum.inl s))))) = Sum.inr y →
      (q : ℕ) = boundaryEquiv w w (Sum.inr s) →
      T.pair (placedEnd l k c ρ y) = cutBox l (fun _ => 4) k i q)
    (upper : ∀ y (s : Fin w) (q : Fin (l j + l j)), (wordArcs W).pair
        (Sum.inl (boundaryEquiv N N (Sum.inr (σ₁ (Sum.inl s))))) = Sum.inr y →
      (q : ℕ) = boundaryEquiv w w (Sum.inl s) →
      T.pair (placedEnd l k c ρ y) = cutBox l (fun _ => 4) k j q) :
    Nonempty (HomotopyEquiv
      (T.aboveComplexOp hT (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (boxedFill X (keptBoxes P l S)) (boundedAbove_boxedFill hX _))
      (T.aboveComplexOp hT (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (boxedFill X (keptBoxes P l (S.erase j))) (boundedAbove_boxedFill hX _))) := by
  let box : Fin 2 → κ := ![i, j]
  have hbox : ∀ s, l (box s) = w := by
    intro s
    fin_cases s
    · exact hwi
    · exact hwj
  have hsize : ∀ s, w + w = l (box s) + l (box s) := fun s => by rw [hbox]
  have hbox' : Function.Injective box := by
    intro s t h
    fin_cases s <;> fin_cases t
    · rfl
    · exact absurd h hij
    · exact absurd h.symm hij
    · rfl
  let f : Fin W.length ⊕ₗ Fin 2 ↪ ι ⊕ₗ κ :=
    { toFun := fun
        | Sum.inl p => toLex (Sum.inl (c p))
        | Sum.inr s => toLex (Sum.inr (box s))
      inj' := by
        rintro (p | s) (p' | s') h
        · exact congrArg (toLex ∘ Sum.inl) (c.injective (Sum.inl_injective (toLex.injective h)))
        · exact absurd (toLex.injective h) Sum.inl_ne_inr
        · exact absurd (toLex.injective h) Sum.inr_ne_inl
        · exact congrArg (toLex ∘ Sum.inr) (hbox' (Sum.inr_injective (toLex.injective h))) }
  let σ : ∀ x, Fin (cutSizes (fun _ : Fin W.length => 4) (fun _ : Fin 2 => w) x) ≃
      Fin (cutSizes (fun _ => 4) l (f x)) := fun
    | Sum.inl _ => (Equiv.addRight ρ : Fin 4 ≃ Fin 4)
    | Sum.inr s => finCongr (hsize s)
  have hσ : ∀ x q, σ x (finRotate _ q) = finRotate _ (σ x q) := by
    rintro (p | s) q
    · exact (show ∀ ρ q : Fin 4, finRotate 4 q + ρ = finRotate 4 (q + ρ) by decide) ρ q
    · exact (finRotate_cast (hsize s) q).symm
  have hmem : ∀ s, box s ∈ S := by
    intro s
    fin_cases s
    · exact hi
    · exact hj
  have key : ∀ (S' : Finset κ) (C : ∀ s : Fin 2, ∀ w, BddTangleComplex R w),
      (∀ s, keptBoxes P l S' (box s) = C s (l (box s))) → ∀ x, Nonempty (HomotopyEquiv
        ((turnedRadial (σ x)).aboveComplexOp (isDrawable_turnedRadial _ (hσ x))
          (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
          (fun _ => boxedFill X (keptBoxes P l S') (f x))
          fun _ => boundedAbove_boxedFill hX _ (f x))
        (boxedFill (fun _ => crossingBracket R true) (fun s => C s w) x)) := by
    rintro S' C hC (p | s)
    · have cross : ∀ Y (hY : boundedAbove Y),
          Y = crossingBracket R (true != decide (ρ = 1 ∨ ρ = 3)) → Nonempty (HomotopyEquiv
            ((turnedRadial (Equiv.addRight ρ)).aboveComplexOp
              (isDrawable_turnedRadial _ (hσ (toLex (Sum.inl p))))
              (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (fun _ => Y) fun _ => hY)
            (crossingBracket R true)) := by
        rintro _ _ rfl
        obtain ⟨e⟩ := nonempty_turnedRadial_crossingBracket (R := R) ρ true _ rfl
          (isDrawable_turnedRadial _ (hσ (toLex (Sum.inl p))))
        exact ⟨HomotopyEquiv.ofIso e⟩
      exact cross _ _ (hXc p)
    · exact nonempty_turnedRadial_box (hbox s) (C s) (hC s) _ _
  refine nonempty_homotopyEquiv_of_turnedPart f σ hσ
    (isDrawable_boxedArcs (isDrawable_wordArcs W) hd₀ hd₁) (isLinked_boxedArcs hpin hl hw)
    ((boxedArcs_loops hpin).trans (loops_wordArcs W)) (exists_boxedArcs_pair hpin) hT ?_
    (Or.inl rfl) (boundedAbove_boxedFill hX _) (boundedAbove_boxedFill hX _) ?_
    (boundedAbove_boxedFill (fun _ => boundedAbove_crossingBracket R true) _)
    (boundedAbove_boxedFill (fun _ => boundedAbove_crossingBracket R true) _)
    (key S (fun _ => P) fun s => if_pos (hmem s))
    (key (S.erase j) ![P, fun _ => BddTangleComplex.id] fun s => ?_) ?_
  · refine boxedArcs_cases hpin (fun z z' h => ?_) inner (fun y s h => ?_) fun y s h => ?_
    · rw [← h, T.pair_pair]
    · exact lower y s (Fin.cast (hsize 0) _) h rfl
    · exact upper y s (Fin.cast (hsize 1) _) h rfl
  · rintro (p | a) ha
    · exact ⟨HomotopyEquiv.refl _⟩
    · have hne : a ≠ j := by
        rintro rfl
        exact ha ⟨toLex (Sum.inr 1), rfl⟩
      have e : keptBoxes P l S a = keptBoxes P l (S.erase j) a := by
        simp only [keptBoxes, Finset.mem_erase, ne_eq, hne, not_false_eq_true, true_and]
      exact ⟨HomotopyEquiv.ofIso (eqToIso (congrArg Subtype.val e))⟩
  · fin_cases s
    · exact if_pos (Finset.mem_erase.2 ⟨hij, hi⟩)
    · exact if_neg (Finset.notMem_erase j S)
  · refine StackClass.mk_eq_mk.1 ((mk_tangleOp_boxedArcs h₀ h₁ hσ₀ hσ₁ (isDrawable_wordArcs W) hd₀
      hd₁ (fun _ => boundedAbove_crossingBracket R true) _).trans (Eq.trans ?_
        (mk_tangleOp_boxedArcs h₀ h₁ hσ₀ hσ₁ (isDrawable_wordArcs W) hd₀ hd₁
          (fun _ => boundedAbove_crossingBracket R true) _).symm))
    exact (boxAt_mul_wordArcs_mul h₀ h₁ hS (hP w)).trans (boxAt_id_mul h₁ _).symm

section Cross

variable {n m : ℕ} (c : Fin m × Fin n ↪ ι) (ρ : Fin 4)

/-- A point of a crossing of two bands, as a point of the diagram. -/
abbrev gridEnd (l : κ → ℕ) (k : ℕ) (c : Fin m × Fin n ↪ ι) (ρ : Fin 4) (a : Fin m) (b : Fin n)
    (q : Fin 4) : ArcEnd (ι ⊕ₗ κ) (cutSizes (fun _ => 4) l) k :=
  cutOld l (Sum.inr ⟨c (a, b), q + ρ⟩)

/-- The crossings of two bands in a diagram: the strands run from one to the next. -/
structure IsCross (T : ArcDiagram (ι ⊕ₗ κ) (cutSizes (fun _ => 4) l) k) : Prop where
  /-- The strands from the right. -/
  right (a : Fin m) (b b' : Fin n) : (b' : ℕ) = b + 1 →
    T.pair (gridEnd l k c ρ a b 1) = gridEnd l k c ρ a b' 3
  /-- The strands from the left. -/
  left (b : Fin n) (a a' : Fin m) : (a' : ℕ) = a + 1 →
    T.pair (gridEnd l k c ρ a b 2) = gridEnd l k c ρ a' b 0

variable {c ρ}

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
/-- The points of the crossings, as those of the word. -/
theorem placedEnd_crossLetter (a : Fin m) (b : Fin n) (q : Fin 4) :
    placedEnd l k (crossLetter.symm.toEmbedding.trans c) ρ ⟨crossLetter (a, b), q⟩ =
      gridEnd l k c ρ a b q :=
  congrArg (fun x => cutOld l (Sum.inr ⟨c x, q + ρ⟩ : ArcEnd ι (fun _ => 4) k))
    (crossLetter.symm_apply_apply (a, b))

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
/-- The arcs between the crossings. -/
theorem IsCross.pair_eq (h : IsCross c ρ T) :
    ∀ y y', (crossArcs n m).pair (Sum.inr y) = Sum.inr y' →
      T.pair (placedEnd l k (crossLetter.symm.toEmbedding.trans c) ρ y) =
        placedEnd l k (crossLetter.symm.toEmbedding.trans c) ρ y' := by
  refine crossArcs_cases (fun z z' h => ?_) (fun a b b' hb => ?_) fun b a a' ha => ?_
  · rw [← h, T.pair_pair]
  · rw [placedEnd_crossLetter, placedEnd_crossLetter, h.right a b b' hb]
  · rw [placedEnd_crossLetter, placedEnd_crossLetter, h.left b a a' ha]

include hP in
/-- **A box on the band from the left** absorbs into one before the crossings. -/
theorem IsCross.nonempty_homotopyEquiv_left (h : IsCross c ρ T) (hn : 0 < n) (hm : 0 < m)
    (hXc : ∀ p, X (c p) = crossingBracket R (true != decide (ρ = 1 ∨ ρ = 3)))
    {S : Finset κ} {i j : κ} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hwi : l i = n)
    (hwj : l j = n)
    (lower : ∀ (b : Fin n) (a : Fin m) (q : Fin (l i + l i)), (a : ℕ) = 0 →
      (q : ℕ) = n + (n - 1 - b) → T.pair (gridEnd l k c ρ a b 0) = cutBox l (fun _ => 4) k i q)
    (upper : ∀ (b : Fin n) (a : Fin m) (q : Fin (l j + l j)), (a : ℕ) + 1 = m → (q : ℕ) = b →
      T.pair (gridEnd l k c ρ a b 2) = cutBox l (fun _ => 4) k j q) :
    Nonempty (HomotopyEquiv
      (T.aboveComplexOp hT (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (boxedFill X (keptBoxes P l S)) (boundedAbove_boxedFill hX _))
      (T.aboveComplexOp hT (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (boxedFill X (keptBoxes P l (S.erase j))) (boundedAbove_boxedFill hX _))) := by
  refine nonempty_homotopyEquiv_keptBoxes_erase hT hP hX (N := n + m) (W := crossWord n m)
    (σ₀ := finSumFinEquiv) (σ₁ := (leftSplit m n).trans (finCongr (add_comm m n))) (o₀ := 0)
    (o₁ := m) (r₀ := m) (r₁ := 0) (by omega) (by omega) (fun i => by simp) (fun i => ?_)
    (isDrawable_padArcs_right n n m) (isDrawable_padArcs_finCongr _ (isDrawable_padArcs_left m n n))
    (fun i hi => ?_) (exists_crossArcs_pair hn hm) isLinked_crossArcs hn
    (crossLetter.symm.toEmbedding.trans c) ρ (fun p => hXc _) hi hj hij hwi hwj h.pair_eq
    (fun y s q hy hq => ?_) fun y s q hy hq => ?_
  · simp [leftSplit_inl, add_comm]
  · exact ⟨_, _, _, by
      rw [map_val_crossWord, zero_add]
      exact TwistSlide.slide_gridWord_right hi m le_rfl⟩
  · obtain rfl := Sum.inr_injective
      (hy.symm.trans (crossArcs_pair_bottom_left s (a := ⟨0, hm⟩) rfl))
    rw [placedEnd_crossLetter]
    exact lower s _ q rfl (hq.trans (val_boundaryEquiv _))
  · obtain rfl := Sum.inr_injective
      (hy.symm.trans (crossArcs_pair_top_right s (a := ⟨m - 1, by omega⟩) (by simp; omega)
        (by simp [leftSplit_inl, add_comm])))
    rw [placedEnd_crossLetter]
    exact upper s _ q (by simp; omega) hq

include hP in
/-- **A box on the band from the right** absorbs into one before the crossings. -/
theorem IsCross.nonempty_homotopyEquiv_right (h : IsCross c ρ T) (hn : 0 < n) (hm : 0 < m)
    (hXc : ∀ p, X (c p) = crossingBracket R (true != decide (ρ = 1 ∨ ρ = 3)))
    {S : Finset κ} {i j : κ} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hwi : l i = m)
    (hwj : l j = m)
    (lower : ∀ (a : Fin m) (b : Fin n) (q : Fin (l i + l i)), (b : ℕ) + 1 = n →
      (q : ℕ) = m + (m - 1 - a) → T.pair (gridEnd l k c ρ a b 1) = cutBox l (fun _ => 4) k i q)
    (upper : ∀ (a : Fin m) (b : Fin n) (q : Fin (l j + l j)), (b : ℕ) = 0 → (q : ℕ) = a →
      T.pair (gridEnd l k c ρ a b 3) = cutBox l (fun _ => 4) k j q) :
    Nonempty (HomotopyEquiv
      (T.aboveComplexOp hT (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (boxedFill X (keptBoxes P l S)) (boundedAbove_boxedFill hX _))
      (T.aboveComplexOp hT (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (boxedFill X (keptBoxes P l (S.erase j))) (boundedAbove_boxedFill hX _))) := by
  refine nonempty_homotopyEquiv_keptBoxes_erase hT hP hX (N := n + m) (W := crossWord n m)
    (σ₀ := leftSplit n m) (σ₁ := finSumFinEquiv.trans (finCongr (add_comm m n))) (o₀ := n)
    (o₁ := 0) (r₀ := 0) (r₁ := n) (by omega) (by omega) (fun i => by simp [leftSplit_inl])
    (fun i => by simp) (isDrawable_padArcs_left n m m)
    (isDrawable_padArcs_finCongr _ (isDrawable_padArcs_right m m n))
    (fun i hi => ?_) (exists_crossArcs_pair hn hm) isLinked_crossArcs hm
    (crossLetter.symm.toEmbedding.trans c) ρ (fun p => hXc _) hi hj hij hwi hwj h.pair_eq
    (fun y s q hy hq => ?_) fun y s q hy hq => ?_
  · exact ⟨_, _, _, by
      rw [map_val_crossWord, zero_add]
      exact TwistSlide.slide_gridWord_left m hi le_rfl⟩
  · obtain rfl := Sum.inr_injective
      (hy.symm.trans (crossArcs_pair_bottom_right s (b := ⟨n - 1, by omega⟩) (by simp; omega)))
    rw [placedEnd_crossLetter]
    exact lower s _ q (by simp; omega) (hq.trans (val_boundaryEquiv _))
  · obtain rfl := Sum.inr_injective
      (hy.symm.trans (crossArcs_pair_top_left s (b := ⟨0, hn⟩) rfl (by simp)))
    rw [placedEnd_crossLetter]
    exact upper s _ q rfl hq

end Cross

include hP in
/-- **A box absorbs** into one next to it on its band. -/
theorem nonempty_homotopyEquiv_keptBoxes_next {S : Finset κ} {i j : κ} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (hwi : l i = w) (hwj : l j = w) (hw : 0 < w)
    (h : ∀ (s : Fin w) (q : Fin (l j + l j)) (q' : Fin (l i + l i)), (q : ℕ) = s →
      (q' : ℕ) = w + (w - 1 - s) →
      T.pair (cutBox l (fun _ => 4) k j q) = cutBox l (fun _ => 4) k i q') :
    Nonempty (HomotopyEquiv
      (T.aboveComplexOp hT (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (boxedFill X (keptBoxes P l S)) (boundedAbove_boxedFill hX _))
      (T.aboveComplexOp hT (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (boxedFill X (keptBoxes P l (S.erase j))) (boundedAbove_boxedFill hX _))) := by
  let box : Fin 2 → κ := ![j, i]
  have hbox : ∀ s, l (box s) = w := by
    intro s
    fin_cases s
    · exact hwj
    · exact hwi
  have hsize : ∀ s, w + w = l (box s) + l (box s) := fun s => by rw [hbox]
  have hrot : ∀ s (q : Fin (w + w)), finCongr (hsize s) (finRotate _ q) =
      finRotate _ (finCongr (hsize s) q) := fun s q => (finRotate_cast (hsize s) q).symm
  let f : Fin 2 ↪ ι ⊕ₗ κ :=
    { toFun := fun s => toLex (Sum.inr (box s))
      inj' := by
        intro s t h
        have h' := Sum.inr_injective (toLex.injective h)
        fin_cases s <;> fin_cases t
        · rfl
        · exact absurd h'.symm hij
        · exact absurd h' hij
        · rfl }
  have hmem : ∀ s, box s ∈ S := by
    intro s
    fin_cases s
    · exact hj
    · exact hi
  have key : ∀ (S' : Finset κ) (C : ∀ s : Fin 2, ∀ w, BddTangleComplex R w),
      (∀ s, keptBoxes P l S' (box s) = C s (l (box s))) → ∀ s, Nonempty (HomotopyEquiv
        ((turnedRadial (finCongr (hsize s))).aboveComplexOp (isDrawable_turnedRadial _ (hrot s))
          (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
          (fun _ => boxedFill X (keptBoxes P l S') (f s))
          fun _ => boundedAbove_boxedFill hX _ (f s)) (C s w).1) :=
    fun S' C hC s => nonempty_turnedRadial_box (hbox s) (C s) (hC s) _ _
  have inner : ∀ (s : Fin 2) c z, (towerArcs 2 w).pair (Sum.inr ⟨s, boundaryEquiv w w c⟩) =
      Sum.inr z → T.pair (Sum.inr ⟨f s, finCongr (hsize s) (boundaryEquiv w w c)⟩) =
        Sum.inr ⟨f z.1, finCongr (hsize z.1) z.2⟩ := by
    have between : ∀ c : Fin w, T.pair (cutBox l (fun _ => 4) k j (Fin.cast (hsize 0)
        (boundaryEquiv w w (Sum.inl c)))) = cutBox l (fun _ => 4) k i (Fin.cast (hsize 1)
          (boundaryEquiv w w (Sum.inr c))) :=
      fun c => h c _ _ rfl (val_boundaryEquiv (Sum.inr c : Fin w ⊕ Fin w))
    intro s c z hz
    fin_cases s <;> rcases c with c | c
    · obtain rfl := Sum.inr_injective ((towerArcs_pair_between (s := (0 : Fin 2)) (t := 1) rfl
        c).symm.trans hz)
      exact between c
    · exact absurd ((towerArcs_pair_top (s := (0 : Fin 2)) rfl c).symm.trans hz) Sum.inl_ne_inr
    · exact absurd ((towerArcs_pair_bot (s := (1 : Fin 2)) rfl c).symm.trans hz) Sum.inl_ne_inr
    · have e : (towerArcs 2 w).pair (layerTop 1 c) = layerBot 0 c := by
        rw [← towerArcs_pair_between (s := (0 : Fin 2)) (t := 1) rfl c, ArcDiagram.pair_pair]
      obtain rfl := Sum.inr_injective (e.symm.trans hz)
      exact (congrArg T.pair (between c).symm).trans (T.pair_pair _)
  refine nonempty_homotopyEquiv_of_turnedPart (ks := cutSizes (fun _ => 4) l) f
    (fun s => finCongr (hsize s)) hrot (isDrawable_towerArcs 1) (fun F hF => ?_) rfl
    (fun p => ?_) hT (fun y y' h => ?_) (Or.inl rfl) (boundedAbove_boxedFill hX _)
    (boundedAbove_boxedFill hX _) ?_ (fun _ => (P w).2)
    (fun s => ((![fun _ => BddTangleComplex.id, P] : Fin 2 → ∀ w, BddTangleComplex R w) s w).2)
    (key S (fun _ => P) fun s => if_pos (hmem s))
    (key (S.erase j) ![fun _ => BddTangleComplex.id, P] fun s => ?_) ?_
  · have e := hF _ _ (towerArcs_pair_between (s := (0 : Fin 2)) (t := 1) rfl (⟨0, hw⟩ : Fin w))
    intro s t
    fin_cases s <;> fin_cases t
    · rfl
    · exact e
    · exact e.symm
    · rfl
  · obtain ⟨c | c, rfl⟩ := (boundaryEquiv w w).surjective p
    · exact ⟨_, (congrArg (towerArcs 2 w).pair (towerArcs_pair_bot (s := (1 : Fin 2)) rfl
        c).symm).trans ((towerArcs 2 w).pair_pair _)⟩
    · exact ⟨_, (congrArg (towerArcs 2 w).pair (towerArcs_pair_top (s := (0 : Fin 2)) rfl
        c).symm).trans ((towerArcs 2 w).pair_pair _)⟩
  · obtain ⟨s, p⟩ := y
    obtain ⟨c, rfl⟩ := (boundaryEquiv w w).surjective p
    exact inner s c y' h
  · rintro (p | a) ha
    · exact ⟨HomotopyEquiv.refl _⟩
    · have hne : a ≠ j := by
        rintro rfl
        exact ha ⟨0, rfl⟩
      have e : keptBoxes P l S a = keptBoxes P l (S.erase j) a := by
        simp only [keptBoxes, Finset.mem_erase, ne_eq, hne, not_false_eq_true, true_and]
      exact ⟨HomotopyEquiv.ofIso (eqToIso (congrArg Subtype.val e))⟩
  · fin_cases s
    · exact if_neg (Finset.notMem_erase j S)
    · exact if_pos (Finset.mem_erase.2 ⟨hij, hi⟩)
  · obtain ⟨Q, hQ, e⟩ := hP w
    have hbox : StackClass.IsBox w 0 (StackClass.mk (P w)) :=
      ⟨⟨Q, hQ.boundedAbove⟩, .ofProjector hQ, StackClass.mk_eq_mk.2 (e.map .symm)⟩
    have hmul : StackClass.mk (P w) * StackClass.mk (P w) = StackClass.mk (P w) :=
      hbox.mul_eq fun i hi hi' => mul_one (StackClass.mk (P w)) ▸ hbox.killedAt_mul hi hi' 1
    refine StackClass.mk_eq_mk.1 ((mk_tower 1 fun _ => P w).trans (Eq.trans ?_ (mk_tower 1 fun s =>
      (![fun _ => BddTangleComplex.id, P] : Fin 2 → ∀ w, BddTangleComplex R w) s w).symm))
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, hmul]
    exact (one_mul _).symm

end

end FurtherNotions.CutCable
