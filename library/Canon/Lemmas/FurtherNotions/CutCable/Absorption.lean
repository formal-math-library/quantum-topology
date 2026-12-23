/-
A projector below a word in crossings absorbs one above it.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BandMoves
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedClasses
import Canon.Lemmas.FurtherNotions.CutCable.BoxedTangle

/-!
# Absorption along a word in crossings

When caps slide through a word in crossings, from some strands above it down to as many strands
below it, a projector on the strands below absorbs one on the strands above.

## Main results

* `FurtherNotions.CutCable.killedAt_wordClass_mul`: a cap slides through a word.
* `FurtherNotions.CutCable.mk_tangleOp_wordArcs`: the diagram of a word has the complex of the word.
* `FurtherNotions.CutCable.boxAt_mul_wordArcs_mul`: absorption.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory FurtherTheory.ColouredLink HomologicalComplex

noncomputable section

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {N w : ℕ}

/-- A box with the identity tangle changes nothing. -/
theorem boxAt_id_mul {o l : ℕ} (h : o + w + l = N) (x : StackClass R N) :
    StackClass.boxAt h BddTangleComplex.id * x = x := by
  let I : ShiftedDotted R (w + w) :=
    ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id w)) 0
  let C : BddTangleComplex R w := ⟨oneSummand _ 0 I, boundedAbove_oneSummand _ _⟩
  rw [StackClass.boxAt_congr h (C' := C) ⟨HomotopyEquiv.ofIso (diagramIsoOneSummand _)⟩]
  subst h
  induction x using Quotient.ind with | _ X =>
  obtain ⟨h₁, h₂, h₃⟩ := padLeft_toDiagram o I
  obtain ⟨k₁, k₂, k₃⟩ := padRight_toDiagram l ((padLeft R o w w).obj I)
  refine StackClass.mk_eq_mk.2 (((C.padLeft o).padRight l).nonempty_stack_of_arcs X
    (fun p hp => ?_) ⟨(⟨rfl⟩ : PLift ((0 : ℤ) = 0)), k₃.trans (h₃.trans rfl), ⟨?_, ?_⟩, ?_⟩)
  · exact Functor.map_isZero (padRight R (o + w) (o + w) l).mapMat_
      (Functor.map_isZero (padLeft R o w w).mapMat_ (isZero_oneSummand I (by omega)))
  · refine k₁.trans ?_
    rw [h₁, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram,
      TemperleyLiebB.Diagram.tensor_id, TemperleyLiebB.Diagram.tensor_id]
  · refine k₂.trans (h₂.trans ?_)
    rw [ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram]
  · rintro ⟨p, ⟨hp⟩⟩ hne
    obtain rfl : p = 0 := hp
    exact absurd rfl hne

/-- The class of a word in crossings. -/
def wordClass (R : Type) [CommRing R] (W : List (Fin (N - 1))) : StackClass R N :=
  StackClass.mk ⟨braidWordComplex R W, boundedAbove_braidWordComplex R W⟩

/-- **A cap slides through a word** and kills what it kills below. -/
theorem killedAt_wordClass_mul {i j d s : ℕ} {W : List (Fin (N - 1))} {w' : List ℕ}
    (S : TwistSlide.Slide N i (W.map Fin.val) w' j d s) {x : StackClass R N}
    (hx : x.KilledAt j) : (wordClass R W * x).KilledAt i := by
  obtain ⟨X, rfl, hX⟩ := hx
  rw [wordClass, ← StackClass.mk_stack, StackClass.killedAt_mk]
  obtain ⟨W', -, f⟩ := upFamily_capMoves.slide (R := R) (Or.inl rfl) S W rfl
  obtain ⟨hi, hj, -⟩ := S.range
  obtain ⟨e⟩ := f hi hj 0 0
  simp only [upFamily_word] at e
  have hWb := boundedAbove_braidWordComplex R W
  have hWb' := boundedAbove_braidWordComplex R W'
  have hcap := fun i (hi : i + 1 < N) (r t : ℤ) =>
    (boundedAbove_oneSummand r _ :
      boundedAbove (CrossingFamily.CapMoves.capComplex R (ComplexShape.up ℤ) i hi r t))
  obtain ⟨α₁⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) (hcap i hi 0 0) hWb X.2
  obtain ⟨α₂⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hWb'
    (hcap j hj (0 - d) (0 + -1 * s)) X.2
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
    (boundedAbove_stackComplex (Or.inl rfl) (hcap i hi 0 0) hWb) X.2
    (boundedAbove_stackComplex (Or.inl rfl) hWb' (hcap j hj (0 - d) (0 + -1 * s))) X.2 ⟨e⟩
    ⟨HomotopyEquiv.refl _⟩
  obtain ⟨H⟩ := isContractibleComplex_stack_right hWb'
    (boundedAbove_stackComplex (Or.inl rfl) (hcap j hj (0 - d) (0 + -1 * s)) X.2)
    (hX.shifted hj _ _)
  exact ⟨hi, ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
    ((HomotopyEquiv.ofIso α₂.symm).trans (E.symm.trans ((HomotopyEquiv.ofIso α₁).trans
      (HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl) (hcap i hi 0 0)
        (boundedAbove_stackComplex (Or.inl rfl) hWb X.2) (boundedAbove_diagramComplex R _ _)
        (BddTangleComplex.stack ⟨_, hWb⟩ X).2 (diagramIsoOneSummand _).symm
        (Iso.refl _))))))).nonempty_homotopy⟩

/-- The diagram of a word with crossings in its holes is the word, moved. -/
theorem mk_tangleOp_wordArcs (W : List (Fin (N - 1))) :
    StackClass.mk (tangleOp (isDrawable_wordArcs W) (X := fun _ => crossingBracket R true)
      fun _ => boundedAbove_crossingBracket R true) =
        shiftClass R N (W.length : ℤ) * wordClass R W := by
  let G := tangleOp (isDrawable_wordArcs W) (X := fun _ => crossingBracket R true)
    fun _ => boundedAbove_crossingBracket R true
  obtain ⟨e₁⟩ := nonempty_braidWordComplex_wordArcs (R := R) W
  obtain ⟨e₂⟩ := nonempty_boundedAboveOperation_shift
    (fun _ : Fin W.length => ShiftedDotted.shiftBy R 4 (-1))
    (ShiftedDotted.shiftBy R (N + N) (∑ _ : Fin W.length, (-1 : ℤ)))
    ((wordArcs W).shiftedDotOpShiftIso (isDrawable_wordArcs W) fun _ => -1)
    (isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs W))
    (isSlotAdditive_shiftedDotOp R _ (isDrawable_wordArcs W))
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (fun _ => -1)
    (fun _ => crossingBracket R true) fun _ => boundedAbove_crossingBracket R true
  have h : wordClass R W = StackClass.mk (G.shift (∑ _ : Fin W.length, (-1 : ℤ))) :=
    StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso (e₁ ≪≫ e₂)⟩
  rw [h, mk_shift, ← mul_assoc, ← shiftClass_add]
  simp [shiftClass_zero, G]

/-- **A projector below a word absorbs one above it** on strands between which caps slide. -/
theorem boxAt_mul_wordArcs_mul {o₀ o₁ l₀ l₁ : ℕ} (h₀ : o₀ + w + l₀ = N) (h₁ : o₁ + w + l₁ = N)
    {W : List (Fin (N - 1))} (hS : ∀ i, i + 1 < w → ∃ w' d s,
      TwistSlide.Slide N (o₁ + i) (W.map Fin.val) w' (o₀ + i) d s)
    {C : BddTangleComplex R w} (hC : C.IsProjectorLike) :
    StackClass.boxAt h₁ C * (StackClass.mk (tangleOp (isDrawable_wordArcs W)
        (X := fun _ => crossingBracket R true) fun _ => boundedAbove_crossingBracket R true) *
          StackClass.boxAt h₀ C) =
      StackClass.mk (tangleOp (isDrawable_wordArcs W) (X := fun _ => crossingBracket R true)
        fun _ => boundedAbove_crossingBracket R true) * StackClass.boxAt h₀ C := by
  refine (StackClass.isBox_boxAt h₁ hC).mul_eq fun i hi hi' => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨w', d, s, S⟩ := hS i (by omega)
  have hk : (StackClass.boxAt h₀ C).KilledAt (o₀ + i) := by
    rw [← mul_one (StackClass.boxAt h₀ C)]
    exact (StackClass.isBox_boxAt h₀ hC).killedAt_mul (by omega) (by omega) 1
  obtain ⟨X, hX, hX'⟩ := killedAt_wordClass_mul S hk
  rw [mk_tangleOp_wordArcs, mul_assoc, (shiftClass_commute _ _).eq, ← hX]
  exact ⟨X.stack _, rfl, hX'.stack_left _⟩

end

end FurtherNotions.CutCable
