/-
Complexes of tangles killed by caps are killed by cups.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexAssoc

/-!
# Turnbacks on one side

A complex of `(n, n)`-tangles, bounded above, that becomes contractible under every cap on top is
homotopy equivalent to its product with a categorified projector on top. A cup below turns this
product into one whose lower factor has an arc between two top points in every summand, and such
arcs kill the projector. So the complex becomes contractible under every cup below too, and the
other way round.

## Main results

* `FurtherNotions.isContractibleUnderTurnbacks_of_caps`,
  `FurtherNotions.isContractibleUnderTurnbacks_of_cups`: one half of contractibility under turnbacks
  gives the other.
-/

open CategoryTheory Limits HomologicalComplex BarNatan

namespace FurtherNotions

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {c : ComplexShape ℤ} {a b d n : ℕ}

/-- A diagram with more top points than bottom points joins two top points. -/
theorem exists_topArc_of_lt (h : a < n) (D : Diagram a n) :
    ∃ i j, D.1 (Sum.inr i) = Sum.inr j := by
  by_contra hno
  push Not at hno
  have hg : ∀ i, ∃ j, D.1 (Sum.inr i) = Sum.inl j := fun i => by
    rcases hfi : D.1 (Sum.inr i) with j | j
    · exact ⟨j, rfl⟩
    · exact absurd hfi (hno i j)
  choose g hg using hg
  refine absurd (Fintype.card_le_of_injective g fun i i' e => ?_) (by simpa using h)
  have e' : D.1 (D.1 (Sum.inr i)) = D.1 (D.1 (Sum.inr i')) := by rw [hg, hg, e]
  rwa [D.2.1, D.2.1, Sum.inr.injEq] at e'

/-- A diagram with more bottom points than top points joins two bottom points. -/
theorem exists_bottomArc_of_lt (h : a < n) (D : Diagram n a) :
    ∃ i j, D.1 (Sum.inl i) = Sum.inl j := by
  obtain ⟨i, j, hij⟩ := exists_topArc_of_lt h D.flip
  refine ⟨i, j, ?_⟩
  have := congrArg Sum.swap hij
  simpa [Diagram.flip, TemperleyLiebB.flipPartner] using this

variable {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + d))) c}
  {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) c}

/-- A product of complexes is contractible when every summand of the lower factor makes the upper
one contractible. -/
theorem isContractibleComplex_stackComplex_bot (hc : StepsByOne c) (hX : boundedAbove X)
    (hY : boundedAbove Y) (h : ∀ (p : ℤ) (y : (Y.X p).ι),
      (((stackBot d ((Y.X p).X y)).mapMat_.mapHomologicalComplex c).obj X).IsContractibleOn
        Set.univ) :
    IsContractibleComplex (stackComplex hc X Y hX hY) := by
  refine (isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp hc 0
    (fun _ _ _ _ => Set.mem_univ _) fun x => ?_).nonempty_homotopy
  obtain ⟨e⟩ := nonempty_slotZero_complexIso X (chosenObj (stackFamily X Y) x) _ rfl
  exact ((h _ (x 1).2).of_homotopyEquiv (HomotopyEquiv.ofIso e.symm)).mono (Set.subset_univ _)

/-- A product of complexes is contractible when every summand of the upper factor makes the lower
one contractible. -/
theorem isContractibleComplex_stackComplex_top (hc : StepsByOne c) (hX : boundedAbove X)
    (hY : boundedAbove Y) (h : ∀ (p : ℤ) (x : (X.X p).ι),
      (((stackTop a ((X.X p).X x)).mapMat_.mapHomologicalComplex c).obj Y).IsContractibleOn
        Set.univ) :
    IsContractibleComplex (stackComplex hc X Y hX hY) := by
  refine (isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp hc 1
    (fun _ _ _ _ => Set.mem_univ _) fun x => ?_).nonempty_homotopy
  obtain ⟨e⟩ := nonempty_slotOne_complexIso Y (chosenObj (stackFamily X Y) x) _ rfl
  exact ((h _ (x 0).2).of_homotopyEquiv (HomotopyEquiv.ofIso e.symm)).mono (Set.subset_univ _)

/-- Contractibility passes along homotopy equivalences. -/
theorem isContractibleComplex_of_homotopyEquiv {V : Type*} [Category V] [Preadditive V]
    {K L : HomologicalComplex V c} (e : HomotopyEquiv K L) (h : IsContractibleComplex K) :
    IsContractibleComplex L := by
  obtain ⟨H⟩ := h
  exact ((IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv e).nonempty_homotopy

/-- There is a categorified projector on every number of strands, for both directions of the
differential. -/
theorem exists_isCategorifiedProjector (R : Type) [CommRing R] (hc : StepsByOne c) (n : ℕ) :
    ∃ P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c, IsCategorifiedProjector hc P := by
  rcases hc with rfl | rfl
  · obtain ⟨P, hP, -⟩ := exists_isCategorifiedProjector_cochain R n
    exact ⟨P, hP⟩
  · obtain ⟨P, hP, -⟩ := exists_isCategorifiedProjector_chain R n
    exact ⟨P, hP⟩

/-- **A complex killed by caps is contractible under turnbacks.** -/
theorem isContractibleUnderTurnbacks_of_caps {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} {hb : boundedAbove C}
    (hcap : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc (diagramComplex R c (Smoothing.ofDiagram (capDiagram n i h))) C
        (boundedAbove_diagramComplex R c _) hb)) :
    IsContractibleUnderTurnbacks hc C hb := by
  refine ⟨hcap, fun i h => ?_⟩
  obtain ⟨P, hP⟩ := exists_isCategorifiedProjector R hc n
  have hU := boundedAbove_diagramComplex R c (Smoothing.ofDiagram (cupDiagram n i h))
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_stack_of_cap hc hb hcap hP.boundedAbove hP.isZero_of_pos
    hP.exists_identity_zero
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_stackComplex (hc := hc)
    (hX := boundedAbove_stackComplex hc hP.boundedAbove hb) (hY := hU) hb hU ⟨e₁⟩
    ⟨HomotopyEquiv.refl _⟩
  obtain ⟨e₃⟩ := nonempty_stackComplex_assoc (hc := hc) hP.boundedAbove hb hU
  refine isContractibleComplex_of_homotopyEquiv ((HomotopyEquiv.ofIso e₃.symm).trans e₂)
    (isContractibleComplex_stackComplex_bot hc _ _ fun p y => ?_)
  exact isContractibleOn_stackBot_of_topArc hc hP.boundedAbove hP.cup_contractible _
    (exists_topArc_of_lt (by omega) _)

/-- **A complex killed by cups is contractible under turnbacks.** -/
theorem isContractibleUnderTurnbacks_of_cups {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} {hb : boundedAbove C}
    (hcup : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
      (stackComplex hc C (diagramComplex R c (Smoothing.ofDiagram (cupDiagram n i h)))
        hb (boundedAbove_diagramComplex R c _))) :
    IsContractibleUnderTurnbacks hc C hb := by
  refine ⟨fun i h => ?_, hcup⟩
  obtain ⟨P, hP⟩ := exists_isCategorifiedProjector R hc n
  have hU := boundedAbove_diagramComplex R c (Smoothing.ofDiagram (capDiagram n i h))
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_stack_of_cup hc hb hcup hP.boundedAbove hP.isZero_of_pos
    hP.exists_identity_zero
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_stackComplex (hc := hc) (hX := hU)
    (hY := boundedAbove_stackComplex hc hb hP.boundedAbove) hU hb ⟨HomotopyEquiv.refl _⟩ ⟨e₁⟩
  obtain ⟨e₃⟩ := nonempty_stackComplex_assoc (hc := hc) hU hb hP.boundedAbove
  refine isContractibleComplex_of_homotopyEquiv ((HomotopyEquiv.ofIso e₃).trans e₂)
    (isContractibleComplex_stackComplex_top hc _ _ fun p x => ?_)
  exact isContractibleOn_stackTop_of_bottomArc hc hP.boundedAbove hP.cap_contractible _
    (exists_bottomArc_of_lt (by omega) _)

end FurtherNotions
