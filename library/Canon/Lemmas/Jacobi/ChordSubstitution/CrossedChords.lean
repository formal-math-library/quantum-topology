import Canon.Lemmas.Jacobi.ChordSubstitutionStrut
import Canon.Lemmas.Jacobi.StateSumValues
import Canon.Lemmas.Jacobi.Wheeling.StrutSquare
import Canon.Lemmas.StatementNotions.Jacobi.StrutBubble

/-!
# Diagrams at two crossing chords

The weight system of the cross product on two crossing chords with diagrams in their places. The
state sum of the strut is `1` when its legs have one colour, that of the bubble is `-2`, and both
are zero otherwise. So the strut and the bubble, put in the place of two crossing chords, have in
degree three the weight `-24`: that of two diagrams, each with a bubble at one of the chords.

## Main statements

* `Jacobi.so3Closed_frameGluing_crossed`: the weight of two diagrams at two crossing chords.
* `Jacobi.so3Closed_substitutedChords_crossed_three`: the term of degree three that the strut and
  the bubble give on two crossing chords.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram StatementNotions.StrutBubble

/-- The state sum of the strut for the cross product. -/
theorem stateSum_epsilonInt_strut (c : SmallDiagram.strut.L → Fin 3) :
    SmallDiagram.strut.graph.stateSum epsilonInt c = if ∀ l l', c l = c l' then 1 else 0 := by
  rw [stateSum_eq_sum_comp epsilonInt SmallDiagram.strut.graph c
    (fun _ => (0 : Fin 1)) (fun _ => ⟨Sum.inr (0 : Fin 2), Subsingleton.elim _ _⟩) (by
      change ∀ x y : HalfEdge Empty (Fin 2), (0 : Fin 1) = 0 ↔
        y = x ∨ y = Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1) x
      decide)]
  simp only [sum_fin_succ_fun, sum_fin_zero_fun]
  revert c
  change ∀ c : Fin 2 → Fin 3, _
  decide

/-- The state sum of the bubble for the cross product. -/
theorem stateSum_epsilonInt_bubble (c : (wheelDiagram 2).L → Fin 3) :
    (wheelDiagram 2).graph.stateSum epsilonInt c = if ∀ l l', c l = c l' then -2 else 0 := by
  refine (stateSum_epsilonInt_wheelGraph_two_eq c).trans (if_congr ?_ rfl rfl)
  revert c
  change ∀ c : Fin 2 → Fin 3, c 0 = c 1 ↔ ∀ l l', c l = c l'
  decide

variable (k : Type*) [Field k] [CharZero k]

section

variable {D E : TangleDiagram Unit} (hD : Fintype.card D.L = 2) (hE : Fintype.card E.L = 2)

include hD hE in
/-- The legs of two diagrams with two legs each have four orders in which the diagrams take
turns. -/
theorem card_orders_crossed
    [DecidablePred fun β : (D.L ⊕ E.L) ≃ Fin (2 * 2) =>
      ∀ y, ∀ l ∈ ((D.colourLegs (0 : Colour 2)).stack (E.colourLegs 1)).legs y,
        (![0, 1, 0, 1] : Fin (2 * 2) → Fin 2) (β l) = y] :
    (Finset.univ.filter fun β : (D.L ⊕ E.L) ≃ Fin (2 * 2) =>
      ∀ y, ∀ l ∈ ((D.colourLegs (0 : Colour 2)).stack (E.colourLegs 1)).legs y,
        (![0, 1, 0, 1] : Fin (2 * 2) → Fin 2) (β l) = y).card = 4 := by
  classical
  have hfib : ∀ y : Fin 2, Fintype.card {l : D.L ⊕ E.L //
      Sum.elim (fun _ => 0) (fun _ => 1) l = y} = 2 := fun y => by
    rw [Fintype.card_congr (Equiv.subtypeSum), Fintype.card_sum]
    fin_cases y <;> simp [hD, hE]
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight
    (q := fun β : (D.L ⊕ E.L) ≃ Fin (2 * 2) =>
      ∀ l, (![0, 1, 0, 1] : Fin (2 * 2) → Fin 2) (β l) = Sum.elim (fun _ => 0) (fun _ => 1) l)
    fun β => ?_), Fintype.card_equiv_comp_eq _ _ fun y => (hfib y).trans ?_]
  · simp [hfib]
  · revert y
    decide
  · refine ⟨fun hβ l => ?_, fun h y l hl => (h l).trans ?_⟩
    · rcases l with l | l
      · exact hβ 0 _ (List.mem_append_left _ (List.mem_map_of_mem (D.mem_legs_unit l)))
      · exact hβ 1 _ (List.mem_append_right _ (List.mem_map_of_mem (E.mem_legs_unit l)))
    · have hy : ∀ {i : Colour 2} {D : TangleDiagram Unit} {l : D.L},
          l ∈ (D.colourLegs i).legs y → i = y := fun {i D l} hl => by
        by_contra hne
        exact List.not_mem_nil ((congrArg (l ∈ ·) (if_neg (Ne.symm hne))).mp hl)
      rcases List.mem_append.mp hl with hl | hl <;> obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl <;>
        exact hy hl'

variable {a b : ℤ}
  (ha : ∀ c, D.graph.stateSum epsilonInt c = if ∀ l l', c l = c l' then a else 0)
  (hb : ∀ c, E.graph.stateSum epsilonInt c = if ∀ l l', c l = c l' then b else 0)

include ha hb in
/-- The integral state sum of two diagrams whose legs take turns on the circle. -/
theorem so3Sum_crossed [Nonempty D.L] [Nonempty E.L] (β : (D.L ⊕ E.L) ≃ Fin (2 * 2))
    (hβ : ∀ y, ∀ l ∈ ((D.colourLegs (0 : Colour 2)).stack (E.colourLegs 1)).legs y,
      (![0, 1, 0, 1] : Fin (2 * 2) → Fin 2) (β l) = y) :
    (((D.colourLegs (0 : Colour 2)).stack (E.colourLegs 1)).forgetColours.setLegs ()
      (List.ofFn β.symm)).so3Sum (fun _ => so3Loop ℤ) = 6 * (a * b) := by
  have hp : ∀ (x y : Fin 3) (p : Fin (2 * 2)),
      Sum.elim (fun _ : D.L => x) (fun _ : E.L => y) (β.symm p) = ![x, y, x, y] p := fun x y p => by
    rcases hq : β.symm p with q | q
    · have h := (congrArg _ (β.symm_apply_eq.mp hq)).trans
        (hβ 0 (Sum.inl q) (List.mem_append_left _ (List.mem_map_of_mem (D.mem_legs_unit q))))
      fin_cases p <;> simp_all
    · have h := (congrArg _ (β.symm_apply_eq.mp hq)).trans
        (hβ 1 (Sum.inr q) (List.mem_append_right _ (List.mem_map_of_mem (E.mem_legs_unit q))))
      fin_cases p <;> simp_all
  have he : epsilon ℤ = epsilonInt := by funext a b d; exact Int.cast_id
  have hsum : (((D.colourLegs (0 : Colour 2)).stack (E.colourLegs 1)).forgetColours.setLegs ()
      (List.ofFn β.symm)).so3Sum (fun _ => so3Loop ℤ) =
      ∑ c : D.L ⊕ E.L → Fin 3, (D.graph.sum E.graph).stateSum epsilonInt c *
        so3Loop ℤ (List.ofFn fun p => c (β.symm p)) := by
    rw [← he]
    refine Finset.sum_congr rfl fun c _ => congrArg _ ((Fintype.prod_unique _).trans ?_)
    exact congrArg (so3Loop ℤ) ((congrArg (List.map c) (setLegs_legs_self _
      (((D.colourLegs (0 : Colour 2)).stack (E.colourLegs 1)).forgetColours.ofFn_symm_perm_legs
        β))).trans List.map_ofFn)
  rw [hsum]
  obtain ⟨l⟩ := ‹Nonempty D.L›
  obtain ⟨m⟩ := ‹Nonempty E.L›
  refine (Fintype.sum_of_injective
    (fun xy : Fin 3 × Fin 3 => Sum.elim (fun _ : D.L => xy.1) fun _ : E.L => xy.2)
    (fun xy xy' h => Prod.ext (congrFun h (Sum.inl l)) (congrFun h (Sum.inr m)))
    (fun xy => a * b * so3Loop ℤ [xy.1, xy.2, xy.1, xy.2]) _
    (fun c hc => mul_eq_zero_of_left ?_ _) fun xy => ?_).symm.trans ?_
  · rw [← Sum.elim_comp_inl_inr c, Diagram.stateSum_sum, ha, hb, ite_zero_mul_ite_zero,
      if_neg fun h => hc
        ⟨(c (Sum.inl l), c (Sum.inr m)), funext fun z => z.casesOn (h.1 l) (h.2 m)⟩]
  · rw [Diagram.stateSum_sum, ha, hb, if_pos fun _ _ => rfl, if_pos fun _ _ => rfl]
    simp only [hp]
    rfl
  · rw [← Finset.mul_sum, mul_comm]
    refine congrArg (· * (a * b)) ?_
    decide

include hD hE ha hb in
/-- **Two diagrams at two crossing chords** have the weight `24 a b` for the cross product, when
their state sums are `a` and `b` for two legs of one colour and zero otherwise. -/
theorem so3Closed_frameGluing_crossed :
    so3Closed k (frameGluing k (n := 2) ![0, 1, 0, 1]
      (atChord k 0 (of k _ D) * atChord k 1 (of k _ E))) = 24 * (a * b) := by
  classical
  have : Nonempty D.L := Fintype.card_pos_iff.mp (hD ▸ Nat.zero_lt_two)
  have : Nonempty E.L := Fintype.card_pos_iff.mp (hE ▸ Nat.zero_lt_two)
  have hat : ∀ (i : Colour 2) (D : TangleDiagram Unit),
      atChord k i (of k _ D) = of k (colourKinds 2) (D.colourLegs i) := fun i D =>
    lift_of _ _ _ _ _ _ _
  rw [hat, hat, colouredOpenAlgebra.of_mul_of]
  refine (congrArg (so3Closed k) (frameGluing_of k _ _
    ((Fintype.card_sum (α := D.L) (β := E.L)).trans (by rw [hD, hE])))).trans ?_
  rw [map_sum]
  refine (Finset.sum_eq_card_nsmul fun β hβ => (so3Closed_of_intCast k _).trans
    (congrArg Int.cast (so3Sum_crossed ha hb β (Finset.mem_filter.mp hβ).2))).trans ?_
  refine (congrArg (· • _) (card_orders_crossed hD hE)).trans ?_
  push_cast
  ring

end

/-- **A bubble at one of two crossing chords**: the term of degree three that the strut and the
bubble give in the place of two crossing chords has the weight `-24` for the cross product. -/
theorem so3Closed_substitutedChords_crossed_three :
    so3Closed k (substitutedChords k (strutBubble k) (n := 2) ![0, 1, 0, 1] 3) = -24 := by
  have h₁ := so3Closed_frameGluing_crossed k (D := SmallDiagram.strut) (E := wheelDiagram 2)
    rfl rfl stateSum_epsilonInt_strut stateSum_epsilonInt_bubble
  have h₂ := so3Closed_frameGluing_crossed k (D := wheelDiagram 2) (E := SmallDiagram.strut)
    rfl rfl stateSum_epsilonInt_bubble stateSum_epsilonInt_strut
  simp only [substitutedChords, Finset.Nat.antidiagonalTuple_two, Finset.sum_map,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, component_strutBubble]
  norm_num [List.ofFn_succ, wheel, h₁, h₂]

end Jacobi

end
