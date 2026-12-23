/-
Colourings along arcs and round trips at a crossing of strands of colour one.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelMatrices
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWalkLocal

/-!
# Round trips at a crossing

An arc carries the pigments that leave its crossing to the crossing where it comes in, and a
change by one pigment is known from either end at a piece of thickness one that it removes or
makes.  At a crossing of strands of colour one the square weight of the membrane of a step is the
difference of the pigments of the two strands, so up and down again squares to the square of
that difference.

* `GlFoam.DrawnDiagram.IsPigmentChange.eq_of_one_zero`: changes with one target.
* `GlFoam.DrawnDiagram.IsPieceColouring.entryPiece_arcEnd`: the pigments along an arc.
* `GlFoam.DrawnDiagram.squareWeight_membrane`: the square weight of a step.
* `GlFoam.DrawnDiagram.roundTrip_membrane_sq`: up and down again.
-/

namespace GlFoam

open Triangulation

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {r r' : D.State} {g g' : D.Piece → ℕ} {a b : Fin N}
  {κ κ' κ'' : D.Piece → Finset (Fin N)}

/-- The pigment of a change is there where the thickness falls. -/
theorem IsPigmentChange.mem_of_pred (h : D.IsPigmentChange a g g' κ κ') {x : D.Piece}
    (hx : g x = g' x + 1) : a ∈ κ x :=
  (h.symm.of_succ hx).2 ▸ Finset.mem_insert_self a _

/-- Two changes of one colouring along one change of thicknesses agree, if a piece of thickness
one vanishes. -/
theorem IsPigmentChange.eq_of_one_zero (hκ : D.IsPieceColouring g κ)
    (h : D.IsPigmentChange a g g' κ κ') (h' : D.IsPigmentChange b g g' κ κ'') {x : D.Piece}
    (hx : g x = 1) (hx' : g' x = 0) : κ' = κ'' := by
  obtain rfl : a = b := Finset.card_le_one.1 ((hκ.card x).trans hx).le a
    (h.mem_of_pred (by omega)) b (h'.mem_of_pred (by omega))
  exact h.unique h'

/-- The pieces that carry a pigment in a colouring form a thinning. -/
theorem IsPieceColouring.isThinning_indicator (hκ : D.IsPieceColouring g κ)
    (hg : D.IsThinning r g) (i : Fin N) :
    D.IsThinning r fun x => if i ∈ κ x then 1 else 0 := by
  refine ⟨fun x hx => by simp [hκ.eq_empty (hg.vanish x hx)], fun p => ?_⟩
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hκ.flow p i

/-- The pigments at the two ends of an arc are the same. -/
theorem IsPieceColouring.entryPiece_arcEnd (hκ : D.IsPieceColouring g κ)
    (hg : D.IsThinning r g) (x : Fin D.numCrossings × Bool) :
    κ (D.entryPiece (D.arcEnd x)) = κ (D.exitPiece x) := by
  have hin : ∀ d, D.IsValidPiece (.inr d) := fun _ _ e => nomatch e
  have htail : D.pieceTail (D.entryPiece (D.arcEnd x)) =
      D.head (D.succEdge^[D.arcLength x] (D.strand x)) := by
    rw [(entryPiece_ends _).1, D.strand_arcEnd, Function.iterate_succ_apply', D.tail_succEdge]
  ext i
  have hi := hκ.isThinning_indicator hg i
  suffices h : (if i ∈ κ (D.exitPiece x) then 1 else 0) =
      if i ∈ κ (D.entryPiece (D.arcEnd x)) then 1 else 0 by
    split_ifs at h <;> simp_all
  rcases hn : D.arcLength x with _ | m
  · rw [hn] at htail
    exact hi.eq_of_passed (hin _) (hin _) (entryPiece_ends x).2 htail
  · rw [hn] at htail
    have hz : (.inl (D.succEdge^[m + 1] (D.strand x)) : D.Piece) ∈
        D.plainRun (D.strand x) (D.arcLength x) :=
      List.mem_map.2 ⟨m, List.mem_range.2 (by omega), rfl⟩
    have hplain := D.isPlain_iterate (x := x) (k := m) (by omega)
    exact (hi.eq_of_mem_plainRun hz).symm.trans (hi.eq_of_passed
      (fun f hf => Sum.inl_injective hf ▸ hplain) (hin _) rfl htail)

variable {c : Fin D.numCrossings} {P Q : Fin 4 → ℝ × ℝ}

open Classical in
/-- **The square weight of a step** at a crossing of strands of colour one is the difference of
their pigments. -/
theorem squareWeight_membrane (hD : D.IsUncoloured)
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hc : (r c : ℕ) = 0 ∧ (r' c : ℕ) = 1 ∨ (r c : ℕ) = 1 ∧ (r' c : ℕ) = 0)
    (cW : Colouring N (membraneFoam hs)) {p q : Fin N} (hpq : p ≠ q)
    (hp : D.pieceColour r ((FoamBetween.membrane hs).bottomPigments cW) (.inr (c, 1)) = {p})
    (hq : D.pieceColour r ((FoamBetween.membrane hs).bottomPigments cW) (.inr (c, 0)) = {q}) :
    cW.squareWeight = algebraMap (MvPolynomial (Fin N) ℤ) _
      (MvPolynomial.X (min p q) - MvPolynomial.X (max p q)) := by
  set γ := (FoamBetween.membrane hs).bottomPigments cW
  have hγ : (D.resolution r).IsColouring γ :=
    (FoamBetween.membrane hs).isColouring_bottomPigments cW
  obtain ⟨a, ha⟩ := exists_membranePigment hs cW
  have hst : D.IsPigmentChange a (D.pieceThickness r) (D.pieceThickness r')
      (D.pieceColour r γ) (D.pieceColour r' ((FoamBetween.membrane hs).topPigments cW)) :=
    D.isColourStep_of_membrane cW ha
  have hκ : D.IsPieceColouring (D.pieceThickness r) (D.pieceColour r γ) := by
    rw [← webColour_pieceThickness]
    exact (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 hγ
  -- the pigments on the square, and that of the membrane
  obtain ⟨h2, h3, h4, h5, rfl⟩ : (∀ i, i ∈ D.pieceColour r γ (.inr (c, 2)) ↔
        i = q ∨ (r c : ℕ) = 1 ∧ i = p) ∧
      (∀ i, i ∈ D.pieceColour r γ (.inr (c, 3)) ↔ (r c : ℕ) = 0 ∧ i = p) ∧
      (∀ i, i ∈ D.pieceColour r γ (.inr (c, 4)) ↔ (r c : ℕ) = 1 ∧ i = p) ∧
      (a ∈ D.pieceColour r γ (.inr (c, 5)) ↔ (r c : ℕ) = 1) ∧ a = p := by
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨-, -, e2, e3⟩ := hκ.straight (c := c) (by simp [pieceThickness_smooth hD h])
        (by simp [pieceThickness_smooth hD h])
      have e4 := hκ.eq_empty (x := .inr (c, 4)) (by simp [pieceThickness_smooth hD h])
      have e5 := hκ.eq_empty (x := .inr (c, 5)) (by simp [pieceThickness_smooth hD h])
      have ha3 := hst.mem_of_pred (x := .inr (c, 3))
        (by simp [pieceThickness_smooth hD h, pieceThickness_crossing hD h'])
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩ <;>
        simp_all
    · obtain ⟨-, -, e4, e5, e2, -⟩ := hκ.disjoint (c := c)
        (by simp [pieceThickness_crossing hD h])
      have e3 := hκ.eq_empty (x := .inr (c, 3)) (by simp [pieceThickness_crossing hD h])
      have ha5 := hst.mem_of_pred (x := .inr (c, 5))
        (by simp [pieceThickness_smooth hD h', pieceThickness_crossing hD h])
      have ha4 := hst.mem_of_pred (x := .inr (c, 4))
        (by simp [pieceThickness_smooth hD h', pieceThickness_crossing hD h])
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩ <;>
        simp_all
  have hself : ∀ j, j ≠ a →
      eulerChar (membraneVertex (D.resolution r) (D.resolution r') P) (cW.bichrome a j) =
        if j = q then -1 else 0 := by
    intro j hj
    rw [D.eulerChar_bichrome_ladder hs hP cW hj ha ⟨decide ((r c : ℕ) = 1), fun l hl => ?_⟩]
    · have hj5 : j ∉ D.pieceColour r γ (.inr (c, 5)) := fun hj5 => hj (Finset.card_le_one.1
        (show (D.pieceColour r γ (.inr (c, 5))).card ≤ 1 by
          rw [hκ.card]
          rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;>
            simp [pieceThickness_smooth hD, pieceThickness_crossing hD, h]) j hj5 a (by
          rcases hc with ⟨h, -⟩ | ⟨h, -⟩
          · simp [hκ.eq_empty (x := .inr (c, 5)) (by simp [pieceThickness_smooth hD h])] at hj5
          · exact h5.2 h))
      simp [Fin.sum_univ_eight, γ, h2, h3, h4, hj, hj5]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [γ, h2, h3, h4, h5, h, hpq]
  have hother : ∀ i j, (i = a ↔ j = a) →
      eulerChar (membraneVertex (D.resolution r) (D.resolution r') P) (cW.bichrome i j) = 0 := by
    intro i j hij
    have hsame : (D.resolution r').bichromePairs ((FoamBetween.membrane hs).topPigments cW) i j =
        (D.resolution r).bichromePairs γ i j :=
      PlaneWeb.bichromePairs_eq fun u v => by
        rw [pigmentFlow_membrane hs cW, pigmentFlow_membrane hs cW, ha]
        simp [hij, γ]
    rw [eulerChar_bichrome_membrane hs cW ha, if_neg (not_not.2 hij), if_neg (not_not.2 hij),
      hsame, Finset.union_empty, Finset.union_self, PlaneWeb.pairEuler_bichromePairs hγ, zero_add]
  have hval : ∀ i j, i < j → eulerChar (membraneFoam hs).vertex (cW.bichrome i j) =
      if (i, j) = (min a q, max a q) then -1 else 0 := by
    intro i j hij
    change eulerChar (membraneVertex (D.resolution r) (D.resolution r') P) (cW.bichrome i j) = _
    by_cases hi : i = a
    · subst hi
      rw [hself j hij.ne']
      refine if_congr ?_ rfl rfl
      rw [Prod.mk.injEq]
      constructor
      · rintro rfl
        exact ⟨(min_eq_left hij.le).symm, (max_eq_right hij.le).symm⟩
      · rintro ⟨e₁, e₂⟩
        rw [e₂, max_eq_right (e₁.le.trans (min_le_right _ _))]
    by_cases hj : j = a
    · subst hj
      rw [Colouring.bichrome_comm, hself i hi]
      refine if_congr ?_ rfl rfl
      rw [Prod.mk.injEq]
      constructor
      · rintro rfl
        exact ⟨(min_eq_right hij.le).symm, (max_eq_left hij.le).symm⟩
      · rintro ⟨e₁, e₂⟩
        rw [e₁, min_eq_right ((le_max_right _ _).trans e₂.ge)]
    · rw [hother i j (iff_of_false hi hj), if_neg]
      rintro ⟨⟩
      rcases le_total a q with h | h
      · exact hi (min_eq_left h)
      · exact hj (max_eq_left h)
  have hlt : min a q < max a q := min_lt_max.2 hpq
  rw [Colouring.squareWeight]
  refine (Finset.prod_eq_single (min a q, max a q) (fun x hx hne => ?_) fun h =>
    absurd ((Finset.mem_filter (p := fun x : Fin N × Fin N => x.1 < x.2)).2
      ⟨Finset.mem_univ _, hlt⟩) h).trans ?_
  · rw [hval x.1 x.2 (Finset.mem_filter.1 hx).2, if_neg hne, neg_zero, zpow_zero]
  · rw [hval _ _ hlt, if_pos rfl, neg_neg, zpow_one]

open Classical in
/-- **Up and down again** at a crossing of strands of colour one squares to the square of the
difference of their pigments. -/
theorem roundTrip_membrane_sq (hD : D.IsUncoloured)
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hs' : IsSquareStep (D.resolution r') (D.resolution r) Q)
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hQ : Q = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      Q = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hc : (r c : ℕ) = 0) (hc' : (r' c : ℕ) = 1)
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (D.resolution r').numEdges → Finset (Fin N)}
    (h₁ : SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab γ γ' ≠ 0)
    (h₂ : SlabFoam.colourMatrix N (FoamBetween.membrane hs').toSlab γ' γ ≠ 0)
    {p q : Fin N} (hp : D.pieceColour r γ (.inr (c, 1)) = {p})
    (hq : D.pieceColour r γ (.inr (c, 0)) = {q}) :
    (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab γ γ' *
        SlabFoam.colourMatrix N (FoamBetween.membrane hs').toSlab γ' γ) ^ 2 =
      algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X p - MvPolynomial.X q) ^ 2 := by
  have hr := D.isThinning_pieceThickness r
  have hr' := D.isThinning_pieceThickness r'
  have hW := isPieceStep_membrane (N := N) hs (x := .inr (c, 4))
    (by simp [pieceThickness_smooth hD hc, pieceThickness_crossing hD hc'])
  have hW' := isPieceStep_membrane (N := N) hs' (x := .inr (c, 4))
    (by simp [pieceThickness_smooth hD hc, pieceThickness_crossing hD hc'])
  obtain ⟨hγ, hγ', a, ha⟩ := hW.exists_of_ne_zero h₁
  obtain ⟨-, -, a', ha'⟩ := hW'.exists_of_ne_zero h₂
  obtain ⟨y, hb, ht⟩ := hW.exists_colouring γ γ' hγ hγ' a ha
  obtain ⟨y', hb', ht'⟩ := hW'.exists_colouring γ' γ hγ' hγ a' ha'
  erw [webColour_pieceThickness, webColour_pieceThickness] at ha
  have e1 : D.pieceColour r' γ' (.inr (c, 1)) = {p} := by
    rw [← hp]
    exact ha.eq_of_eq (by simp [pieceThickness_smooth hD hc, pieceThickness_crossing hD hc'])
  have e0 : D.pieceColour r' γ' (.inr (c, 0)) = {q} := by
    rw [← hq]
    exact ha.eq_of_eq (by simp [pieceThickness_smooth hD hc, pieceThickness_crossing hD hc'])
  have hpq : p ≠ q := by
    have hκ : D.IsPieceColouring (D.pieceThickness r') (D.pieceColour r' γ') := by
      rw [← webColour_pieceThickness]
      exact (isPieceColouring_webColour_iff hr').2 hγ'
    have hd := (hκ.disjoint (c := c) (by simp [pieceThickness_crossing hD hc'])).1
    rw [e0, e1, Finset.disjoint_singleton] at hd
    exact hd.symm
  have k := SlabFoam.transferWeight_sq _ y (hb ▸ hr.isFillable γ hγ)
    (ht ▸ hr'.isFillable γ' hγ')
  have k' := SlabFoam.transferWeight_sq _ y' (hb' ▸ hr'.isFillable γ' hγ')
    (ht' ▸ hr.isFillable γ hγ)
  have m₁ := squareWeight_membrane hD hs hP (.inl ⟨hc, hc'⟩) y hpq
    (by rw [← hb] at hp; exact hp) (by rw [← hb] at hq; exact hq)
  have m₂ := squareWeight_membrane hD hs' hQ (.inr ⟨hc', hc⟩) y' hpq
    (by rw [← hb'] at e1; exact e1) (by rw [← hb'] at e0; exact e0)
  rw [← hW.colourMatrix_eq y, hb, ht] at k
  rw [← hW'.colourMatrix_eq y', hb', ht'] at k'
  erw [m₁] at k
  erw [m₂] at k'
  have hw := (FoamBetween.webSquare_ne_zero_iff γ).2 (hr.isFillable γ hγ)
  have hw' := (FoamBetween.webSquare_ne_zero_iff γ').2 (hr'.isFillable γ' hγ')
  have hsq : algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
      (MvPolynomial.X (min p q) - MvPolynomial.X (max p q)) ^ 2 =
      algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X p - MvPolynomial.X q) ^ 2 := by
    rw [← map_pow, ← map_pow]
    congr 1
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      ring
  have key : ∀ A B t w w' : FractionRing (MvPolynomial (Fin N) ℤ), A ^ 2 * w = t * w' →
      B ^ 2 * w' = t * w → w ≠ 0 → w' ≠ 0 → (A * B) ^ 2 = t ^ 2 :=
    fun A B t w w' k k' hw hw' =>
    mul_right_cancel₀ hw (mul_right_cancel₀ hw'
      (by linear_combination (B ^ 2 * w') * k + (t * w') * k'))
  exact (key _ _ _ _ _ k k' hw hw').trans hsq

end DrawnDiagram

end GlFoam
