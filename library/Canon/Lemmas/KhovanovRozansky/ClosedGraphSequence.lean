import Canon.Lemmas.KhovanovRozansky.ClosedGraphKoszul
import Canon.Lemmas.KhovanovRozansky.TwoValues
import Canon.Lemmas.RingTheory.MvPolynomial.LinearSquareSequence
import Canon.Lemmas.MatrixFactorization.KoszulRegular

/-!
# The regular sequence of a closed graph for `n = 2`

Let `Γ` be a closed marked graph.  Deleting its wide edges leaves circles, and on each circle we
choose one piece of the graph, the closing piece of the circle.  For `n = 2` we choose from the
Koszul pairs of the pieces the quadric `u₁`, or `π`, at the closing pieces, the linear form at
the other pieces, and the linear form `u₂ = -3 (x₃ + x₄)` at every wide edge.  Modulo the linear
forms every variable is, up to a sign, the variable at one mark of its circle, and the quadric of
a closing piece is three times the square of that variable.  So the chosen elements form, in a
suitable order, a regular sequence, and the quotient of the polynomial ring by their ideal has
dimension `2 ^ k` over `ℚ`, where `k` is the number of circles.

## Main statements

* `KhovanovRozansky.ClosedGraph.exists_perm_isWeaklyRegular_closingPairs`: the regular sequence.
* `KhovanovRozansky.ClosedGraph.finrank_quotient_closingPairs`: the dimension of the quotient.
* `KhovanovRozansky.ClosedGraph.flagParity_closingPairs`: the parity of the summand selected by
  the flags is that of the number of wide edges plus the number of circles.
-/

open MvPolynomial MatrixFactorization RingTheory.Sequence

namespace KhovanovRozansky

section lists

variable {α γ : Type*}

/-- Splitting the values of a function into two parts splits its `flatMap`, up to the order. -/
theorem perm_flatMap_append (l : List α) (F G H : α → List γ)
    (h : ∀ x ∈ l, (F x).Perm (G x ++ H x)) :
    (l.flatMap F).Perm (l.flatMap G ++ l.flatMap H) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons]
    refine ((h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))).trans
      ?_
    rw [List.append_assoc, List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _

/-- If a sum over a list without repetition lies in a subgroup, and so do all its terms but
one, then this term lies in the subgroup as well. -/
theorem mem_of_sum_map_mem {A : Type*} [AddCommGroup A] (S : AddSubgroup A) (l : List α)
    (hl : l.Nodup) {x₀ : α} (hx₀ : x₀ ∈ l) (f : α → A) (hf : ∀ x ∈ l, x ≠ x₀ → f x ∈ S)
    (hs : (l.map f).sum ∈ S) : f x₀ ∈ S := by
  induction l with
  | nil => exact absurd hx₀ List.not_mem_nil
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons] at hs
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.1 hx₀ with rfl | hx
    · have h0 : (l.map f).sum ∈ S := by
        refine list_sum_mem fun y hy => ?_
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact hf z (List.mem_cons_of_mem _ hz) fun e => hl.1 (e ▸ hz)
      exact (S.add_mem_cancel_right h0).1 hs
    · have hx' : f x ∈ S := hf x List.mem_cons_self fun e => hl.1 (e ▸ hx)
      exact ih hl.2 hx (fun y hy => hf y (List.mem_cons_of_mem _ hy))
        ((S.add_mem_cancel_left hx').1 hs)

/-- A type all of whose elements occur in a list without repetition has as many elements as
the list. -/
theorem natCard_eq_length_of_nodup (l : List α) (hl : l.Nodup) (hm : ∀ a, a ∈ l) :
    Nat.card α = l.length := by
  classical
  let _ : Fintype α := ⟨⟨l, hl⟩, hm⟩
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The sum of the differences of two functions over a list. -/
theorem sum_map_sub' {A : Type*} [AddCommGroup A] (l : List α) (f g : α → A) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, sub_add_sub_comm]

/-- Counting the elements of a list with a property by a sum. -/
theorem sum_map_ite_one_zero (l : List α) (p : α → Bool) :
    (l.map fun x => if p x = true then 1 else 0).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih, add_comm]

/-- Counting the elements of a list without a property by a sum. -/
theorem sum_map_ite_zero_one (l : List α) (p : α → Bool) :
    (l.map fun x => if p x = true then 0 else 1).sum + (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : p x <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, h,
      List.length_cons, if_true, if_false, Bool.false_eq_true] <;> omega

/-- Counting the elements of a list with a property by a sum of integers `-1`. -/
theorem sum_map_ite_neg_one_zero (l : List α) (p : α → Bool) :
    (l.map fun x => if p x = true then (-1 : ℤ) else 0).sum = -((l.filter p).length : ℤ) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : p x <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, h, ih,
      List.length_cons, if_true, if_false, Bool.false_eq_true, Nat.cast_add, Nat.cast_one] <;> ring

end lists

variable {M : Type}

/-- The first marks on the first thin edges that leave the wide edges form a sublist of the
marks at which the pieces end. -/
theorem map_sublist_flatMap_head (l : List (Fin 4 → M)) :
    (l.map fun t => t 0).Sublist (l.flatMap fun t => [t 0, t 1]) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons t l ih => exact (ih.cons _).cons_cons _

/-- The sum of a function over the marks at which the pieces end. -/
theorem sum_map_headMarks {A : Type*} [AddCommMonoid A] (wide : List (Fin 4 → M))
    (arcs : List (M × M)) (φ : M → A) :
    ((headMarks wide arcs).map φ).sum
      = (wide.map fun t => φ (t 0) + φ (t 1)).sum + (arcs.map fun a => φ a.1).sum := by
  induction wide with
  | nil =>
    simp only [headMarks, List.flatMap_nil, List.nil_append, List.map_map, List.map_nil,
      List.sum_nil, zero_add]
    rfl
  | cons t wide ih =>
    simp only [headMarks, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons, List.map_append, List.sum_append, List.map_map] at ih ⊢
    rw [ih, add_assoc, add_assoc]

/-- The sum of a function over the marks at which the pieces start. -/
theorem sum_map_tailMarks {A : Type*} [AddCommMonoid A] (wide : List (Fin 4 → M))
    (arcs : List (M × M)) (φ : M → A) :
    ((tailMarks wide arcs).map φ).sum
      = (wide.map fun t => φ (t 3) + φ (t 2)).sum + (arcs.map fun a => φ a.2).sum := by
  induction wide with
  | nil =>
    simp only [tailMarks, List.flatMap_nil, List.nil_append, List.map_map, List.map_nil,
      List.sum_nil, zero_add]
    rfl
  | cons t wide ih =>
    simp only [tailMarks, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons, List.map_append, List.sum_append, List.map_map] at ih ⊢
    rw [ih, add_assoc, add_assoc]

/-- The number of marks at which the pieces end. -/
theorem length_headMarks (wide : List (Fin 4 → M)) (arcs : List (M × M)) :
    (headMarks wide arcs).length = 2 * wide.length + arcs.length := by
  induction wide with
  | nil => simp [headMarks]
  | cons t wide ih =>
    simp only [headMarks, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
      List.length_append, List.length_map] at ih ⊢
    omega

/-- The number of Koszul pairs of a list of wide edges and a list of arcs. -/
theorem length_koszulPairs (n : ℕ) (wide : List (Fin 4 → M)) (arcs : List (M × M))
    (fA fB : (Fin 4 → M) → Bool) (fa : M × M → Bool) :
    (koszulPairs n wide arcs fA fB fa).length = 2 * wide.length + arcs.length := by
  induction wide with
  | nil => simp [koszulPairs]
  | cons t wide ih =>
    simp only [koszulPairs, List.flatMap_cons, List.cons_append, List.nil_append,
      List.length_cons, List.length_append, List.length_map] at ih ⊢
    omega

namespace ClosedGraph

/-- A closed graph has finitely many marks. -/
theorem finite (Γ : ClosedGraph M) : Finite M :=
  Finite.of_surjective (fun i : Fin (headMarks Γ.wide Γ.arcs).length =>
    (headMarks Γ.wide Γ.arcs).get i) fun m => List.mem_iff_get.1 (Γ.mem_headMarks m)

variable (Γ : ClosedGraph M)

/-- The number of marks of a closed graph: two for each wide edge and one for each arc. -/
theorem natCard_eq_two_mul_add : Nat.card M = 2 * Γ.wide.length + Γ.arcs.length :=
  (natCard_eq_length_of_nodup _ Γ.nodup_headMarks Γ.mem_headMarks).trans (length_headMarks _ _)

/-- The pieces of a closed graph that carry marks: its wide edges, then its arcs. -/
def markedPieces : List ((Fin 4 → M) ⊕ (M × M)) :=
  Γ.wide.map Sum.inl ++ Γ.arcs.map Sum.inr

/-- The mark at which a piece ends: the mark `x₁` of a wide edge, the end of an arc. -/
def pieceHead : (Fin 4 → M) ⊕ (M × M) → M :=
  Sum.elim (fun t => t 0) Prod.fst

/-- A wide edge of the graph is one of its pieces. -/
theorem inl_mem_markedPieces {t : Fin 4 → M} : Sum.inl t ∈ Γ.markedPieces ↔ t ∈ Γ.wide := by
  simp [markedPieces]

/-- An arc of the graph is one of its pieces. -/
theorem inr_mem_markedPieces {a : M × M} : Sum.inr a ∈ Γ.markedPieces ↔ a ∈ Γ.arcs := by
  simp [markedPieces]

/-- The pieces of a closed graph are pairwise different: they end at different marks. -/
theorem nodup_markedPieces : Γ.markedPieces.Nodup := by
  refine List.Nodup.of_map pieceHead ?_
  have hs : (Γ.markedPieces.map pieceHead).Sublist (headMarks Γ.wide Γ.arcs) := by
    unfold markedPieces headMarks
    rw [List.map_append, List.map_map, List.map_map]
    exact (map_sublist_flatMap_head Γ.wide).append (List.Sublist.refl _)
  exact hs.nodup Γ.nodup_headMarks

/-- The circle through a mark when the wide edges are deleted. -/
def circleOf (m : M) : Quot Γ.Joined :=
  Quot.mk _ m

/-- The two thin edges that leave a wide edge lie on one circle. -/
theorem circleOf_top {t : Fin 4 → M} (ht : t ∈ Γ.wide) : Γ.circleOf (t 0) = Γ.circleOf (t 1) :=
  Quot.sound (Or.inr ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩)

/-- The two thin edges that enter a wide edge lie on one circle. -/
theorem circleOf_bot {t : Fin 4 → M} (ht : t ∈ Γ.wide) : Γ.circleOf (t 2) = Γ.circleOf (t 3) :=
  Quot.sound (Or.inr ⟨t, ht, Or.inr ⟨rfl, rfl⟩⟩)

/-- The two ends of an arc lie on one circle. -/
theorem circleOf_arc {a : M × M} (ha : a ∈ Γ.arcs) : Γ.circleOf a.1 = Γ.circleOf a.2 :=
  (Quot.sound (show Γ.Joined a.2 a.1 from Or.inl ha)).symm

/-- On every circle a piece ends. -/
theorem exists_mem_markedPieces (c : Quot Γ.Joined) :
    ∃ p ∈ Γ.markedPieces, Γ.circleOf (pieceHead p) = c := by
  obtain ⟨m, rfl⟩ := Quot.exists_rep c
  have hm := Γ.mem_headMarks m
  unfold headMarks at hm
  rcases List.mem_append.1 hm with h | h
  · obtain ⟨t, ht, hmt⟩ := List.mem_flatMap.1 h
    refine ⟨Sum.inl t, Γ.inl_mem_markedPieces.2 ht, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmt
    rcases hmt with rfl | rfl
    · rfl
    · exact Γ.circleOf_top ht
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact ⟨Sum.inr a, Γ.inr_mem_markedPieces.2 ha, rfl⟩

/-- The closing piece of a circle: a chosen piece that ends on the circle. -/
noncomputable def closingPiece (c : Quot Γ.Joined) : (Fin 4 → M) ⊕ (M × M) :=
  Classical.choose (Γ.exists_mem_markedPieces c)

/-- The closing piece of a circle is a piece of the graph. -/
theorem closingPiece_mem (c : Quot Γ.Joined) : Γ.closingPiece c ∈ Γ.markedPieces :=
  (Classical.choose_spec (Γ.exists_mem_markedPieces c)).1

/-- The closing piece of a circle ends on it. -/
theorem circleOf_closingPiece (c : Quot Γ.Joined) :
    Γ.circleOf (pieceHead (Γ.closingPiece c)) = c :=
  (Classical.choose_spec (Γ.exists_mem_markedPieces c)).2

open Classical in
/-- Whether a piece is the closing piece of the circle on which it ends. -/
noncomputable def isClosing (p : (Fin 4 → M) ⊕ (M × M)) : Bool :=
  decide (p = Γ.closingPiece (Γ.circleOf (pieceHead p)))

open Classical in
/-- The closing piece of a circle is closing. -/
theorem isClosing_closingPiece (c : Quot Γ.Joined) : Γ.isClosing (Γ.closingPiece c) = true := by
  unfold isClosing
  rw [Γ.circleOf_closingPiece c]
  exact decide_eq_true rfl

open Classical in
/-- A closing piece is the closing piece of the circle on which it ends. -/
theorem eq_closingPiece_of_isClosing {p : (Fin 4 → M) ⊕ (M × M)} (h : Γ.isClosing p = true) :
    p = Γ.closingPiece (Γ.circleOf (pieceHead p)) :=
  of_decide_eq_true h

/-- The Koszul pairs of a closed graph for `n = 2`, with the flags that choose the quadric at
the closing pieces, the linear form at the other pieces, and `u₂` at every wide edge. -/
noncomputable def closingPairs : List (MvPolynomial M ℚ × MvPolynomial M ℚ × Bool) :=
  koszulPairs 2 Γ.wide Γ.arcs (fun t => Γ.isClosing (Sum.inl t)) (fun _ => true)
    fun a => Γ.isClosing (Sum.inr a)

/-- The chosen elements of the Koszul pairs of a piece. -/
noncomputable def chosenPart : (Fin 4 → M) ⊕ (M × M) → List (MvPolynomial M ℚ)
  | Sum.inl t =>
    [if Γ.isClosing (Sum.inl t) = true then wideEdgeU₁ 2 (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3))
      else X (t 0) + X (t 1) - X (t 2) - X (t 3),
      wideEdgeU₂ 2 (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3))]
  | Sum.inr a =>
    [if Γ.isClosing (Sum.inr a) = true then arcPoly 2 (X a.1) (X a.2) else X a.1 - X a.2]

/-- The linear forms among the chosen elements of the Koszul pairs of a piece. -/
noncomputable def linearPart : (Fin 4 → M) ⊕ (M × M) → List (MvPolynomial M ℚ)
  | Sum.inl t =>
    (if Γ.isClosing (Sum.inl t) = true then [] else [X (t 0) + X (t 1) - X (t 2) - X (t 3)]) ++
      [wideEdgeU₂ 2 (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3))]
  | Sum.inr a => if Γ.isClosing (Sum.inr a) = true then [] else [X a.1 - X a.2]

/-- The quadric among the chosen elements of the Koszul pairs of a closing piece, with the mark
at which the piece ends. -/
noncomputable def quadricPart : (Fin 4 → M) ⊕ (M × M) → List (MvPolynomial M ℚ × M)
  | Sum.inl t =>
    if Γ.isClosing (Sum.inl t) = true then
      [(wideEdgeU₁ 2 (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)), t 0)] else []
  | Sum.inr a => if Γ.isClosing (Sum.inr a) = true then [(arcPoly 2 (X a.1) (X a.2), a.1)] else []

/-- The linear forms among the chosen elements. -/
noncomputable def linearForms : List (MvPolynomial M ℚ) :=
  Γ.markedPieces.flatMap Γ.linearPart

/-- The quadrics among the chosen elements, each with the mark at which its piece ends. -/
noncomputable def quadrics : List (MvPolynomial M ℚ × M) :=
  Γ.markedPieces.flatMap Γ.quadricPart

/-- The chosen elements of the Koszul pairs, piece by piece. -/
theorem map_chosen_closingPairs :
    Γ.closingPairs.map Kos.chosen = Γ.markedPieces.flatMap Γ.chosenPart := by
  unfold closingPairs koszulPairs markedPieces
  rw [List.map_append, List.flatMap_append, List.map_flatMap, List.flatMap_map, List.flatMap_map,
    List.map_map, List.map_eq_flatMap]
  congr 1
  · refine List.flatMap_congr fun t _ => ?_
    cases h : Γ.isClosing (Sum.inl t) <;> simp [chosenPart, Kos.chosen, h]
  · refine List.flatMap_congr fun a _ => ?_
    cases h : Γ.isClosing (Sum.inr a) <;> simp [chosenPart, Kos.chosen, h]

/-- The chosen elements are, up to the order, the linear forms followed by the quadrics. -/
theorem perm_map_chosen_closingPairs :
    (Γ.closingPairs.map Kos.chosen).Perm (Γ.linearForms ++ Γ.quadrics.map Prod.fst) := by
  rw [map_chosen_closingPairs, linearForms, quadrics, List.map_flatMap]
  refine perm_flatMap_append _ _ _ _ fun p _ => ?_
  rcases p with t | a
  · cases h : Γ.isClosing (Sum.inl t)
    · simp [chosenPart, linearPart, quadricPart, h]
    · simp only [chosenPart, linearPart, quadricPart, h, if_true, List.nil_append, List.map_cons,
        List.map_nil]
      exact List.Perm.swap _ _ _
  · cases h : Γ.isClosing (Sum.inr a) <;> simp [chosenPart, linearPart, quadricPart, h]

/-- The span over `ℚ` of the linear forms among the chosen elements. -/
noncomputable def linearSpan : Submodule ℚ (MvPolynomial M ℚ) :=
  Submodule.span ℚ {x | x ∈ Γ.linearForms}

/-- A linear form among the chosen elements of a piece lies in the span of the linear forms. -/
theorem mem_linearSpan_of_mem_linearPart {p : (Fin 4 → M) ⊕ (M × M)} (hp : p ∈ Γ.markedPieces)
    {x : MvPolynomial M ℚ} (hx : x ∈ Γ.linearPart p) : x ∈ Γ.linearSpan :=
  Submodule.subset_span (List.mem_flatMap.2 ⟨p, hp, hx⟩)

/-- The sum of the variables at the two thin edges that enter a wide edge lies in the span of the
linear forms: the chosen element `u₂` is `-3` times it. -/
theorem bot_mem_linearSpan {t : Fin 4 → M} (ht : t ∈ Γ.wide) :
    X (t 2) + X (t 3) ∈ Γ.linearSpan := by
  have h : wideEdgeU₂ 2 (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) ∈ Γ.linearSpan :=
    Γ.mem_linearSpan_of_mem_linearPart (Γ.inl_mem_markedPieces.2 ht) (by simp [linearPart])
  rw [wideEdgeU₂_two] at h
  have e : (-3 : MvPolynomial M ℚ) * (X (t 2) + X (t 3)) = (-3 : ℚ) • (X (t 2) + X (t 3)) := by
    rw [smul_eq_C_mul, map_neg, map_ofNat]
  rw [e] at h
  exact (Γ.linearSpan.smul_mem_iff (by norm_num)).1 h

/-- The linear form of a piece that joins its ends on a circle: `x₁ + x₂` for a wide edge and
`xᵢ - xⱼ` for an arc. -/
noncomputable def headForm : (Fin 4 → M) ⊕ (M × M) → MvPolynomial M ℚ :=
  Sum.elim (fun t => X (t 0) + X (t 1)) fun a => X a.1 - X a.2

/-- The form of a piece that is not closing lies in the span of the linear forms. -/
theorem headForm_mem_of_isClosing_eq_false {p : (Fin 4 → M) ⊕ (M × M)}
    (hp : p ∈ Γ.markedPieces) (h : Γ.isClosing p = false) : headForm p ∈ Γ.linearSpan := by
  rcases p with t | a
  · have ht := Γ.inl_mem_markedPieces.1 hp
    have h1 : X (t 0) + X (t 1) - X (t 2) - X (t 3) ∈ Γ.linearSpan :=
      Γ.mem_linearSpan_of_mem_linearPart hp (by simp [linearPart, h])
    have h2 := Γ.linearSpan.add_mem h1 (Γ.bot_mem_linearSpan ht)
    have e : headForm (Sum.inl t : (Fin 4 → M) ⊕ (M × M))
        = X (t 0) + X (t 1) - X (t 2) - X (t 3) + (X (t 2) + X (t 3)) := by
      simp only [headForm, Sum.elim_inl]
      ring
    rw [e]
    exact h2
  · exact Γ.mem_linearSpan_of_mem_linearPart hp (by simp [linearPart, h, headForm])

open Classical in
/-- The forms of the pieces that end on a circle add up to the sum of the variables at the thin
edges that enter wide edges on this circle: every mark of the circle is the end of one piece and
the start of one piece. -/
theorem sum_headForm (c : Quot Γ.Joined) :
    (Γ.markedPieces.map fun p => if Γ.circleOf (pieceHead p) = c then headForm p else 0).sum
      = (Γ.wide.map fun t => if Γ.circleOf (t 2) = c then X (t 2) + X (t 3) else 0).sum := by
  set φ : M → MvPolynomial M ℚ := fun m => if Γ.circleOf m = c then X m else 0 with hφ
  have hp : (headMarks Γ.wide Γ.arcs).Perm (tailMarks Γ.wide Γ.arcs) :=
    (List.perm_ext_iff_of_nodup Γ.nodup_headMarks Γ.nodup_tailMarks).2
      fun m => ⟨fun _ => Γ.mem_tailMarks m, fun _ => Γ.mem_headMarks m⟩
  have hsum := (hp.map φ).sum_eq
  rw [sum_map_headMarks, sum_map_tailMarks] at hsum
  have h1 : (Γ.markedPieces.map fun p =>
      if Γ.circleOf (pieceHead p) = c then headForm p else 0).sum
      = (Γ.wide.map fun t => φ (t 0) + φ (t 1)).sum
        + ((Γ.arcs.map fun a => φ a.1).sum - (Γ.arcs.map fun a => φ a.2).sum) := by
    unfold markedPieces
    rw [List.map_append, List.sum_append, List.map_map, List.map_map, ← sum_map_sub']
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      change (if Γ.circleOf (t 0) = c then X (t 0) + X (t 1) else 0)
        = (if Γ.circleOf (t 0) = c then X (t 0) else 0)
          + (if Γ.circleOf (t 1) = c then X (t 1) else 0)
      rw [← Γ.circleOf_top ht]
      split_ifs <;> simp
    · refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      change (if Γ.circleOf a.1 = c then X a.1 - X a.2 else 0)
        = (if Γ.circleOf a.1 = c then X a.1 else 0) - (if Γ.circleOf a.2 = c then X a.2 else 0)
      rw [← Γ.circleOf_arc ha]
      split_ifs <;> simp
  have h2 : (Γ.wide.map fun t => if Γ.circleOf (t 2) = c then X (t 2) + X (t 3) else 0).sum
      = (Γ.wide.map fun t => φ (t 3) + φ (t 2)).sum := by
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    change (if Γ.circleOf (t 2) = c then X (t 2) + X (t 3) else 0)
      = (if Γ.circleOf (t 3) = c then X (t 3) else 0)
        + (if Γ.circleOf (t 2) = c then X (t 2) else 0)
    rw [← Γ.circleOf_bot ht]
    split_ifs <;> simp [add_comm]
  rw [h1, h2, ← add_sub_assoc, hsum, add_sub_cancel_right]

/-- The form of every piece lies in the span of the linear forms among the chosen elements: for
the closing piece of a circle this is the relation that the forms of all pieces on the circle
satisfy. -/
theorem headForm_mem_linearSpan {p : (Fin 4 → M) ⊕ (M × M)} (hp : p ∈ Γ.markedPieces) :
    headForm p ∈ Γ.linearSpan := by
  classical
  cases h : Γ.isClosing p
  · exact Γ.headForm_mem_of_isClosing_eq_false hp h
  · have hsum : (Γ.markedPieces.map fun p' =>
        if Γ.circleOf (pieceHead p') = Γ.circleOf (pieceHead p) then headForm p' else 0).sum
        ∈ Γ.linearSpan.toAddSubgroup := by
      rw [Γ.sum_headForm]
      refine list_sum_mem fun y hy => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      split_ifs
      · exact Γ.bot_mem_linearSpan ht
      · exact zero_mem _
    have hother : ∀ p' ∈ Γ.markedPieces, p' ≠ p →
        (if Γ.circleOf (pieceHead p') = Γ.circleOf (pieceHead p) then headForm p' else 0)
          ∈ Γ.linearSpan.toAddSubgroup := by
      intro p' hp' hne
      split_ifs with hc
      · refine Γ.headForm_mem_of_isClosing_eq_false hp' ?_
        by_contra hcl
        rw [Bool.not_eq_false] at hcl
        exact hne ((Γ.eq_closingPiece_of_isClosing hcl).trans
          ((congrArg Γ.closingPiece hc).trans (Γ.eq_closingPiece_of_isClosing h).symm))
      · exact zero_mem _
    have key := mem_of_sum_map_mem _ _ Γ.nodup_markedPieces hp _ hother hsum
    rwa [if_pos rfl] at key

/-- The variables at two marks of one circle are equal or opposite modulo the linear forms. -/
theorem sub_or_add_mem_linearSpan {i j : M} (h : Relation.EqvGen Γ.Joined i j) :
    X i - X j ∈ Γ.linearSpan ∨ X i + X j ∈ Γ.linearSpan := by
  induction h with
  | rel i j hij =>
    rcases hij with ha | ⟨t, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left
      have h1 := Γ.linearSpan.neg_mem (Γ.headForm_mem_linearSpan (Γ.inr_mem_markedPieces.2 ha))
      simpa [headForm] using h1
    · right
      exact Γ.headForm_mem_linearSpan (Γ.inl_mem_markedPieces.2 ht)
    · right
      exact Γ.bot_mem_linearSpan ht
  | refl i =>
    left
    rw [sub_self]
    exact zero_mem _
  | symm i j _ ih =>
    rcases ih with h | h
    · left
      rw [← neg_sub]
      exact Γ.linearSpan.neg_mem h
    · right
      rw [add_comm]
      exact h
  | trans i j k _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
    · left
      convert Γ.linearSpan.add_mem h₁ h₂ using 1
      ring
    · right
      convert Γ.linearSpan.add_mem h₁ h₂ using 1
      ring
    · right
      convert Γ.linearSpan.sub_mem h₁ h₂ using 1
      ring
    · left
      convert Γ.linearSpan.sub_mem h₁ h₂ using 1
      ring

/-- The linear forms among the chosen elements are linear forms. -/
theorem mem_span_X_of_mem_linearForms {x : MvPolynomial M ℚ} (hx : x ∈ Γ.linearForms) :
    x ∈ Submodule.span ℚ (Set.range (X : M → MvPolynomial M ℚ)) := by
  have hX : ∀ i : M, (X i : MvPolynomial M ℚ) ∈
      Submodule.span ℚ (Set.range (X : M → MvPolynomial M ℚ)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hx
  rcases p with t | a
  · have h2 : wideEdgeU₂ 2 (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3) : MvPolynomial M ℚ)
        ∈ Submodule.span ℚ (Set.range (X : M → MvPolynomial M ℚ)) := by
      rw [wideEdgeU₂_two]
      have e : (-3 : MvPolynomial M ℚ) * (X (t 2) + X (t 3)) = (-3 : ℚ) • (X (t 2) + X (t 3)) := by
        rw [smul_eq_C_mul, map_neg, map_ofNat]
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hX _) (hX _))
    simp only [linearPart, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · split_ifs at hp
      · exact absurd hp List.not_mem_nil
      · rw [List.mem_singleton.1 hp]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (hX _) (hX _)) (hX _))
          (hX _)
    · exact h2
  · simp only [linearPart] at hp
    split_ifs at hp
    · exact absurd hp List.not_mem_nil
    · rw [List.mem_singleton.1 hp]
      exact Submodule.sub_mem _ (hX _) (hX _)

/-- The quadric of the closing piece of a circle occurs among the quadrics, with the mark at
which the closing piece ends. -/
theorem exists_mem_quadrics (c : Quot Γ.Joined) :
    ∃ q, (q, pieceHead (Γ.closingPiece c)) ∈ Γ.quadrics := by
  have hmem := Γ.closingPiece_mem c
  have hcl := Γ.isClosing_closingPiece c
  generalize Γ.closingPiece c = p at hmem hcl
  rcases p with t | a
  · exact ⟨wideEdgeU₁ 2 (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)),
      List.mem_flatMap.2 ⟨_, hmem, by simp [quadricPart, hcl, pieceHead]⟩⟩
  · exact ⟨arcPoly 2 (X a.1) (X a.2),
      List.mem_flatMap.2 ⟨_, hmem, by simp [quadricPart, hcl, pieceHead]⟩⟩

/-- Modulo the linear forms among the chosen elements, the quadric of a closing piece is three
times the square of the variable at the mark at which the piece ends. -/
theorem sub_sq_mem_of_mem_quadrics {q : MvPolynomial M ℚ} {m : M} (h : (q, m) ∈ Γ.quadrics) :
    q - C 3 * X m ^ 2 ∈ Ideal.span {x | x ∈ Γ.linearForms} := by
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 h
  have hspan : ∀ y ∈ Γ.linearSpan, y ∈ Ideal.span {x | x ∈ Γ.linearForms} := fun y hy =>
    (Submodule.span_le (p := (Ideal.span {x | x ∈ Γ.linearForms}).restrictScalars ℚ)).2
      Ideal.subset_span hy
  have h3 : (C 3 : MvPolynomial M ℚ) = 3 := map_ofNat C 3
  rcases p with t | a
  · have ht := Γ.inl_mem_markedPieces.1 hp
    simp only [quadricPart] at hq
    split_ifs at hq with hcl
    · simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have htop := hspan _ (Γ.headForm_mem_linearSpan hp)
      have hbot := hspan _ (Γ.bot_mem_linearSpan ht)
      have e : wideEdgeU₁ 2 (X (t 0)) (X (t 1)) (X (t 2)) (X (t 3)) - C 3 * X (t 0) ^ 2
          = (X (t 0) + X (t 1) + (X (t 2) + X (t 3)) - 3 * X (t 0)) * (X (t 0) + X (t 1))
            + (X (t 2) + X (t 3)) * (X (t 2) + X (t 3) : MvPolynomial M ℚ) := by
        rw [wideEdgeU₁_two, h3]
        ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ htop) (Ideal.mul_mem_left _ _ hbot)
    · exact absurd hq List.not_mem_nil
  · simp only [quadricPart] at hq
    split_ifs at hq with hcl
    · simp only [List.mem_singleton, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have h1 := hspan _ (Γ.headForm_mem_linearSpan hp)
      have e : arcPoly 2 (X a.1) (X a.2) - C 3 * X a.1 ^ 2
          = -(X a.2 + 2 * X a.1) * (X a.1 - X a.2 : MvPolynomial M ℚ) := by
        rw [arcPoly_two, h3]
        ring
      rw [e]
      exact Ideal.mul_mem_left _ _ h1
    · exact absurd hq List.not_mem_nil

/-- The marks of the quadrics are the marks at which the closing pieces end. -/
theorem map_snd_flatMap_quadricPart (l : List ((Fin 4 → M) ⊕ (M × M))) :
    (l.flatMap Γ.quadricPart).map Prod.snd = (l.filter Γ.isClosing).map pieceHead := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.filter_cons]
    rcases p with t | a
    · cases h : Γ.isClosing (Sum.inl t) <;> simp [quadricPart, h, pieceHead]
    · cases h : Γ.isClosing (Sum.inr a) <;> simp [quadricPart, h, pieceHead]

/-- There are as many quadrics as closing pieces. -/
theorem length_quadrics_eq_length_filter :
    Γ.quadrics.length = (Γ.markedPieces.filter Γ.isClosing).length := by
  have h := congrArg List.length (Γ.map_snd_flatMap_quadricPart Γ.markedPieces)
  rwa [List.length_map, List.length_map] at h

/-- There are as many quadrics among the chosen elements as circles. -/
theorem length_quadrics : Γ.quadrics.length = Nat.card (Quot Γ.Joined) := by
  rw [length_quadrics_eq_length_filter]
  have h := natCard_eq_length_of_nodup
    ((Γ.markedPieces.filter Γ.isClosing).map fun p => Γ.circleOf (pieceHead p)) ?_ ?_
  · rw [h, List.length_map]
  · refine List.Nodup.map_on ?_ (Γ.nodup_markedPieces.filter _)
    intro p hp p' hp' hpp'
    rw [List.mem_filter] at hp hp'
    exact (Γ.eq_closingPiece_of_isClosing hp.2).trans
      ((congrArg Γ.closingPiece hpp').trans (Γ.eq_closingPiece_of_isClosing hp'.2).symm)
  · intro c
    exact List.mem_map.2 ⟨Γ.closingPiece c,
      List.mem_filter.2 ⟨Γ.closingPiece_mem c, Γ.isClosing_closingPiece c⟩,
      Γ.circleOf_closingPiece c⟩

/-- For `n = 2` the linear forms among the chosen elements of the Koszul pairs of a closed graph,
followed by the quadrics, form a weakly regular sequence, and the quotient of the polynomial
ring by their ideal has dimension `2 ^ k` over `ℚ`, where `k` is the number of circles left when
the wide edges are deleted. -/
theorem isWeaklyRegular_linearForms_append_quadrics :
    IsWeaklyRegular (MvPolynomial M ℚ) (Γ.linearForms ++ Γ.quadrics.map Prod.fst) ∧
    Module.Finite ℚ
      (MvPolynomial M ℚ ⧸ Ideal.ofList (Γ.linearForms ++ Γ.quadrics.map Prod.fst)) ∧
    Module.finrank ℚ
      (MvPolynomial M ℚ ⧸ Ideal.ofList (Γ.linearForms ++ Γ.quadrics.map Prod.fst))
        = 2 ^ Nat.card (Quot Γ.Joined) := by
  have := Γ.finite
  have hcard : Γ.linearForms.length + Γ.quadrics.length = Nat.card M := by
    rw [Γ.natCard_eq_two_mul_add, ← length_koszulPairs 2 Γ.wide Γ.arcs
      (fun t => Γ.isClosing (Sum.inl t)) (fun _ => true) fun a => Γ.isClosing (Sum.inr a)]
    have h := Γ.perm_map_chosen_closingPairs.length_eq
    rw [List.length_map, List.length_append, List.length_map] at h
    exact h.symm
  have key := isWeaklyRegular_and_finrank_of_linear_of_sub_sq_mem Γ.linearForms.length
    Γ.quadrics.length hcard Γ.linearForms.get (fun c => (Γ.quadrics.get c).2)
    (fun p => Γ.mem_span_X_of_mem_linearForms (List.get_mem _ _)) ?_ 3 (by norm_num)
    (fun c => (Γ.quadrics.get c).1) ?_
  · have e2 : List.ofFn (fun c => (Γ.quadrics.get c).1) = Γ.quadrics.map Prod.fst := by
      conv_rhs => rw [← List.ofFn_get Γ.quadrics]
      rw [List.map_ofFn]
      rfl
    rw [List.ofFn_get, e2, Γ.length_quadrics] at key
    exact key
  · intro i
    rw [Set.range_list_get]
    obtain ⟨q, hq⟩ := Γ.exists_mem_quadrics (Γ.circleOf i)
    have hrep : (X (pieceHead (Γ.closingPiece (Γ.circleOf i))) : MvPolynomial M ℚ) ∈
        Submodule.span ℚ ({x | x ∈ Γ.linearForms} ∪
          Set.range fun c => (X (Γ.quadrics.get c).2 : MvPolynomial M ℚ)) := by
      obtain ⟨c, hc⟩ := List.mem_iff_get.1 hq
      exact Submodule.subset_span (Or.inr ⟨c, by simp only [hc]⟩)
    have hle : Γ.linearSpan ≤ Submodule.span ℚ ({x | x ∈ Γ.linearForms} ∪
        Set.range fun c => (X (Γ.quadrics.get c).2 : MvPolynomial M ℚ)) :=
      Submodule.span_mono Set.subset_union_left
    rcases Γ.sub_or_add_mem_linearSpan
      (Quot.eqvGen_exact (Γ.circleOf_closingPiece (Γ.circleOf i)).symm) with h | h
    · have h' := Submodule.add_mem _ (hle h) hrep
      rwa [sub_add_cancel] at h'
    · have h' := Submodule.sub_mem _ (hle h) hrep
      rwa [add_sub_cancel_right] at h'
  · intro c
    rw [Set.range_list_get]
    exact Γ.sub_sq_mem_of_mem_quadrics (List.get_mem _ _)

/-- The ideal of the chosen elements of the Koszul pairs is the ideal of the linear forms and
the quadrics. -/
theorem ofList_map_chosen_closingPairs :
    Ideal.ofList (Γ.closingPairs.map Kos.chosen)
      = Ideal.ofList (Γ.linearForms ++ Γ.quadrics.map Prod.fst) :=
  congrArg Ideal.span (Set.ext fun _ => Γ.perm_map_chosen_closingPairs.mem_iff)

/-- For `n = 2` the chosen elements of the Koszul pairs of a closed graph form a weakly regular
sequence in a suitable order. -/
theorem exists_perm_isWeaklyRegular_closingPairs :
    ∃ l', Γ.closingPairs.Perm l' ∧ IsWeaklyRegular (MvPolynomial M ℚ) (l'.map Kos.chosen) := by
  obtain ⟨l', h₁, h₂⟩ := (congrFun (congrFun (List.eq_map_comp_perm Kos.chosen) _) _).mpr
    Γ.perm_map_chosen_closingPairs.symm
  exact ⟨l', h₂.symm, h₁ ▸ Γ.isWeaklyRegular_linearForms_append_quadrics.1⟩

/-- For `n = 2` the quotient of the polynomial ring by the ideal of the chosen elements of the
Koszul pairs of a closed graph is finite dimensional over `ℚ`. -/
theorem finite_quotient_closingPairs :
    Module.Finite ℚ (MvPolynomial M ℚ ⧸ Ideal.ofList (Γ.closingPairs.map Kos.chosen)) := by
  rw [ofList_map_chosen_closingPairs]
  exact Γ.isWeaklyRegular_linearForms_append_quadrics.2.1

/-- For `n = 2` the quotient of the polynomial ring by the ideal of the chosen elements of the
Koszul pairs of a closed graph has dimension `2 ^ k` over `ℚ`, where `k` is the number of circles
left when the wide edges are deleted. -/
theorem finrank_quotient_closingPairs :
    Module.finrank ℚ (MvPolynomial M ℚ ⧸ Ideal.ofList (Γ.closingPairs.map Kos.chosen))
      = 2 ^ Nat.card (Quot Γ.Joined) := by
  rw [ofList_map_chosen_closingPairs]
  exact Γ.isWeaklyRegular_linearForms_append_quadrics.2.2

/-- The summand selected by the closing flags has the parity of the number of wide edges plus
the number of circles left when the wide edges are deleted. -/
theorem flagParity_closingPairs :
    (flagParity Γ.wide Γ.arcs (fun t => Γ.isClosing (Sum.inl t)) (fun _ => true)
      (fun a => Γ.isClosing (Sum.inr a)) : ZMod 2)
      = ((Γ.wide.length + Nat.card (Quot Γ.Joined) : ℕ) : ZMod 2) := by
  have h1 := sum_map_ite_zero_one Γ.wide fun t => Γ.isClosing (Sum.inl t)
  have h2 := sum_map_ite_one_zero Γ.arcs fun a => Γ.isClosing (Sum.inr a)
  have h3 : Γ.quadrics.length = (Γ.wide.filter fun t => Γ.isClosing (Sum.inl t)).length
      + (Γ.arcs.filter fun a => Γ.isClosing (Sum.inr a)).length := by
    rw [length_quadrics_eq_length_filter, markedPieces, List.filter_append, List.length_append,
      List.filter_map, List.filter_map, List.length_map, List.length_map]
    rfl
  rw [← Γ.length_quadrics, h3]
  have h4 : flagParity Γ.wide Γ.arcs (fun t => Γ.isClosing (Sum.inl t)) (fun _ => true)
      (fun a => Γ.isClosing (Sum.inr a))
      + 2 * (Γ.wide.filter fun t => Γ.isClosing (Sum.inl t)).length
      = Γ.wide.length + ((Γ.wide.filter fun t => Γ.isClosing (Sum.inl t)).length
        + (Γ.arcs.filter fun a => Γ.isClosing (Sum.inr a)).length) := by
    change (Γ.wide.map fun t => if Γ.isClosing (Sum.inl t) = true then 0 else 1).sum
      + (Γ.arcs.map fun a => if Γ.isClosing (Sum.inr a) = true then 1 else 0).sum + _ = _
    rw [h2]
    omega
  have h5 := congrArg (Nat.cast : ℕ → ZMod 2) h4
  rw [Nat.cast_add, Nat.cast_mul] at h5
  have h6 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h6, zero_mul, add_zero] at h5
  exact h5

/-- The summand selected by the closing flags has the degree `-k`, where `k` is the number of
circles left when the wide edges are deleted: every closing piece contributes `-1`, the other
pieces nothing. -/
theorem flagDegree_closingPairs :
    flagDegree 2 Γ.wide Γ.arcs (fun t => Γ.isClosing (Sum.inl t)) (fun _ => true)
      (fun a => Γ.isClosing (Sum.inr a)) = -(Nat.card (Quot Γ.Joined) : ℤ) := by
  have h3 : Γ.quadrics.length = (Γ.wide.filter fun t => Γ.isClosing (Sum.inl t)).length
      + (Γ.arcs.filter fun a => Γ.isClosing (Sum.inr a)).length := by
    rw [length_quadrics_eq_length_filter, markedPieces, List.filter_append, List.length_append,
      List.filter_map, List.filter_map, List.length_map, List.length_map]
    rfl
  have hw : (Γ.wide.map fun t =>
      Sum.elim ![0, 4 - 2 * ((2 : ℕ) : ℤ)] ![1 - ((2 : ℕ) : ℤ), 3 - (2 : ℕ)]
        (GradedFactorization.twoStepSel (Γ.isClosing (Sum.inl t)) true) + -1)
      = Γ.wide.map fun t => if Γ.isClosing (Sum.inl t) = true then (-1 : ℤ) else 0 := by
    refine List.map_congr_left fun t _ => ?_
    cases Γ.isClosing (Sum.inl t) <;> simp [GradedFactorization.twoStepSel]
  have ha : (Γ.arcs.map fun a => if Γ.isClosing (Sum.inr a) = true then 1 - ((2 : ℕ) : ℤ) else 0)
      = Γ.arcs.map fun a => if Γ.isClosing (Sum.inr a) = true then (-1 : ℤ) else 0 := by
    refine List.map_congr_left fun a _ => ?_
    norm_num
  unfold flagDegree
  rw [hw, ha, sum_map_ite_neg_one_zero, sum_map_ite_neg_one_zero, ← Γ.length_quadrics, h3]
  push_cast
  ring

end ClosedGraph

end KhovanovRozansky
