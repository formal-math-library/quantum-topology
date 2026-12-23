/-
The annular diagram of an annular Temperley–Lieb tangle.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Plugging

/-!
# The diagram of an annular tangle

An annular Temperley–Lieb tangle in generic position has an annular diagram, which knows the curves
up to isotopy, and a number of circles that bound discs.

## Main definitions

* `FurtherNotions.AnnularLink.diagram T`: the annular diagram of a tangle.
* `FurtherNotions.AnnularLink.circles T`: the number of its circles that bound discs.

## Main results

* `FurtherNotions.AnnularLink.eq_of_isIsotopic`: isotopic tangles have the same diagram and circles.
* `FurtherNotions.AnnularLink.eq_of_isCircleRemoval`: removing a circle keeps the diagram.
* `FurtherNotions.AnnularLink.diagram_comp`: gluing of tangles is composition of diagrams.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL PlanarAlgebraB Drawing

variable {a b c : ShadedObj} {n : ℕ}

/-- Two lists that fit, one below the other. -/
theorem rows_append {N M K : ℕ} {u v : List HSlice} (h : Rows N u M) (h' : Rows M v K) :
    Rows N (u ++ v) K := by
  induction u generalizing N with
  | nil =>
    obtain rfl : N = M := h
    exact h'
  | cons g u ih => exact ⟨h.1, ih h.2⟩

/-- Valid lists of cups and caps fit. -/
theorem rows_plainWord {N M : ℕ} {w : List (ℕ × Bool)} (h : PlainValid N w M) :
    Rows N (plainWord w) M :=
  rows_of_valid (h.valid false)

/-- Lists of cups and caps have no hole. -/
theorem holes_plainWord (w : List (ℕ × Bool)) : holes (plainWord w : List HSlice) = [] := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    show holes (plainSlice g :: plainWord w) = []
    rw [holes_cons, ih]
    rfl

/-- The slices of an annular tangle fit. -/
theorem rows_word (T : AnnularTLTangle a b) : Rows b.weight T.word b.weight := by
  refine rows_append (rows_plainWord T.above_valid) ⟨?_, ?_⟩
  · show T.left + a.weight ≤ T.left + a.weight + T.right
    omega
  · show Rows (T.left + a.weight + T.right - a.weight + a.weight) _ _
    rw [Nat.sub_add_cancel (by omega)]
    exact rows_plainWord T.below_valid

/-- An annular tangle has one hole. -/
theorem holes_word (T : AnnularTLTangle a b) : holes T.word = [a.weight] := by
  rw [AnnularTLTangle.word, holes_append, holes_cons, holes_plainWord, holes_plainWord]
  rfl

/-- An annular tangle drawn around a diagram that is put into its hole. -/
def put (T : AnnularTLTangle a b) (X : Drawing n) : Drawing n :=
  around X b.weight T.word

/-- The number of outer points of a tangle around a diagram. -/
theorem size_put (T : AnnularTLTangle a b) {X : Drawing n} (hX : X.1 = a.size) :
    (put T X).1 = b.size :=
  (size_around (holes_word T) (rows_word T) (hX.trans (two_mul _))).trans (two_mul _).symm

/-- Glued tangles are drawn one after the other. -/
theorem put_comp (S : AnnularTLTangle b c) (T : AnnularTLTangle a b) {X : Drawing n}
    (hX : X.1 = a.size) : put (S.comp T) X = put S (put T X) := by
  have h := around_around (hX.trans (two_mul _)) (holes_word T) (rows_word T)
    (holes_plainWord S.below) S.above (rows_word S)
  refine (congrArg (around X c.weight) ?_).trans h.symm
  simp [AnnularTLTangle.word, AnnularTLTangle.comp, plainWord_append, plainWord_plainShift,
    Slice.shift]

/-- The radial tangle changes nothing. -/
theorem put_id (X : Drawing n) : put (AnnularTLTangle.id a) X = X := by
  show (wrap^[0] (beside a.weight (a.weight - 0 - a.weight) X)) = X
  rw [Nat.sub_zero, Nat.sub_self]
  rfl

/-- An isotopy move does not change what is drawn. -/
theorem put_of_isIsotopyMove {T T' : AnnularTLTangle a b} (h : T.IsIsotopyMove T')
    {X : Drawing n} (hX : X.1 = a.size) : put T X = put T' X :=
  around_step (hX.trans (two_mul _)) (rows_word T) (holes_word T) h

/-- A removed circle is one circle less in the drawing. -/
theorem put_of_isCircleRemoval {T T' : AnnularTLTangle a b} (h : T.IsCircleRemoval T')
    {X : Drawing n} (hX : X.1 = a.size) : put T X = circle (put T' X) := by
  obtain ⟨u, v, p, hT, hT'⟩ := h
  have h₁ := rows_word T
  have h₂ := holes_word T
  rw [hT, List.append_assoc] at h₁ h₂
  rw [put, put, hT, hT', List.append_assoc]
  exact around_circle p u v (hX.trans (two_mul _)) h₁ h₂

/-- The drawing of an annular tangle with nothing in its hole. -/
def drawing (T : AnnularTLTangle a b) : Drawing a.size :=
  put T ⟨a.size, Diagram.id a.size, 0⟩

/-- The annular diagram of an annular tangle, up to isotopy and without the circles that bound
discs. -/
def diagram (T : AnnularTLTangle a b) : Diagram a.size b.size :=
  size_put T (X := ⟨a.size, Diagram.id a.size, 0⟩) rfl ▸ (drawing T).2.1

/-- The number of circles of an annular tangle that bound discs. -/
def circles (T : AnnularTLTangle a b) : ℕ :=
  (drawing T).2.2

/-- The drawing of a tangle consists of its diagram and its circles. -/
theorem drawing_eq (T : AnnularTLTangle a b) : drawing T = ⟨b.size, diagram T, circles T⟩ := by
  have h : ∀ (X : Drawing a.size) (m : ℕ) (h : X.1 = m), X = ⟨m, h ▸ X.2.1, X.2.2⟩ := by
    rintro X m rfl
    rfl
  exact h _ _ _

/-- A tangle drawn around a diagram glues its own diagram outside. -/
theorem put_eq (T : AnnularTLTangle a b) (Y : Diagram n a.size × ℕ) :
    put T ⟨a.size, Y⟩ =
      ⟨b.size, (diagram T).comp Y.1, Y.2 + (diagram T).circles Y.1 + circles T⟩ := by
  have h₁ : (⟨a.size, Y⟩ : Drawing n) = after Y ⟨a.size, Diagram.id a.size, 0⟩ :=
    congrArg (Sigma.mk _) (glue_id Y).symm
  have h₂ : put T ⟨a.size, Y⟩ = after Y (drawing T) := by
    rw [h₁]
    exact (isInner_after Y).around _ _ _
  rw [h₂, drawing_eq]
  rfl

/-- Equal drawings have equal diagrams and circles. -/
theorem eq_of_drawing_eq {T T' : AnnularTLTangle a b} (h : drawing T = drawing T') :
    diagram T = diagram T' ∧ circles T = circles T' := by
  rw [drawing_eq, drawing_eq] at h
  have := eq_of_heq (Sigma.mk.inj h).2
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **Isotopic annular tangles have the same diagram and as many circles.** -/
theorem eq_of_isIsotopic {T T' : AnnularTLTangle a b} (h : T.IsIsotopic T') :
    diagram T = diagram T' ∧ circles T = circles T' := by
  refine eq_of_drawing_eq ?_
  induction h with
  | rel T T' h => exact put_of_isIsotopyMove h rfl
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

/-- Removing a circle keeps the diagram and lowers the number of circles by one. -/
theorem eq_of_isCircleRemoval {T T' : AnnularTLTangle a b} (h : T.IsCircleRemoval T') :
    diagram T = diagram T' ∧ circles T = circles T' + 1 := by
  have h' : drawing T = circle (drawing T') := put_of_isCircleRemoval h rfl
  rw [drawing_eq, drawing_eq] at h'
  have := eq_of_heq (Sigma.mk.inj h').2
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **The diagram of the radial tangle is radial.** -/
theorem diagram_id (a : ShadedObj) :
    diagram (AnnularTLTangle.id a) = Diagram.id a.size ∧ circles (AnnularTLTangle.id a) = 0 := by
  have h : drawing (AnnularTLTangle.id a) = ⟨a.size, Diagram.id a.size, 0⟩ := put_id _
  rw [drawing_eq] at h
  have := eq_of_heq (Sigma.mk.inj h).2
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **Gluing of annular tangles is composition of their diagrams.** -/
theorem diagram_comp (S : AnnularTLTangle b c) (T : AnnularTLTangle a b) :
    diagram (S.comp T) = (diagram S).comp (diagram T) ∧
      circles (S.comp T) = circles T + (diagram S).circles (diagram T) + circles S := by
  have h : drawing (S.comp T) = put S (drawing T) := put_comp S T rfl
  rw [drawing_eq, drawing_eq, put_eq] at h
  have := eq_of_heq (Sigma.mk.inj h).2
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

end FurtherNotions.AnnularLink
