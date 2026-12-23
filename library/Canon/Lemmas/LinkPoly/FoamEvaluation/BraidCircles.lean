/-
The innermost circles of the drawn closure of a braid without letters.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFar
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting

/-!
# Nested circles

The drawn closure of the braid without letters is one rectangle at each position.  The rectangles
of the first `p` positions form a web on its pieces, and the next of these webs differs from it by
a step round one rectangle, which meets nothing.

* `GlFoam.BraidDrawing.circleWeb`: the web of the first `p` rectangles.
* `GlFoam.BraidDrawing.circleColours`: the pigments of a rectangle in a colouring.
* `GlFoam.BraidDrawing.circlesOf_filter`: circles of selected pigments are rectangles.
* `GlFoam.BraidDrawing.isCycleStep_circle`: the step round the next rectangle.
-/

namespace GlFoam

namespace BraidDrawing

variable {m N : ℕ}

/-- The braid word without letters on `m` strands. -/
abbrev emptyWord (m : ℕ) : List (Fin (m - 1) × Bool) := []

/-- The state of its drawn closure, at which there is nothing to choose. -/
def circleState (m : ℕ) : (diagram (emptyWord m)).State := fun c => c.elim0

/-- The position of a piece. -/
def piecePosition : (diagram (emptyWord m)).Piece → Fin m :=
  Sum.elim (fun e => (finProdFinEquiv.symm e).2) fun x => x.1.elim0

/-- The thicknesses of the first `p` rectangles. -/
def circleThickness (p : ℕ) (x : (diagram (emptyWord m)).Piece) : ℕ :=
  if (piecePosition x : ℕ) < p then 1 else 0

/-- The pieces are the segments of the drawing. -/
theorem exists_piece_seg (x : (diagram (emptyWord m)).Piece) :
    ∃ j q, x = .inl (seg (emptyWord m) j q) := by
  rcases x with e | ⟨c, -⟩
  · obtain ⟨j, q, rfl⟩ := exists_seg _ e
    exact ⟨j, q, rfl⟩
  · exact c.elim0

/-- A segment of the empty word lies at its position. -/
@[simp]
theorem piecePosition_seg (j : Fin (turn (emptyWord m))) (q : Fin m) :
    piecePosition (.inl (seg (emptyWord m) j q)) = q :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, q))

/-- All pieces are present with thickness one. -/
theorem pieceThickness_eq_one (x : (diagram (emptyWord m)).Piece) :
    (diagram (emptyWord m)).pieceThickness (circleState m) x = 1 := by
  obtain ⟨j, q, rfl⟩ := exists_piece_seg x
  have hp : (diagram (emptyWord m)).IsPlain (seg (emptyWord m) j q) := fun c => c.elim0
  classical
  show (if (diagram (emptyWord m)).IsPlain (seg (emptyWord m) j q) then _ else 0) = 1
  exact (if_pos hp).trans rfl

/-- Where a piece starts. -/
theorem pieceTail_seg (j : Fin (turn (emptyWord m))) (q : Fin m) :
    (diagram (emptyWord m)).pieceTail (.inl (seg (emptyWord m) j q)) =
      node (emptyWord m) j q := by
  show tail _ (finProdFinEquiv.symm (finProdFinEquiv (j, q))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Where a piece ends. -/
theorem pieceHead_seg (j : Fin (turn (emptyWord m))) (q : Fin m) :
    (diagram (emptyWord m)).pieceHead (.inl (seg (emptyWord m) j q)) =
      node (emptyWord m) (next (emptyWord m) j) q := by
  show head _ (finProdFinEquiv.symm (finProdFinEquiv (j, q))) = _
  rw [Equiv.symm_apply_apply]
  simp only [head, shift_eq_self (emptyWord m) (fun c => c.elim0)]

/-- The index after is another one. -/
theorem next_ne (w : List (Fin (m - 1) × Bool)) (j : Fin (turn w)) : next w j ≠ j := fun h => by
  have h' := congrArg Fin.val h
  simp only [next] at h'
  split_ifs at h' <;> simp only [turn] at * <;> omega

/-- A side of a rectangle is not a point. -/
theorem node_five_ne (q : Fin m) (j : Fin 5) :
    node (emptyWord m) j q ≠ node (emptyWord m) (j + 1 : Fin 5) q := fun h => by
  have key : ∀ j : Fin 5, j ≠ j + 1 := by decide
  exact key j (node_inj _ h).1

/-- The pieces at a position follow each other round its rectangle. -/
theorem sum_piece_flow (f : (diagram (emptyWord m)).Piece → ℤ)
    (hf : ∀ j q, f (.inl (seg (emptyWord m) j q)) = f (.inl (seg (emptyWord m) 0 q)))
    (pt : ℝ × ℝ) :
    ∑ x, f x * ((if (diagram (emptyWord m)).pieceHead x = pt then 1 else 0) -
      if (diagram (emptyWord m)).pieceTail x = pt then 1 else 0) = 0 := by
  classical
  let e : Fin (turn (emptyWord m)) × Fin m ≃ (diagram (emptyWord m)).Piece :=
    Equiv.ofBijective (fun x => .inl (seg (emptyWord m) x.1 x.2))
      ⟨fun a b h => finProdFinEquiv.injective (Sum.inl_injective h), fun x => by
        obtain ⟨j, q, rfl⟩ := exists_piece_seg x
        exact ⟨(j, q), rfl⟩⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  have he : ∀ j, e (j, q) = .inl (seg (emptyWord m) j q) := fun _ => rfl
  simp only [he, pieceTail_seg, pieceHead_seg, hf _ q]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [(next_bijective (emptyWord m)).sum_comp
    fun j => if node (emptyWord m) j q = pt then (1 : ℤ) else 0, sub_self, mul_zero]

/-- The first `p` rectangles are a web on the pieces. -/
theorem isThinning_circles (p : ℕ) :
    (diagram (emptyWord m)).IsThinning (circleState m) (circleThickness p) := by
  refine ⟨fun x hx => ?_, fun pt => ?_⟩
  · rw [pieceThickness_eq_one] at hx
    exact absurd hx one_ne_zero
  · classical
    convert sum_piece_flow (fun x => (circleThickness p x : ℤ))
      (fun j q => by simp [circleThickness]) pt

/-- The web of the first `p` rectangles. -/
noncomputable abbrev circleWeb (m p : ℕ) : PlaneWeb :=
  (diagram (emptyWord m)).pieceWeb (isThinning_circles p)

variable {p : ℕ}

/-- A segment of the web is a segment of the drawing at one of the first `p` positions. -/
theorem exists_seg_of_edge (e : Fin (circleWeb m p).numEdges) :
    ∃ (j : Fin (turn (emptyWord m))) (q : Fin m), (q : ℕ) < p ∧
    (diagram (emptyWord m)).supportAt (circleThickness p) e = .inl (seg (emptyWord m) j q) ∧
      (circleWeb m p).tail e = node (emptyWord m) j q ∧
        (circleWeb m p).head e = node (emptyWord m) (next (emptyWord m) j) q := by
  obtain ⟨j, q, h⟩ := exists_piece_seg ((diagram (emptyWord m)).supportAt (circleThickness p) e)
  have hp := DrawnDiagram.thickness_supportAt e
  rw [h, circleThickness, piecePosition_seg] at hp
  refine ⟨j, q, by_contra fun hq => hp (if_neg hq), h, ?_, ?_⟩
  · show (diagram (emptyWord m)).pieceTail _ = _
    rw [h, pieceTail_seg]
  · show (diagram (emptyWord m)).pieceHead _ = _
    rw [h, pieceHead_seg]

/-- Segments with one tail are equal, as are segments with one head. -/
theorem edge_eq_of_tail {e e' : Fin (circleWeb m p).numEdges}
    (h : (circleWeb m p).tail e = (circleWeb m p).tail e' ∨
      (circleWeb m p).head e = (circleWeb m p).head e') : e = e' := by
  obtain ⟨j, q, -, hs, ht, hh⟩ := exists_seg_of_edge e
  obtain ⟨j', q', -, hs', ht', hh'⟩ := exists_seg_of_edge e'
  refine DrawnDiagram.supportAt_injective (hs.trans (Eq.trans ?_ hs'.symm))
  rw [ht, ht', hh, hh'] at h
  rcases h with h | h <;> obtain ⟨h₁, rfl⟩ := node_inj _ h
  exacts [by rw [h₁], by rw [(next_bijective _).1 h₁]]

/-- The pigments of the rectangle at a position: none from `p` on. -/
noncomputable def circleColours (γ : Fin (circleWeb m p).numEdges → Finset (Fin N)) (q : Fin m) :
    Finset (Fin N) :=
  (diagram (emptyWord m)).webColour (circleThickness p) γ (.inl (seg (emptyWord m) 0 q))

variable {γ : Fin (circleWeb m p).numEdges → Finset (Fin N)}

/-- In a colouring the pigments are constant round every rectangle. -/
theorem webColour_seg (hγ : (circleWeb m p).IsColouring γ) (j : Fin (turn (emptyWord m)))
    (q : Fin m) :
    (diagram (emptyWord m)).webColour (circleThickness p) γ (.inl (seg (emptyWord m) j q)) =
      circleColours γ q := by
  classical
  have hflow := ((DrawnDiagram.isPieceColouring_webColour_iff (isThinning_circles p)).2 hγ).flow
  set κ := (diagram (emptyWord m)).webColour (circleThickness p) γ
  have hstep : ∀ j, κ (.inl (seg (emptyWord m) j q)) =
      κ (.inl (seg (emptyWord m) (next (emptyWord m) j) q)) := by
    intro j
    ext i
    have hne : ∀ j, node (emptyWord m) (next (emptyWord m) j) q ≠ node (emptyWord m) j q :=
      fun j h => next_ne _ _ (node_inj _ h).1
    have key := hflow (node (emptyWord m) (next (emptyWord m) j) q) i
    rw [Fintype.sum_eq_add (.inl (seg (emptyWord m) j q))
      (.inl (seg (emptyWord m) (next (emptyWord m) j) q))] at key
    · simp only [pieceHead_seg, pieceTail_seg, if_neg (hne j).symm, if_neg (hne _), if_true,
        sub_zero, zero_sub] at key
      by_cases h₁ : i ∈ κ (.inl (seg (emptyWord m) j q)) <;>
        by_cases h₂ : i ∈ κ (.inl (seg (emptyWord m) (next (emptyWord m) j) q)) <;>
          simp [h₁, h₂] at key ⊢
    · intro h
      exact next_ne _ _ (Prod.ext_iff.1 (finProdFinEquiv.injective (Sum.inl_injective h))).1.symm
    · rintro x ⟨h₁, h₂⟩
      obtain ⟨j', q', rfl⟩ := exists_piece_seg x
      simp only [pieceHead_seg, pieceTail_seg]
      refine mul_eq_zero_of_right _ ?_
      rw [if_neg, if_neg, sub_self]
      · exact fun h => h₂ (by rw [(node_inj _ h).1, (node_inj _ h).2])
      · exact fun h => h₁ (by rw [(next_bijective _).1 (node_inj _ h).1, (node_inj _ h).2])
  have hturn : turn (emptyWord m) = 5 := rfl
  fin_cases j
  · rfl
  · exact (hstep ⟨0, by simp [turn]⟩).symm.trans rfl
  · exact ((hstep ⟨0, by simp [turn]⟩).trans (hstep ⟨1, by simp [turn]⟩)).symm
  · exact (((hstep ⟨0, by simp [turn]⟩).trans (hstep ⟨1, by simp [turn]⟩)).trans
      (hstep ⟨2, by simp [turn]⟩)).symm
  · exact hstep ⟨4, by simp [turn]⟩

/-- The pigments of a segment are those of its rectangle. -/
theorem exists_circle_of_edge (hγ : (circleWeb m p).IsColouring γ)
    (e : Fin (circleWeb m p).numEdges) :
    ∃ (j : Fin (turn (emptyWord m))) (q : Fin m), γ e = circleColours γ q ∧
      (circleWeb m p).tail e = node (emptyWord m) j q ∧
        (circleWeb m p).head e = node (emptyWord m) (next (emptyWord m) j) q := by
  obtain ⟨j, q, -, hs, ht, hh⟩ := exists_seg_of_edge e
  refine ⟨j, q, ?_, ht, hh⟩
  rw [← webColour_seg hγ j q, ← hs]
  exact (DrawnDiagram.webColour_supportAt γ e).symm

/-- A rectangle has one pigment or, from `p` on, none. -/
theorem card_circleColours (hγ : (circleWeb m p).IsColouring γ) (q : Fin m) :
    (circleColours γ q).card = if (q : ℕ) < p then 1 else 0 := by
  rw [circleColours,
    ((DrawnDiagram.isPieceColouring_webColour_iff (isThinning_circles p)).2 hγ).card]
  simp [circleThickness]

/-- **Circles.**  The circles of the segments whose pigments have a property that no pigments
lack are the rectangles whose pigments have it. -/
theorem circlesOf_filter (hγ : (circleWeb m p).IsColouring γ) (P : Finset (Fin N) → Prop)
    [DecidablePred P] (hP : ¬ P ∅) :
    (circleWeb m p).circlesOf (Finset.univ.filter fun e => P (γ e)) =
      (Finset.univ.filter fun q => P (circleColours γ q)).card := by
  choose J Q hQ ht hh using exists_circle_of_edge hγ
  set S := Finset.univ.filter fun e => P (γ e)
  have hmem : ∀ e : ↥S, P (circleColours γ (Q e.1)) := fun e =>
    hQ e.1 ▸ (Finset.mem_filter.1 e.2).2
  have hseg : ∀ q, P (circleColours γ q) → ∀ j, ∃ e : ↥S, Q e.1 = q ∧ J e.1 = j := by
    intro q hq j
    have hg : circleThickness p (Sum.inl (seg (emptyWord m) j q)) ≠ 0 := fun h0 => by
      refine hP ?_
      rw [← Finset.card_eq_zero.1 ((card_circleColours hγ q).trans ?_)] at hP
      · exact absurd hq hP
      · simpa [circleThickness] using h0
    obtain ⟨e, he⟩ : ∃ e : Fin (circleWeb m p).numEdges,
        (diagram (emptyWord m)).supportAt (circleThickness p) e = _ :=
      DrawnDiagram.exists_supportAt hg
    have h1 : node (emptyWord m) (J e) (Q e) = node (emptyWord m) j q := by
      rw [← ht e, ← pieceTail_seg j q]
      exact congrArg (diagram (emptyWord m)).pieceTail he
    obtain ⟨h₁, h₂⟩ := node_inj _ h1
    exact ⟨⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hQ, h₂]; exact hq⟩⟩, h₂, h₁⟩
  rw [PlaneWeb.circlesOf, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective
    (Quot.lift (fun e => ⟨Q e.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem e⟩⟩) ?_) ⟨?_, ?_⟩)
  · rintro e e' ⟨pt, h, h'⟩
    refine Subtype.ext ?_
    simp only [ht, hh] at h h'
    rcases h with h | h <;> rcases h' with h' | h' <;> exact (node_inj _ (h.trans h'.symm)).2
  · have hinj : ∀ e e' : ↥S, J e.1 = J e'.1 → Q e.1 = Q e'.1 → e = e' := fun e e' h₁ h₂ =>
      Subtype.ext (edge_eq_of_tail (.inl (by rw [ht, ht, h₁, h₂])))
    intro x y
    induction x using Quot.ind with
    | mk e =>
    induction y using Quot.ind with
    | mk e' =>
    intro h
    have hq : Q e.1 = Q e'.1 := congrArg Subtype.val h
    let R := fun e e' : ↥S => ∃ pt,
      ((circleWeb m p).tail e.1 = pt ∨ (circleWeb m p).head e.1 = pt) ∧
        ((circleWeb m p).tail e'.1 = pt ∨ (circleWeb m p).head e'.1 = pt)
    choose E hE hJ using hseg (Q e.1) (hmem e)
    have hnext : ∀ j, Quot.mk R (E j) = Quot.mk R (E (next (emptyWord m) j)) := fun j =>
      Quot.sound ⟨node (emptyWord m) (next (emptyWord m) j) (Q e.1),
        .inr (by rw [hh, hJ, hE]), .inl (by rw [ht, hJ, hE])⟩
    have hall : ∀ j, Quot.mk R (E j) = Quot.mk R (E 0) := by
      intro j
      have h0 := hnext ⟨0, by simp [turn]⟩
      have h1 := hnext ⟨1, by simp [turn]⟩
      have h2 := hnext ⟨2, by simp [turn]⟩
      have h4 := hnext ⟨4, by simp [turn]⟩
      fin_cases j
      · rfl
      · exact h0.symm
      · exact (h0.trans h1).symm
      · exact ((h0.trans h1).trans h2).symm
      · exact h4
    rw [← hinj (E (J e.1)) e (hJ _) (hE _), ← hinj (E (J e'.1)) e' (hJ _) ((hE _).trans hq)]
    exact (hall _).trans (hall _).symm
  · rintro ⟨q, hq⟩
    obtain ⟨e, he, -⟩ := hseg q (Finset.mem_filter.1 hq).2 0
    exact ⟨Quot.mk _ e, Subtype.ext he⟩

/-- No point of the web is a vertex, so positive arcs cross it nowhere. -/
theorem crossings_eq_empty (hγ : (circleWeb m p).IsColouring γ) {i j : Fin N}
    (hij : i ≠ j) :
    (circleWeb m p).upCrossings γ i j = ∅ ∧ (circleWeb m p).downCrossings γ i j = ∅ := by
  have key : ∀ y w, y = w → i ∈ γ y → j ∈ γ w → False := by
    rintro y w rfl hi hj
    obtain ⟨-, q, hq, -⟩ := exists_circle_of_edge hγ y
    rw [hq] at hi hj
    have hc := card_circleColours hγ q
    have : (circleColours γ q).card ≤ 1 := by rw [hc]; split_ifs <;> omega
    exact hij (Finset.card_le_one.1 this i hi j hj)
  constructor <;> refine Set.eq_empty_iff_forall_notMem.2 ?_ <;>
    rintro pt ⟨x, y, w, -, hy, hw, hi, hj, -⟩
  · exact key y w (edge_eq_of_tail (.inl (hy.trans hw.symm))) hi hj
  · exact key y w (edge_eq_of_tail (.inr (hy.trans hw.symm))) hi hj

/-- The corners of the rectangle at a position. -/
noncomputable def circleCycle (q : Fin m) (j : Fin 5) : ℝ × ℝ := node (emptyWord m) j q

/-- The corners follow each other. -/
theorem next_five (j : Fin (turn (emptyWord m))) :
    next (emptyWord m) j = (j + 1 : Fin 5) :=
  Fin.ext (by
    rcases j with ⟨j, hj⟩
    have : j < 5 := hj
    interval_cases j <;> simp [next, turn])

/-- Of the pieces only the side itself runs along a side of a rectangle. -/
theorem sum_pieceSign_side (f : (diagram (emptyWord m)).Piece → ℤ) (q : Fin m) (j : Fin 5) :
    ∑ x, f x * (diagram (emptyWord m)).pieceSign x (circleCycle q j) (circleCycle q (j + 1)) =
      f (.inl (seg (emptyWord m) j q)) := by
  classical
  have hback : ∀ j : Fin 5, j + 1 + 1 ≠ j := by decide
  let a : Fin (turn (emptyWord m)) := j
  rw [Fintype.sum_eq_single (.inl (seg (emptyWord m) a q))]
  · rw [DrawnDiagram.pieceSign, pieceTail_seg, pieceHead_seg, next_five, if_pos ⟨rfl, rfl⟩, if_neg]
    · rw [sub_zero, mul_one]
    · exact fun h => node_five_ne q j h.1
  · intro x hx
    obtain ⟨i, q', rfl⟩ := exists_piece_seg x
    rw [DrawnDiagram.pieceSign, pieceTail_seg, pieceHead_seg, if_neg, if_neg, sub_self, mul_zero]
    · rintro ⟨h₁, h₂⟩
      rw [next_five] at h₂
      have e₁ : (i : Fin 5) = j + 1 := (node_inj (emptyWord m) (j' := (j + 1 : Fin 5)) h₁).1
      have e₂ : (i + 1 : Fin 5) = j :=
        (node_inj (emptyWord m) (j := (i + 1 : Fin 5)) (j' := j) h₂).1
      exact hback j (e₁ ▸ e₂)
    · rintro ⟨h₁, -⟩
      obtain ⟨e₁, e₂⟩ := node_inj (emptyWord m) (j' := a) h₁
      exact hx (by rw [e₁, e₂])

/-- The flow along the rectangle at a position. -/
theorem netFlow_circleWeb (p : ℕ) (q : Fin m) (j : Fin 5) :
    (circleWeb m p).netFlow (circleCycle q j) (circleCycle q (j + 1)) =
      if (q : ℕ) < p then 1 else 0 := by
  classical
  rw [circleWeb, DrawnDiagram.netFlow_pieceWeb]
  refine (sum_pieceSign_side (fun x => (circleThickness p x : ℤ)) q j).trans ?_
  simp [circleThickness]

open Classical in
/-- A pigment runs along the rectangles that have it. -/
theorem pigmentFlow_circleWeb (hγ : (circleWeb m p).IsColouring γ) (i : Fin N) (q : Fin m)
    (j : Fin 5) :
    (circleWeb m p).pigmentFlow γ i (circleCycle q j) (circleCycle q (j + 1)) =
      if i ∈ circleColours γ q then 1 else 0 := by
  refine (DrawnDiagram.pigmentFlow_pieceWeb (isThinning_circles p) γ i _ _).trans ?_
  rw [sum_pieceSign_side (fun x => if i ∈ (diagram (emptyWord m)).webColour (circleThickness p) γ x
    then (1 : ℤ) else 0) q j, webColour_seg hγ]

/-- **The step round the next rectangle.** -/
theorem isCycleStep_circle (q : Fin m) :
    IsCycleStep (circleWeb m q) (circleWeb m (q + 1)) 1 (circleCycle q) true := by
  classical
  have hnext : ∀ j : Fin 5, next (emptyWord m) j = (j + 1 : Fin 5) := next_five
  have hsupp : ∀ x : Fin (circleWeb m q).numEdges ⊕ Fin (circleWeb m (q + 1)).numEdges,
      ∃ (j : Fin (turn (emptyWord m))) (q' : Fin m),
      (x.isLeft → (q' : ℕ) < q) ∧
      unionTail _ _ x = node (emptyWord m) j q' ∧
        unionHead _ _ x = node (emptyWord m) (next (emptyWord m) j) q' := by
    rintro (e | e) <;> obtain ⟨j, q', hq, -, ht, hh⟩ := exists_seg_of_edge e
    exacts [⟨j, q', fun _ => hq, ht, hh⟩, ⟨j, q', by simp, ht, hh⟩]
  refine ⟨Nat.one_pos, by norm_num, fun a b h => (node_inj _ h).1, fun a b => ?_, fun x y => ?_,
    fun j z hz hz' hjoin => ?_, fun pt => ?_⟩
  · rw [circleWeb, circleWeb, DrawnDiagram.netFlow_pieceWeb, DrawnDiagram.netFlow_pieceWeb]
    have hdiff : ∀ x, (circleThickness (q + 1) x : ℤ) =
        circleThickness q x + if piecePosition x = q then 1 else 0 := fun x => by
      simp only [circleThickness, Fin.ext_iff]
      split_ifs <;> omega
    simp only [hdiff, add_mul, Finset.sum_add_distrib, Nat.cast_one, one_mul]
    congr 1
    let c : Fin 5 → (diagram (emptyWord m)).Piece := fun j => .inl (seg (emptyWord m) j q)
    have hc : Function.Injective c := fun a b h =>
      (Prod.ext_iff.1 (finProdFinEquiv.injective (Sum.inl_injective h))).1
    rw [← Fintype.sum_of_injective c hc (fun j =>
        (if node (emptyWord m) j q = a ∧ node (emptyWord m) (j + 1 : Fin 5) q = b then (1 : ℤ)
          else 0) - if node (emptyWord m) j q = b ∧ node (emptyWord m) (j + 1 : Fin 5) q = a then 1
          else 0) _ ?_ ?_]
    · rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
      rfl
    · intro x hx
      obtain ⟨j, q', rfl⟩ := exists_piece_seg x
      rw [piecePosition_seg, if_neg fun h => hx ⟨j, by rw [h]⟩, zero_mul]
    · intro j
      simp only [c, piecePosition_seg, if_true, one_mul, pieceTail_seg, pieceHead_seg, hnext]
  · obtain ⟨j, q₁, -, hx₁, hx₂⟩ := hsupp x
    obtain ⟨j', q₂, -, hy₁, hy₂⟩ := hsupp y
    rw [hx₁, hx₂, hy₁, hy₂]
    rcases eq_or_ne (j, q₁) (j', q₂) with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .inl rfl
    · refine .inr ?_
      have := (diagram (emptyWord m)).piece_meet (circleState m)
        (x := .inl (seg (emptyWord m) j q₁)) (y := .inl (seg (emptyWord m) j' q₂))
        (fun e => h (finProdFinEquiv.injective (Sum.inl_injective e)))
        (by rw [pieceThickness_eq_one]; exact one_ne_zero)
        (by rw [pieceThickness_eq_one]; exact one_ne_zero)
      rwa [pieceTail_seg, pieceTail_seg, pieceHead_seg, pieceHead_seg] at this
  · exfalso
    obtain ⟨x, hx⟩ : ∃ x : Fin (circleWeb m q).numEdges ⊕ Fin (circleWeb m (q + 1)).numEdges,
        (unionTail _ _ x = circleCycle q j ∧ unionHead _ _ x = z) ∨
          (unionTail _ _ x = z ∧ unionHead _ _ x = circleCycle q j) := by
      rcases hjoin with ⟨e, he⟩ | ⟨e, he⟩ <;> unfold PlaneWeb.farEnd at he <;>
        split_ifs at he with h
      exacts [⟨.inl e.1, .inl ⟨h, he⟩⟩, ⟨.inl e.1, .inr ⟨he, e.2.resolve_left h⟩⟩,
        ⟨.inr e.1, .inl ⟨h, he⟩⟩, ⟨.inr e.1, .inr ⟨he, e.2.resolve_left h⟩⟩]
    obtain ⟨j', q', -, h₁, h₂⟩ := hsupp x
    rw [h₁, h₂] at hx
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨rfl, rfl⟩ := node_inj _ (h.trans rfl : node (emptyWord m) j' q' =
        node (emptyWord m) j q)
      exact hz (by rw [← h', circleCycle, hnext])
    · obtain ⟨h3, rfl⟩ := node_inj _ (h'.trans rfl :
        node (emptyWord m) (next (emptyWord m) j') q' = node (emptyWord m) j q)
      rw [hnext] at h3
      exact hz' (by rw [← h, circleCycle, ← h3, add_sub_cancel_right])
  · rcases Set.eq_empty_or_nonempty {z | ∃ x : Fin (circleWeb m q).numEdges ⊕
        Fin (circleWeb m (q + 1)).numEdges,
        (unionTail _ _ x = pt ∧ unionHead _ _ x = z) ∨
          (unionTail _ _ x = z ∧ unionHead _ _ x = pt)} with h | ⟨z, hz⟩
    · rw [h, Set.ncard_empty]
      omega
    obtain ⟨j, q', rfl⟩ : ∃ (j : Fin 5) (q' : Fin m), node (emptyWord m) j q' = pt := by
      obtain ⟨x, hx⟩ := hz
      obtain ⟨j', q', -, h₁, h₂⟩ := hsupp x
      rcases hx with ⟨h, -⟩ | ⟨-, h⟩
      exacts [⟨j', q', h₁.symm.trans h⟩, ⟨_, q', h₂.symm.trans h⟩]
    refine (Set.ncard_le_ncard (t := {node (emptyWord m) (j + 1 : Fin 5) q',
      node (emptyWord m) (j - 1 : Fin 5) q'}) ?_).trans ((Set.ncard_insert_le _ _).trans (by simp))
    rintro z ⟨x, hx⟩
    obtain ⟨j', q'', -, h₁, h₂⟩ := hsupp x
    rw [h₁, h₂] at hx
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨h3, rfl⟩ := node_inj _ h
      exact .inl (by rw [← h', hnext, h3])
    · obtain ⟨h3, rfl⟩ := node_inj _ h'
      rw [hnext] at h3
      exact .inr (Set.mem_singleton_iff.2 (by rw [← h, ← h3, add_sub_cancel_right]))

end BraidDrawing

end GlFoam
