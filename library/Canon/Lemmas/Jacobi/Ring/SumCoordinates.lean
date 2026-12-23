/-
Coordinates and forms of a list of pieces on moving lines.
-/
import Canon.Lemmas.Jacobi.Ring.SumSplit
import Canon.Lemmas.Jacobi.Ring.SumWeight
import Canon.Lemmas.Jacobi.Strands.MovingLines.Basic

/-!
# A list of pieces on moving lines

The configurations of a list of pieces on moving lines have one coordinate for each half-edge.
They are the lists of configurations of the pieces, with the same volume, and the form of the union
is the product of the forms of the pieces.

## Main definitions

* `Jacobi.ThinRing.pieceRoot`, `Jacobi.ThinRing.legNumber`: the first leg of a piece and the
  number of a leg in its piece.
* `Jacobi.ThinRing.listSplit`: the configurations of the pieces.
* `Jacobi.ThinRing.listMovingPoint`, `Jacobi.ThinRing.listTails`: the points and directed edges.

## Main results

* `Jacobi.ThinRing.measurePreserving_listSplit`
* `Jacobi.ThinRing.edgeForm_pieceLine`
* `Jacobi.ThinRing.forall_mem_movingDomain_listSplit`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.ThinRing

open Diagram Strands TangleDiagram

variable {n : ℕ}

/-- The half-edges of a list of pieces. -/
abbrev LineHalfEdge (Q : List (Piece n)) : Type :=
  HalfEdge (pieceLine Q).V (pieceLine Q).L

/-- The half-edges of the first piece and of the others. -/
def consHalfEdge (P : Piece n) (Q : List (Piece n)) :
    HalfEdge (Fin P.t) (Fin (P.s + 1)) ⊕ LineHalfEdge Q ≃ LineHalfEdge (P :: Q) :=
  sumEquiv (Fin P.t) (pieceLine Q).V (Fin (P.s + 1)) (pieceLine Q).L

/-- The first leg of the piece of a vertex. -/
def pieceRoot : (Q : List (Piece n)) → (pieceLine Q).V ⊕ (pieceLine Q).L → (pieceLine Q).L
  | [] => Sum.elim (fun v => Empty.elim v) fun l => Empty.elim l
  | P :: Q => Sum.elim
      (Sum.elim (fun _ => Sum.inl (0 : Fin (P.s + 1))) fun v =>
        Sum.inr (pieceRoot Q (Sum.inl v)))
      (Sum.elim (fun _ => Sum.inl (0 : Fin (P.s + 1))) fun l =>
        Sum.inr (pieceRoot Q (Sum.inr l)))

/-- The number of a leg in its piece. -/
def legNumber : (Q : List (Piece n)) → (pieceLine Q).L → ℕ
  | [] => fun l => Empty.elim l
  | P :: Q => Sum.elim (fun l : Fin (P.s + 1) => (l : ℕ)) (legNumber Q)

/-- The first leg is in the piece of the vertex and is its own first leg. -/
theorem pieceIndex_pieceRoot : ∀ (Q : List (Piece n)) v,
    pieceIndex Q (Sum.inr (pieceRoot Q v)) = pieceIndex Q v ∧
      pieceRoot Q (Sum.inr (pieceRoot Q v)) = pieceRoot Q v
  | [], v => by rcases v with v | l <;> exact Empty.elim ‹_›
  | _ :: Q, Sum.inl (Sum.inl _) => ⟨rfl, rfl⟩
  | _ :: Q, Sum.inl (Sum.inr v) =>
    ⟨congrArg Fin.succ (pieceIndex_pieceRoot Q _).1, congrArg Sum.inr (pieceIndex_pieceRoot Q _).2⟩
  | _ :: Q, Sum.inr (Sum.inl _) => ⟨rfl, rfl⟩
  | _ :: Q, Sum.inr (Sum.inr l) =>
    ⟨congrArg Fin.succ (pieceIndex_pieceRoot Q _).1, congrArg Sum.inr (pieceIndex_pieceRoot Q _).2⟩

/-- Vertices of one piece have one first leg, and conversely. -/
theorem pieceRoot_eq_iff : ∀ (Q : List (Piece n)) {v w},
    pieceRoot Q v = pieceRoot Q w ↔ pieceIndex Q v = pieceIndex Q w
  | [], v, _ => by rcases v with v | l <;> exact Empty.elim ‹_›
  | _ :: Q, v, w => by
    rcases v with (v | v) | (v | v) <;> rcases w with (w | w) | (w | w)
    all_goals first
      | exact iff_of_true rfl rfl
      | exact iff_of_false Sum.inl_ne_inr (Fin.succ_ne_zero _).symm
      | exact iff_of_false Sum.inr_ne_inl (Fin.succ_ne_zero _)
      | exact (Iff.trans ⟨fun h => Sum.inr_injective h, congrArg Sum.inr⟩ (pieceRoot_eq_iff Q)).trans
          Fin.succ_inj.symm

/-- The legs of a piece stand in the order of their numbers. -/
theorem pairwise_legNumber : ∀ Q : List (Piece n), ((pieceLine Q).legs ()).Pairwise fun l l' =>
    pieceIndex Q (Sum.inr l) = pieceIndex Q (Sum.inr l') → legNumber Q l < legNumber Q l'
  | [] => List.Pairwise.nil
  | P :: Q => by
    change ((List.finRange (P.s + 1)).map Sum.inl ++
      ((pieceLine Q).legs ()).map Sum.inr).Pairwise _
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.pairwise_map.mpr ?_
      refine (List.pairwise_lt_finRange (P.s + 1)).imp ?_
      exact fun {a b} h _ => Fin.lt_def.1 h
    · exact List.pairwise_map.mpr ((pairwise_legNumber Q).imp fun h e => h (Fin.succ_inj.mp e))
    · intro x hx y hy e
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hy
      exact absurd e.symm (Fin.succ_ne_zero _)

/-- Every piece has a second vertex beside each of its vertices. -/
theorem exists_ne_pieceIndex_eq : ∀ (Q : List (Piece n)) v,
    ∃ w, w ≠ v ∧ pieceIndex Q w = pieceIndex Q v
  | [], v => by rcases v with v | l <;> exact Empty.elim ‹_›
  | P :: Q, v => by
    have hrest : ∀ v', v = Sum.map Sum.inr Sum.inr v' →
        ∃ w, w ≠ v ∧ pieceIndex (P :: Q) w = pieceIndex (P :: Q) v := fun v' hv => by
      obtain ⟨w, hw, e⟩ := exists_ne_pieceIndex_eq Q v'
      refine ⟨Sum.map Sum.inr Sum.inr w, fun h => hw ?_, ?_⟩
      · exact Function.Injective.sumMap Sum.inr_injective Sum.inr_injective (h.trans hv)
      · subst hv
        rcases w with w | w <;> rcases v' with v' | v' <;> exact congrArg Fin.succ e
    rcases v with (v | v) | (v | v)
    · exact ⟨Sum.inr (Sum.inl (0 : Fin (P.s + 1))), Sum.inr_ne_inl, rfl⟩
    · exact hrest (Sum.inl v) rfl
    · rcases eq_or_ne P.s 0 with hs | hs
      · have ht : 0 < P.t := by
          have := P.two_mul_degree
          omega
        exact ⟨Sum.inl (Sum.inl ⟨0, ht⟩), Sum.inl_ne_inr, rfl⟩
      · have : Nontrivial (Fin (P.s + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
        obtain ⟨w, hw⟩ : ∃ w : Fin (P.s + 1), w ≠ v := exists_ne (α := Fin (P.s + 1)) v
        exact ⟨Sum.inr (Sum.inl w), fun h => hw (Sum.inl_injective (Sum.inr_injective h)), rfl⟩
    · exact hrest (Sum.inr v) rfl

/-! ### Coordinates -/

/-- The configurations of the pieces of a configuration of the list. -/
def listSplit : (Q : List (Piece n)) →
    (LineHalfEdge Q → ℝ) ≃ᵐ ListPoint (fun P : Piece n => Coord P.t (P.s + 1)) Q
  | [] =>
    have : IsEmpty (LineHalfEdge ([] : List (Piece n))) :=
      ⟨fun h => by rcases h with ⟨v, _⟩ | l <;> exact Empty.elim ‹_›⟩
    have : IsEmpty (Fin ([] : List (Piece n)).length) := inferInstanceAs (IsEmpty (Fin 0))
    MeasurableEquiv.ofUniqueOfUnique _ _
  | P :: Q =>
    ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) (consHalfEdge P Q).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)).trans
      (((MeasurableEquiv.refl _).prodCongr (listSplit Q)).trans
        (MeasurableEquiv.piFinSuccAbove
          (fun i : Fin (Q.length + 1) => Coord ((P :: Q).get i).t (((P :: Q).get i).s + 1)) 0).symm)

theorem measurePreserving_listSplit : ∀ Q : List (Piece n), MeasurePreserving (listSplit Q)
  | [] => by
    have : IsEmpty (LineHalfEdge ([] : List (Piece n))) :=
      ⟨fun h => by rcases h with ⟨v, _⟩ | l <;> exact Empty.elim ‹_›⟩
    have : IsEmpty (Fin ([] : List (Piece n)).length) := inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨(listSplit []).measurable, ?_⟩
    rw [volume_pi, volume_pi, Measure.pi_of_empty (x := isEmptyElim),
      Measure.pi_of_empty (x := isEmptyElim), Measure.map_dirac' (listSplit []).measurable]
    exact congrArg Measure.dirac (Subsingleton.elim _ _)
  | P :: Q =>
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (consHalfEdge P Q).symm).trans
      (measurePreserving_sumPiEquivProdPi fun _ => volume)).trans
      (((MeasurePreserving.id volume).prod (measurePreserving_listSplit Q)).trans
        (volume_preserving_piFinSuccAbove
          (fun i : Fin (Q.length + 1) => Coord ((P :: Q).get i).t (((P :: Q).get i).s + 1)) 0).symm)

theorem listSplit_cons (P : Piece n) (Q : List (Piece n)) (u : LineHalfEdge (P :: Q) → ℝ) :
    listSplit (P :: Q) u = Fin.insertNth (α := fun i : Fin (Q.length + 1) =>
        Coord ((P :: Q).get i).t (((P :: Q).get i).s + 1)) 0
      (fun h => u (consHalfEdge P Q (Sum.inl h)))
      (listSplit Q fun h => u (consHalfEdge P Q (Sum.inr h))) := by
  have key : ∀ b, MeasurableEquiv.piCongrLeft (fun _ => ℝ) (consHalfEdge P Q).symm u b =
      u (consHalfEdge P Q b) := fun b => by
    conv_lhs => rw [← (consHalfEdge P Q).symm_apply_apply b]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) _ u _
  have h0 : (fun h => MeasurableEquiv.piCongrLeft (fun _ => ℝ) (consHalfEdge P Q).symm u
      (Sum.inl h)) = fun h => u (consHalfEdge P Q (Sum.inl h)) := funext fun h => key _
  have h1 : (fun h => MeasurableEquiv.piCongrLeft (fun _ => ℝ) (consHalfEdge P Q).symm u
      (Sum.inr h)) = fun h => u (consHalfEdge P Q (Sum.inr h)) := funext fun h => key _
  refine Eq.trans ?_ (congrArg₂ (fun a b => Fin.insertNth (α := fun i : Fin (Q.length + 1) =>
    Coord ((P :: Q).get i).t (((P :: Q).get i).s + 1)) 0 a (listSplit Q b)) h0 h1)
  rfl

theorem listSplit_cons_zero (P : Piece n) (Q : List (Piece n))
    (u : LineHalfEdge (P :: Q) → ℝ) :
    listSplit (P :: Q) u (0 : Fin (Q.length + 1)) =
      fun h => u (consHalfEdge P Q (Sum.inl h)) :=
  (congrFun (listSplit_cons P Q u) _).trans (Fin.insertNth_apply_same ..)

theorem listSplit_cons_succ (P : Piece n) (Q : List (Piece n))
    (u : LineHalfEdge (P :: Q) → ℝ) (i : Fin Q.length) :
    listSplit (P :: Q) u i.succ = listSplit Q (fun h => u (consHalfEdge P Q (Sum.inr h))) i := by
  refine (congrFun (listSplit_cons P Q u) _).trans ?_
  exact Fin.insertNth_apply_succAbove (α := fun i : Fin (Q.length + 1) =>
    Coord ((P :: Q).get i).t (((P :: Q).get i).s + 1)) 0 _ _ i

/-- The parameter of a piece is the coordinate of its first leg. -/
theorem parameters_listSplit : ∀ (Q : List (Piece n)) (u : LineHalfEdge Q → ℝ) v,
    parameters (fun P => movingPieceParameter P) Q (listSplit Q u) (pieceIndex Q v) =
      u (Sum.inr (pieceRoot Q v))
  | [], _, v => by rcases v with v | l <;> exact Empty.elim ‹_›
  | P :: Q, u, v => by
    have h := parameters_listSplit Q fun h => u (consHalfEdge P Q (Sum.inr h))
    rcases v with (v | v) | (v | v)
    · exact congrFun (listSplit_cons_zero P Q u) (Sum.inr (0 : Fin (P.s + 1)))
    · exact (congrArg (movingPieceParameter _) (listSplit_cons_succ P Q u _)).trans (h (Sum.inl v))
    · exact congrFun (listSplit_cons_zero P Q u) (Sum.inr (0 : Fin (P.s + 1)))
    · exact (congrArg (movingPieceParameter _) (listSplit_cons_succ P Q u _)).trans (h (Sum.inr v))

/-! ### Forms -/

variable (T : ℝ → Convergence.Space) (A : Fin n → ℝ → Convergence.Space)

/-- The height of a leg of a list over the first leg of its piece. -/
def listHeight (Q : List (Piece n)) (u : LineHalfEdge Q → ℝ) (l : (pieceLine Q).L) : ℝ :=
  if l = pieceRoot Q (Sum.inr l) then 0 else u (Sum.inr l)

/-- The points of the vertices of a list on the moving lines. -/
def listMovingPoint (Q : List (Piece n)) (u : LineHalfEdge Q → ℝ) :
    (pieceLine Q).V ⊕ (pieceLine Q).L → Convergence.Space :=
  Sum.elim (fun a => WithLp.toLp 2 fun i => u (Sum.inl (a, i))) fun l =>
    A (pieceColour Q l) (u (Sum.inr (pieceRoot Q (Sum.inr l)))) +
      listHeight Q u l • T (u (Sum.inr (pieceRoot Q (Sum.inr l))))

/-- One half of every edge of a list. -/
def listTails : (Q : List (Piece n)) → Finset (LineHalfEdge Q)
  | [] => ∅
  | P :: Q => (P.graph.edgeTails.disjSum (listTails Q)).map (consHalfEdge P Q).toEmbedding

theorem isEdgeDirection_listTails : ∀ Q : List (Piece n),
    (pieceLine Q).graph.IsEdgeDirection (listTails Q)
  | [] => fun h => by rcases h with ⟨v, _⟩ | l <;> exact Empty.elim ‹_›
  | P :: Q => isEdgeDirection_sum (Invariance.isEdgeDirection_edgeTails P.graph)
      (isEdgeDirection_listTails Q)

theorem listHeight_cons_inl (P : Piece n) (Q : List (Piece n)) (u : LineHalfEdge (P :: Q) → ℝ)
    (l : Fin (P.s + 1)) : listHeight (P :: Q) u (Sum.inl l) =
      height 0 l fun h => u (consHalfEdge P Q (Sum.inl h)) := by
  rcases eq_or_ne l 0 with rfl | h
  · rw [height, if_pos rfl]
    exact if_pos rfl
  · rw [height, if_neg h]
    exact if_neg fun e => h (Sum.inl_injective e)

theorem listHeight_cons_inr (P : Piece n) (Q : List (Piece n)) (u : LineHalfEdge (P :: Q) → ℝ)
    (l : (pieceLine Q).L) : listHeight (P :: Q) u (Sum.inr l) =
      listHeight Q (fun h => u (consHalfEdge P Q (Sum.inr h))) l := by
  by_cases h : l = pieceRoot Q (Sum.inr l)
  · exact (if_pos (congrArg Sum.inr h)).trans (if_pos h).symm
  · exact (if_neg fun e => h (Sum.inr_injective e)).trans (if_neg h).symm

theorem listMovingPoint_cons_inl (P : Piece n) (Q : List (Piece n))
    (u : LineHalfEdge (P :: Q) → ℝ) (v : Fin P.t ⊕ Fin (P.s + 1)) :
    listMovingPoint T A (P :: Q) u (Sum.map Sum.inl Sum.inl v) =
      movingPoint T A P.col 0 (fun h => u (consHalfEdge P Q (Sum.inl h))) v := by
  rcases v with v | l
  · rfl
  · exact congrArg (fun c : ℝ => A (P.col l) _ + c • T _) (listHeight_cons_inl P Q u l)

theorem listMovingPoint_cons_inr (P : Piece n) (Q : List (Piece n))
    (u : LineHalfEdge (P :: Q) → ℝ) (v : (pieceLine Q).V ⊕ (pieceLine Q).L) :
    listMovingPoint T A (P :: Q) u (Sum.map Sum.inr Sum.inr v) =
      listMovingPoint T A Q (fun h => u (consHalfEdge P Q (Sum.inr h))) v := by
  rcases v with v | v
  · rfl
  · exact congrArg (fun c : ℝ => A (pieceColour Q v) _ + c • T _) (listHeight_cons_inr P Q u v)

variable {T A} (hT : Differentiable ℝ T) (hA : ∀ i, Differentiable ℝ (A i))
include hT hA

theorem differentiable_listMovingPoint (Q : List (Piece n)) :
    Differentiable ℝ (listMovingPoint T A Q) := by
  refine differentiable_pi.2 fun v => ?_
  rcases v with v | l
  · exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.differentiable.comp
      (differentiable_pi.2 fun i => differentiable_apply _)
  · have hr : Differentiable ℝ fun u : LineHalfEdge Q → ℝ =>
        u (Sum.inr (pieceRoot Q (Sum.inr l))) := differentiable_apply _
    have hh : Differentiable ℝ fun u : LineHalfEdge Q → ℝ => listHeight Q u l := by
      unfold listHeight
      split_ifs
      · exact differentiable_const _
      · exact differentiable_apply _
    exact ((hA _).comp hr).add (hh.smul (hT.comp hr))

theorem differentiable_movingPoint {t' s' : ℕ} (c : Fin s' → Fin n) (root : Fin s') :
    Differentiable ℝ (movingPoint (t := t') T A c root) := by
  refine differentiable_pi.2 fun v => ?_
  rcases v with v | l
  · exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.differentiable.comp
      (differentiable_pi.2 fun i => differentiable_apply _)
  · have hh : Differentiable ℝ fun x : Coord t' s' => height root l x := by
      unfold height
      split_ifs
      · exact differentiable_const _
      · exact differentiable_apply _
    exact ((hA _).comp (differentiable_apply _)).add (hh.smul (hT.comp (differentiable_apply _)))

theorem fderiv_listMovingPoint_cons_inl (P : Piece n) (Q : List (Piece n))
    (u x : LineHalfEdge (P :: Q) → ℝ) (v : Fin P.t ⊕ Fin (P.s + 1)) :
    fderiv ℝ (listMovingPoint T A (P :: Q)) u x (Sum.map Sum.inl Sum.inl v) =
      fderiv ℝ (movingPoint T A P.col 0) (fun h => u (consHalfEdge P Q (Sum.inl h)))
        (fun h => x (consHalfEdge P Q (Sum.inl h))) v := by
  let pl : (LineHalfEdge (P :: Q) → ℝ) →L[ℝ] Coord P.t (P.s + 1) :=
    ContinuousLinearMap.pi fun h => ContinuousLinearMap.proj (consHalfEdge P Q (Sum.inl h))
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Convergence.Space) v).hasFDerivAt.comp
    (pl u) (differentiable_movingPoint hT hA P.col 0 (pl u)).hasFDerivAt).comp u pl.hasFDerivAt
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Convergence.Space)
    (Sum.map Sum.inl Sum.inl v : (pieceLine (P :: Q)).V ⊕ (pieceLine (P :: Q)).L)).hasFDerivAt.comp
      u (differentiable_listMovingPoint hT hA (P :: Q) u).hasFDerivAt
  exact DFunLike.congr_fun (h2.unique (h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => listMovingPoint_cons_inl T A P Q y v))) x

theorem fderiv_listMovingPoint_cons_inr (P : Piece n) (Q : List (Piece n))
    (u x : LineHalfEdge (P :: Q) → ℝ) (v : (pieceLine Q).V ⊕ (pieceLine Q).L) :
    fderiv ℝ (listMovingPoint T A (P :: Q)) u x (Sum.map Sum.inr Sum.inr v) =
      fderiv ℝ (listMovingPoint T A Q) (fun h => u (consHalfEdge P Q (Sum.inr h)))
        (fun h => x (consHalfEdge P Q (Sum.inr h))) v := by
  let pr : (LineHalfEdge (P :: Q) → ℝ) →L[ℝ] (LineHalfEdge Q → ℝ) :=
    ContinuousLinearMap.pi fun h => ContinuousLinearMap.proj (consHalfEdge P Q (Sum.inr h))
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Convergence.Space) v).hasFDerivAt.comp
    (pr u) (differentiable_listMovingPoint hT hA Q (pr u)).hasFDerivAt).comp u pr.hasFDerivAt
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Convergence.Space)
    (Sum.map Sum.inr Sum.inr v : (pieceLine (P :: Q)).V ⊕ (pieceLine (P :: Q)).L)).hasFDerivAt.comp
      u (differentiable_listMovingPoint hT hA (P :: Q) u).hasFDerivAt
  exact DFunLike.congr_fun (h2.unique (h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => listMovingPoint_cons_inr T A P Q y v))) x

/-- **The form of a list is the product of the forms of its pieces.** -/
theorem edgeForm_pieceLine : ∀ (Q : List (Piece n)) (u : LineHalfEdge Q → ℝ),
    edgeForm (pieceLine Q).graph (listTails Q) (listMovingPoint T A Q u)
        (fun h => fderiv ℝ (listMovingPoint T A Q) u (Pi.single h 1)) =
      ∏ i, movingDensity T A (Q.get i).col 0 (Q.get i).graph (listSplit Q u i)
  | [], u => by
    have : IsEmpty (LineHalfEdge ([] : List (Piece n))) :=
      ⟨fun h => by rcases h with ⟨v, _⟩ | l <;> exact Empty.elim ‹_›⟩
    have : IsEmpty (Fin ([] : List (Piece n)).length) := inferInstanceAs (IsEmpty (Fin 0))
    simp [edgeForm, listTails]
  | P :: Q, u => by
    have hw : ∀ h (v : Fin P.t ⊕ Fin (P.s + 1)), fderiv ℝ (listMovingPoint T A (P :: Q)) u
        (Pi.single (consHalfEdge P Q (Sum.inr h)) 1) (Sum.map Sum.inl Sum.inl v) = 0 := fun h v => by
      rw [fderiv_listMovingPoint_cons_inl hT hA,
        show (fun k => (Pi.single (consHalfEdge P Q (Sum.inr h)) 1 : LineHalfEdge (P :: Q) → ℝ)
          (consHalfEdge P Q (Sum.inl k))) = 0 from funext fun k => by simp, map_zero]
      rfl
    have hl : ∀ h (v : Fin P.t ⊕ Fin (P.s + 1)), fderiv ℝ (listMovingPoint T A (P :: Q)) u
        (Pi.single (consHalfEdge P Q (Sum.inl h)) 1) (Sum.map Sum.inl Sum.inl v) =
          fderiv ℝ (movingPoint T A P.col 0) (fun k => u (consHalfEdge P Q (Sum.inl k)))
            (Pi.single h 1) v := fun h v => by
      rw [fderiv_listMovingPoint_cons_inl hT hA,
        show (fun k => (Pi.single (consHalfEdge P Q (Sum.inl h)) 1 : LineHalfEdge (P :: Q) → ℝ)
          (consHalfEdge P Q (Sum.inl k))) = Pi.single h 1 from
            funext fun k => by simp [Pi.single_apply]]
    have hr : ∀ h (v : (pieceLine Q).V ⊕ (pieceLine Q).L),
        fderiv ℝ (listMovingPoint T A (P :: Q)) u
          (Pi.single (consHalfEdge P Q (Sum.inr h)) 1) (Sum.map Sum.inr Sum.inr v) =
          fderiv ℝ (listMovingPoint T A Q) (fun k => u (consHalfEdge P Q (Sum.inr k)))
            (Pi.single h 1) v := fun h v => by
      rw [fderiv_listMovingPoint_cons_inr hT hA,
        show (fun k => (Pi.single (consHalfEdge P Q (Sum.inr h)) 1 : LineHalfEdge (P :: Q) → ℝ)
          (consHalfEdge P Q (Sum.inr k))) = Pi.single h 1 from
            funext fun k => by simp [Pi.single_apply]]
    refine (edgeForm_sum (Invariance.isEdgeDirection_edgeTails P.graph)
      (listMovingPoint T A (P :: Q) u)
      (fun h => fderiv ℝ (listMovingPoint T A (P :: Q)) u (Pi.single h 1)) hw).trans ?_
    refine Eq.trans ?_ (Fin.prod_univ_succ fun i : Fin (Q.length + 1) =>
      movingDensity T A ((P :: Q).get i).col 0 ((P :: Q).get i).graph
        (listSplit (P :: Q) u i)).symm
    refine congrArg₂ (· * ·) ?_ ?_
    · exact (congrArg₂ (P.graph.directionFormValue P.graph.edgeTails)
        (funext (listMovingPoint_cons_inl T A P Q u))
        (funext fun h => funext fun v => hl h v)).trans
          (congrArg (movingDensity T A P.col 0 P.graph) (listSplit_cons_zero P Q u).symm)
    · exact ((congrArg₂ (edgeForm (pieceLine Q).graph (listTails Q))
        (funext (listMovingPoint_cons_inr T A P Q u))
        (funext fun h => funext fun v => hr h v)).trans
          (edgeForm_pieceLine Q fun h => u (consHalfEdge P Q (Sum.inr h)))).trans
            (Finset.prod_congr rfl fun i _ =>
              congrArg (movingDensity T A (Q.get i).col 0 (Q.get i).graph)
                (listSplit_cons_succ P Q u i).symm)

omit hT hA

/-- The pieces are in their configurations exactly when the parameters are in the set and legs of
one piece on one line go up in their order. -/
theorem forall_mem_movingDomain_listSplit (J : Set ℝ) : ∀ (Q : List (Piece n))
    (u : LineHalfEdge Q → ℝ),
    (∀ i, listSplit Q u i ∈ movingDomain (Q.get i).col 0 J) ↔
      (∀ l : (pieceLine Q).L, u (Sum.inr (pieceRoot Q (Sum.inr l))) ∈ J) ∧
        ∀ l l', pieceIndex Q (Sum.inr l) = pieceIndex Q (Sum.inr l') →
          pieceColour Q l = pieceColour Q l' → legNumber Q l < legNumber Q l' →
            listHeight Q u l < listHeight Q u l'
  | [], u => ⟨fun _ => ⟨fun l => Empty.elim l, fun l => Empty.elim l⟩, fun _ i => i.elim0⟩
  | P :: Q, u => by
    have ih := forall_mem_movingDomain_listSplit J Q fun h => u (consHalfEdge P Q (Sum.inr h))
    refine (Fin.forall_fin_succ (P := fun i : Fin (Q.length + 1) => listSplit (P :: Q) u i ∈
      movingDomain ((P :: Q).get i).col 0 J)).trans ?_
    rw [show listSplit (P :: Q) u (0 : Fin (Q.length + 1)) = _ from listSplit_cons_zero P Q u]
    simp only [listSplit_cons_succ]
    constructor
    · rintro ⟨⟨h0, h1⟩, hrest⟩
      obtain ⟨h2, h3⟩ := ih.1 hrest
      refine ⟨?_, ?_⟩
      · rintro (l | l)
        · exact h0
        · exact h2 l
      · rintro (l | l) (l' | l') e hc hn
        · exact ((listHeight_cons_inl P Q u l).trans_lt
            (h1 l l' hc (Fin.lt_def.2 hn))).trans_eq (listHeight_cons_inl P Q u l').symm
        · exact absurd e.symm (Fin.succ_ne_zero _)
        · exact absurd e (Fin.succ_ne_zero _)
        · exact ((listHeight_cons_inr P Q u l).trans_lt
            (h3 l l' (Fin.succ_inj.mp e) hc hn)).trans_eq (listHeight_cons_inr P Q u l').symm
    · rintro ⟨h0, h1⟩
      refine ⟨⟨h0 (Sum.inl (0 : Fin (P.s + 1))), fun l l' hc hn => ?_⟩,
        ih.2 ⟨fun l => h0 (Sum.inr l), fun l l' e hc hn => ?_⟩⟩
      · exact ((listHeight_cons_inl P Q u l).symm.trans_lt
          (h1 (Sum.inl l) (Sum.inl l') rfl hc (Fin.lt_def.1 hn))).trans_eq
            (listHeight_cons_inl P Q u l')
      · exact ((listHeight_cons_inr P Q u l).symm.trans_lt
          (h1 (Sum.inr l) (Sum.inr l') (congrArg Fin.succ e) hc hn)).trans_eq
            (listHeight_cons_inr P Q u l')

end Jacobi.ThinRing

end
