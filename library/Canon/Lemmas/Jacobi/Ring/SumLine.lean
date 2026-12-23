/-
Lists of pieces and a diagram of one line, shuffled along it.
-/
import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.Jacobi.Ring.SumSlide
import Canon.Lemmas.Jacobi.Strands.Holonomy
import Canon.Lemmas.Jacobi.Strands.StrandSplit

/-!
# Pieces and a diagram of one line

A list of pieces is a diagram on one line with the strands of its legs given, the pieces one after
another.  Put next to a diagram of one line and ordered along the line by the parameters of the
pieces and of the legs, its lifts, with all strands for the legs of that diagram, add up to the
product of the pieces times the parallels of that diagram, whatever the parameters.

## Main definitions

* `Jacobi.ThinRing.pieceLine`, `Jacobi.ThinRing.pieceColour`, `Jacobi.ThinRing.pieceIndex`:
  the diagram of a list, the strands, and the number of the piece.
* `Jacobi.ThinRing.mergedLegs`: the order along the line.

## Main result

* `Jacobi.ThinRing.sum_liftLegs_mergedLegs`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.ThinRing

open TangleDiagram TangleSpace Strands

variable {n : ℕ}

/-- A piece as a diagram of one line. -/
def pieceOnLine (P : Piece n) : TangleDiagram Unit where
  V := Fin P.t
  L := Fin (P.s + 1)
  graph := P.graph
  legs _ := List.finRange (P.s + 1)
  legs_nodup _ := List.nodup_finRange _
  legs_disjoint x y h := absurd (Subsingleton.elim x y) h
  legs_cover l := ⟨(), List.mem_finRange l⟩
  linked_leg _ := ⟨0, P.connected _⟩

/-- A list of pieces as a diagram of one line. -/
def pieceLine : List (Piece n) → TangleDiagram Unit
  | [] => empty Unit
  | P :: Q => (pieceOnLine P).stack (pieceLine Q)

/-- The strands of the legs of a list of pieces. -/
def pieceColour : (Q : List (Piece n)) → (pieceLine Q).L → Fin n
  | [] => fun l => Empty.elim l
  | P :: Q => Sum.elim P.col (pieceColour Q)

/-- The number of the piece of a vertex of a list of pieces. -/
def pieceIndex : (Q : List (Piece n)) → (pieceLine Q).V ⊕ (pieceLine Q).L → Fin Q.length
  | [] => Sum.elim (fun v => Empty.elim v) fun l => Empty.elim l
  | _ :: Q => Sum.elim
      (Sum.elim (fun _ => 0) fun v => (pieceIndex Q (Sum.inl v)).succ)
      (Sum.elim (fun _ => 0) fun l => (pieceIndex Q (Sum.inr l)).succ)

/-- A function that is constant along the edges of both parts is so along those of their union. -/
theorem eq_of_adj_sum {V W L M α : Type*} {D : Diagram V L} {E : Diagram W M}
    (ψ : (V ⊕ W) ⊕ (L ⊕ M) → α)
    (hD : ∀ a b, D.Adj a b → ψ (Sum.map Sum.inl Sum.inl a) = ψ (Sum.map Sum.inl Sum.inl b))
    (hE : ∀ a b, E.Adj a b → ψ (Sum.map Sum.inr Sum.inr a) = ψ (Sum.map Sum.inr Sum.inr b))
    {a b : (V ⊕ W) ⊕ (L ⊕ M)} (h : (D.sum E).Adj a b) : ψ a = ψ b := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨y | y, rfl⟩ := (Diagram.sumEquiv V W L M).surjective x
  · rw [Diagram.sum_pair_inl, Diagram.vertexOf_sumEquiv_inl, Diagram.vertexOf_sumEquiv_inl]
    exact hD _ _ (D.adj_pair y)
  · rw [Diagram.sum_pair_inr, Diagram.vertexOf_sumEquiv_inr, Diagram.vertexOf_sumEquiv_inr]
    exact hE _ _ (E.adj_pair y)

/-- An edge stays in a piece. -/
theorem pieceIndex_adj : ∀ (Q : List (Piece n)) {a b}, (pieceLine Q).graph.Adj a b →
    pieceIndex Q a = pieceIndex Q b
  | [], a, _, _ => by rcases a with v | l <;> exact Empty.elim ‹_›
  | _ :: Q, _, _, h => by
    refine eq_of_adj_sum (pieceIndex (_ :: Q)) (fun a b _ => ?_) (fun a b hab => ?_) h
    · rcases a with a | a <;> rcases b with b | b <;> rfl
    · have e := congrArg Fin.succ (pieceIndex_adj Q hab)
      rcases a with a | a <;> rcases b with b | b <;> exact e

/-- The legs of a list come piece by piece. -/
theorem pairwise_pieceIndex : ∀ Q : List (Piece n), ((pieceLine Q).legs ()).Pairwise
    fun x y => pieceIndex Q (Sum.inr x) ≤ pieceIndex Q (Sum.inr y)
  | [] => List.Pairwise.nil
  | P :: Q => by
    change (((pieceOnLine P).legs ()).map Sum.inl ++ ((pieceLine Q).legs ()).map Sum.inr).Pairwise _
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl)
    · exact List.pairwise_map.mpr ((pairwise_pieceIndex Q).imp fun h => Fin.succ_le_succ_iff.mpr h)
    · intro x hx y _
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
      exact Fin.zero_le _

variable (Q : List (Piece n)) (M : TangleDiagram Unit)

/-- The parameter of a leg: that of its piece, or its own. -/
def legKey (τ : Fin Q.length → ℝ) (u : M.L → ℝ) : ((pieceLine Q).stack M).L → ℝ :=
  Sum.elim (fun l => τ (pieceIndex Q (Sum.inr l))) u

/-- The legs of pieces and of a diagram of one line in the order of their parameters. -/
def mergedLegs (τ : Fin Q.length → ℝ) (u : M.L → ℝ) : List ((pieceLine Q).stack M).L :=
  (((pieceLine Q).legs ()).map Sum.inl).merge ((M.legs ()).map Sum.inr)
    fun x y => decide (legKey Q M τ u x ≤ legKey Q M τ u y)

theorem mergedLegs_perm (τ : Fin Q.length → ℝ) (u : M.L → ℝ) :
    (mergedLegs Q M τ u).Perm (((pieceLine Q).stack M).legs ()) :=
  List.merge_perm_append _

variable (k : Type*) [CommRing k]

/-- The legs of a lift of a stack. -/
theorem liftLegs_stack (D E : TangleDiagram Unit) (f : D.L → Fin n) (g : E.L → Fin n) :
    (D.stack E).liftLegs (Sum.elim f g) = (D.liftLegs f).stack (E.liftLegs g) := by
  refine mk_legs_congr _ (funext fun j => ?_) ..
  change ((D.legs ()).map Sum.inl ++ (E.legs ()).map Sum.inr).filter _ =
    ((D.legs ()).filter fun l => f l = j).map Sum.inl ++
      ((E.legs ()).filter fun l => g l = j).map Sum.inr
  exact (List.filter_append _ _).trans (congrArg₂ (· ++ ·) List.filter_map List.filter_map)

/-- The lift of a list of pieces to its strands is the product of the pieces. -/
theorem of_liftLegs_pieceLine : ∀ Q : List (Piece n),
    of k (fun _ : Fin n => SiteKind.interval) ((pieceLine Q).liftLegs (pieceColour Q)) =
      (Q.map fun P => of k _ P.diagram).prod
  | [] => by
    rw [List.map_nil, List.prod_nil]
    refine congrArg (of k _) ?_
    exact mk_legs_congr _ (funext fun _ => rfl) ..
  | P :: Q => by
    rw [List.map_cons, List.prod_cons, ← of_liftLegs_pieceLine Q]
    refine (congrArg (of k _) (liftLegs_stack (pieceOnLine P) (pieceLine Q) P.col
      (pieceColour Q))).trans ?_
    exact (stack_of_of k _ (fun _ => Or.inl rfl) _ _).symm

/-- **The shuffles of pieces with a diagram of one line.**  With the legs ordered by the
parameters, the lifts with all strands for the legs of the diagram add up to the product of the
pieces times the parallels of the diagram. -/
theorem sum_liftLegs_mergedLegs [NeZero n] (τ : Fin Q.length → ℝ) (hτ : Monotone τ)
    (u : M.L → ℝ) :
    ∑ f : M.L → Fin n, of k (fun _ : Fin n => SiteKind.interval)
        ((((pieceLine Q).stack M).setLegs () (mergedLegs Q M τ u)).liftLegs
          (Sum.elim (pieceColour Q) f)) =
      (Q.map fun P => of k _ P.diagram).prod *
        parallelStrands k n (of k (fun _ : Unit => SiteKind.interval) M) := by
  classical
  let G := (pieceLine Q).stack M
  let fixed : Set G.L := Set.range Sum.inl
  let c : G.L → Fin n := Sum.elim (pieceColour Q) fun _ => 0
  have hcol : ∀ l : List G.L, liftSum k G fixed c l = ∑ f : M.L → Fin n,
      of k _ ((G.setLegs () l).liftLegs (Sum.elim (pieceColour Q) f)) := by
    intro l
    symm
    refine Finset.sum_bij' (fun f _ => Sum.elim (pieceColour Q) f) (fun f _ => f ∘ Sum.inr)
      (fun f _ => ?_) (fun f _ => Finset.mem_univ _) (fun f _ => rfl) (fun f hf => ?_)
      fun f _ => rfl
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro _ ⟨x, rfl⟩
      rfl
    · funext x
      rcases x with x | x
      · exact ((Finset.mem_filter.mp hf).2 (Sum.inl x) ⟨x, rfl⟩).symm
      · rfl
  rw [← hcol, mergedLegs]
  have h := liftSum_merge (k := k) G fixed c (legKey Q M τ u) ((M.legs ()).map Sum.inr) []
    (((pieceLine Q).legs ()).map Sum.inl) ?_ ?_ ?_ ?_ ?_
  · refine h.trans ((hcol _).trans ?_)
    have e : ∀ f : M.L → Fin n,
        (G.setLegs () (((pieceLine Q).legs ()).map Sum.inl ++ (M.legs ()).map Sum.inr)).liftLegs
            (Sum.elim (pieceColour Q) f) =
          ((pieceLine Q).liftLegs (pieceColour Q)).stack (M.liftLegs f) := fun f => by
      rw [← liftLegs_stack]
      exact mk_legs_congr _ (funext fun j => congrArg (List.filter _)
        (setLegs_legs_self G (List.Perm.refl _))) ..
    have hpar : parallelStrands k n (of k (fun _ : Unit => SiteKind.interval) M) =
        ∑ f : M.L → Fin n, of k _ (M.liftLegs f) := lift_of _ _ _ _ _ _ M
    rw [hpar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => (congrArg (of k _) (e f)).trans ?_
    rw [← of_liftLegs_pieceLine]
    exact (stack_of_of k _ (fun _ => Or.inl rfl) _ _).symm
  · exact List.Perm.refl _
  · exact List.pairwise_map.mpr ((pairwise_pieceIndex Q).imp fun h => hτ h)
  · intro x hx
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨x, rfl⟩
  · intro x hx
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hx
    rintro ⟨y, hy⟩
    exact Sum.inl_ne_inr hy
  · intro t
    let ψ : G.V ⊕ G.L → Option (Fin Q.length) := Sum.elim
      (Sum.elim (fun v => some (pieceIndex Q (Sum.inl v))) fun _ => none)
      (Sum.elim (fun l => some (pieceIndex Q (Sum.inr l))) fun _ => none)
    refine ⟨{x | ∃ i, ψ x = some i ∧ t < τ i}, fun x y hxy hx => ?_, fun l => ?_⟩
    · have e : ψ x = ψ y := by
        refine eq_of_adj_sum ψ (fun a b hab => ?_) (fun a b _ => ?_) hxy
        · have e := congrArg some (pieceIndex_adj Q hab)
          rcases a with a | a <;> rcases b with b | b <;> exact e
        · rcases a with a | a <;> rcases b with b | b <;> rfl
      simpa only [Set.mem_ofPred_eq, e] using hx
    · rcases l with l | l
      · obtain ⟨⟨⟩, hl⟩ := (pieceLine Q).legs_cover l
        refine ⟨fun ⟨i, hi, hti⟩ => ?_, fun h => ⟨_, rfl, h.2⟩⟩
        cases Option.some.inj hi
        exact ⟨List.mem_map_of_mem hl, hti⟩
      · refine ⟨fun ⟨i, hi, _⟩ => (nomatch hi), fun h => ?_⟩
        obtain ⟨x, -, hx⟩ := List.mem_map.mp h.1
        exact absurd hx Sum.inl_ne_inr

end Jacobi.ThinRing

end
