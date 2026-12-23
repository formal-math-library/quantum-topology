import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.LMO.Trees

/-!
# Gluing graphs without trivalent vertices

When all legs of a graph without trivalent vertices are glued in pairs, only circles arise.
-/

namespace Published2.NegativeIntegral

open Jacobi

/-- A graph without trivalent vertices all of whose legs are glued in pairs is a union of circles,
each of which counts as the factor `δ`. -/
theorem contract_of_isEmpty {R : Type*} [CommRing R] {V L : Type*} [Fintype V] [DecidableEq V]
    [IsEmpty V] [Fintype L] [DecidableEq L] (δ : R) (D : Diagram V L) (m : L → L) (hm : ∀ l, m (m l) = l)
    (e : {l // m l = l} ≃ Empty) :
    Space.relabelLegs R e (Space.contract R δ m hm (D.cls R)) = δ ^ D.glueLoops m • 1 := by
  rw [Space.contract_cls, map_smul, Space.relabelLegs_cls, Space.one_def,
    ← Diagram.cls_relabel _ (Equiv.equivOfIsEmpty V (Fin 0))]
  congr 2
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- The graph of a strut: one edge between two legs. -/
def strutGraph : Diagram Empty (Fin 2) := SmallDiagram.strut.graph

/-- Gluing the two ends of a strut gives one circle. -/
theorem contract_strutGraph {R : Type*} [CommRing R] (δ : R) (m : Fin 2 → Fin 2)
    (hm : ∀ l, m (m l) = l) (h : ∀ l, m l ≠ l) (e : {l // m l = l} ≃ Empty) :
    Space.relabelLegs R e (Space.contract R δ m hm (strutGraph.cls R)) = δ • 1 := by
  obtain rfl : m = ![1, 0] := by
    revert m
    decide
  rw [contract_of_isEmpty, show strutGraph.glueLoops ![1, 0] = 1 by decide, pow_one]

/-- A graph without trivalent vertices is given by a matching of its legs. -/
theorem exists_eq_chords {n : ℕ} (D : Diagram (Fin 0) (Fin n)) :
    ∃ f hf hf', D = LMO.chords (n := n) f hf hf' := by
  have h : ∀ i, ∃ j, D.pair (Sum.inr i) = Sum.inr j := fun i => by
    rcases h : D.pair (Sum.inr i) with ⟨v, _⟩ | j
    exacts [v.elim0, ⟨j, rfl⟩]
  choose f hf using h
  refine ⟨f, fun i => ?_, fun i hi => D.pair_ne (Sum.inr i) (by rw [hf, hi]),
    Diagram.ext fun x => ?_⟩
  · have := D.pair_pair (Sum.inr i)
    rw [hf, hf] at this
    exact Sum.inr_injective this
  · rcases x with ⟨v, _⟩ | i
    exacts [v.elim0, hf i]

/-- The coefficient of the empty graph in the class of a graph with trivalent vertices is zero. -/
theorem aug_cls_of_nonempty {R : Type*} [CommRing R] {V : Type*} [Fintype V] [Nonempty V]
    (D : Diagram V Empty) : LMO.aug R (D.cls R) = 0 :=
  (Space.lift_of _ _ _ _ _ _).trans (if_neg Fintype.card_ne_zero)

/-- The half-edges of the theta graph with one of its edges cut open, in pairs. -/
def openThetaPair : HalfEdge (Fin 2) (Fin 2) → HalfEdge (Fin 2) (Fin 2) :=
  Sum.elim (fun x => if x.2 = 0 then Sum.inr x.1 else Sum.inl (1 - x.1, -x.2))
    fun l => Sum.inl (l, 0)

theorem openThetaPair_involutive : Function.Involutive openThetaPair := by
  intro x; revert x; decide

/-- The theta graph with one of its edges cut open: two trivalent vertices joined by two edges, with
a leg at each. -/
def openTheta : Diagram (Fin 2) (Fin 2) where
  pair := openThetaPair_involutive.toPerm
  pair_pair := openThetaPair_involutive
  pair_ne := by decide

/-- Gluing the two legs of the opened theta graph gives back the theta graph. -/
theorem contract_openTheta {R : Type*} [CommRing R] (δ : R) (m : Fin 2 → Fin 2)
    (hm : ∀ l, m (m l) = l) (h : ∀ l, m l ≠ l) (e : {l // m l = l} ≃ Empty) :
    Space.relabelLegs R e (Space.contract R δ m hm (openTheta.cls R)) = Diagram.theta.cls R := by
  obtain rfl : m = ![1, 0] := by
    revert m
    decide
  obtain rfl : e = LMO.noLegs ![1, 0] (by decide) := Subsingleton.elim _ _
  have h0 : openTheta.glueLoops ![1, 0] = 0 := by decide
  rw [Space.contract_cls, map_smul, Space.relabelLegs_cls, h0, pow_zero, one_smul]
  refine congrArg _ (Diagram.ext fun x => ?_)
  rcases x with x | x
  · decide +revert
  · exact x.elim

end Published2.NegativeIntegral
