/-
The diagram of one clasp.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.StackedClasps

/-!
# The diagram of one clasp

The clasp whose value defines the normalisation of the LMO functor, as a diagram whose components
are named by the arcs of genus one.  Its value is the series of a row of one clasp.

## Main definitions

* `FurtherTheory.CylinderValues.claspRowOne`.

## Main results

* `FurtherTheory.CylinderValues.eq_pair_of_boundarySigns`: two letters have one bracketing.
* `FurtherTheory.CylinderValues.claspRowOne_places`.
* `FurtherTheory.CylinderValues.exists_lift_claspRowOne`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations CompositeKernel Jacobi TangleB StrandChord
open Autonomous.WordCat (Slab IsPath)

/-- **Two letters have one bracketing.** -/
theorem eq_pair_of_boundarySigns {w : NonAssocWord Bool} {a b : Bool}
    (h : boundarySigns w = [a, b]) : w = NonAssocWord.of (!a) * NonAssocWord.of (!b) := by
  let n : FreeMagma Bool → ℕ := fun x => (boundarySigns (x : NonAssocWord Bool)).length
  have hmul : ∀ x y, n (x.mul y) = n x + n y := fun x y => by
    simp only [n, ← List.length_append, ← boundarySigns_mul]
    rfl
  have hpos : ∀ x, 1 ≤ n x := fun x => by
    induction x with
    | ih1 c => exact le_rfl
    | ih2 x y hx hy => exact hx.trans (Nat.le_add_right _ _ |>.trans (hmul x y).ge)
  revert h
  refine WithOne.cases_on w (fun h => by cases h) fun m h => ?_
  rcases m with c | ⟨x, y⟩
  · cases h
  · have hm : n x + n y = 2 := (hmul x y).symm.trans (congrArg List.length h)
    have hx := hpos x
    have hy := hpos y
    rcases x with c | ⟨u, v⟩
    · rcases y with d | ⟨u, v⟩
      · obtain ⟨rfl, h'⟩ := List.cons.inj h
        obtain ⟨rfl, -⟩ := List.cons.inj h'
        rw [Bool.not_not, Bool.not_not]
        rfl
      · have := hpos u
        have := hpos v
        have := hmul u v
        omega
    · have := hpos u
      have := hpos v
      have := hmul u v
      omega
/-- The diagram of one clasp. -/
def claspRowOne : QTangleDecomposition (ArcIndex 1 1) :=
  QTangleDecomposition.tangleT.renamed ((Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1))

/-- The arcs of the clasp have the standard places. -/
theorem claspRowOne_places (a : ArcIndex 1 1) :
    claspRowOne.entryPlace a = endPlace a false ∧ claspRowOne.exitPlace a = endPlace a true := by
  obtain ⟨S, -, hS⟩ := exists_isClaspTangle 1
  have h : claspRowOne.Presents (claspComponents 1) S := presents_tangleT hS
  exact ⟨hS.hasStandardEnds.entryPlace_eq h rfl, hS.hasStandardEnds.exitPlace_eq h rfl⟩

/-- **The value of the clasp** is the series of a row of one clasp. -/
theorem exists_lift_claspRowOne (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    ∃ G, IsSymmetrizedLift claspRowOne.closed (claspRowOne.integralNu Φ fun _ => true) G ∧
      JacobiSeries.recolour ℚ Sum.inr (ofOpenSeries (ArcIndex 1 1) G) = claspRow Φ 1 := by
  let e₁ : Fin 2 ≃ ArcIndex 1 1 := (Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1)
  let e : Fin 2 ⊕ Empty ≃ ArcIndex 1 1 := (Equiv.sumEmpty _ _).trans e₁
  obtain ⟨K, hK, hK'⟩ := exists_lift_renamed Φ e (A := QTangleDecomposition.tangleT)
    (D := claspRowOne) (b := 1) (closedZ := Empty.elim)
    (fun w => by rcases w with w | w; exacts [rfl, w.elim])
    (by
      rw [map_one, mul_one]
      refine (QTangleDecomposition.withNu_renamed Φ QTangleDecomposition.tangleT e₁
        fun y => QTangleDecomposition.tangleT.numMinima y + 1).trans ?_
      refine congrArg (fun p => CompletedChordAlgebra.pull ℚ p _) (funext fun x => ?_)
      rfl)
    (G := claspLift Φ) (isSymmetrizedLift_canonicalLift _ _)
    (H := LMOExamples.emptySeries Empty) (LMOExamples.isSymmetrizedLift_emptySeries _)
  refine ⟨K, hK, ?_⟩
  rw [← recolour_arcsRow, hK', LMOExamples.ofOpenSeries_emptySeries, map_one, mul_one, arcsRow,
    Fin.prod_univ_one]
  rfl

end FurtherTheory.CylinderValues

end
