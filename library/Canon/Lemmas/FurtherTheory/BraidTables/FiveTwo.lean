/-
The complex of a braid whose closure is the knot `5₂`, as a table.
-/
import Canon.Lemmas.FurtherTheory.BraidComplexPair.FiveTwo
import Canon.Lemmas.FurtherTheory.BraidTables.Marked

/-!
# The knot `5₂` in a table of 48 tetrahedra

The complex of the closure of the braid `σ₀³ σ₁ σ₀⁻¹ σ₁` has 48 tetrahedra.  Its gluings and
the edges of its link are listed here.

## Main definitions

* `FurtherTheory.BraidTables.fiveTwoGluing`: the table.

## Main results

* `FurtherTheory.BraidTables.exists_homeomorph_of_linkSet`: the complex with its link is the glued
  space of the table with its marked edges.
-/

noncomputable section

open TuraevViro QuantumHyperbolic QuantumHyperbolic.BraidComplex
open FurtherTheory.BraidComplexPair (fiveTwoWord)
open scoped Manifold

namespace FurtherTheory.BraidTables

/-- The lengths and ends of the edges of the diagram. -/
def fiveTwoLookup : Lookup fiveTwoWord where
  length e := ![![1, 1], ![1, 1], ![2, 1], ![1, 2], ![2, 1], ![1, 4]] e.1
    (bif e.2 then 1 else 0)
  arriving x :=
    (![![(4, false), (5, false)], ![(0, false), (0, true)], ![(1, false), (1, true)], ![(2, true),
    (5, true)], ![(2, false), (3, false)], ![(4, true), (3, true)]] :
      Fin 6 → Fin 2 → Fin 6 × Bool) x.1 (bif x.2 then 1 else 0)

/-- The lengths and ends are right. -/
theorem fiveTwoLookup_isCorrect : fiveTwoLookup.IsCorrect := by decide +kernel

/-- The numbering of the 48 tetrahedra. -/
def fiveTwoTet : Tet fiveTwoWord ≃ Fin 48 := tetEquiv fiveTwoWord

/-- The tetrahedra across the faces. -/
def fiveTwoNext : Fin 48 → Fin 4 → Fin 48 :=
  ![![3, 2, 44, 41], ![2, 3, 25, 26], ![1, 0, 24, 40], ![0, 1, 45, 27], ![7, 6, 26, 25], ![6, 7,
    29, 30], ![5, 4, 28, 24], ![4, 5, 27, 31], ![11, 10, 30, 29], ![10, 11, 33, 34], ![9, 8, 32,
    28], ![8, 9, 31, 35], ![15, 14, 46, 35], ![14, 15, 37, 38], ![13, 12, 36, 34], ![12, 13, 47,
    39], ![18, 19, 33, 36], ![19, 18, 42, 41], ![16, 17, 32, 40], ![17, 16, 43, 37], ![23, 22, 38,
    43], ![22, 23, 45, 46], ![21, 20, 44, 42], ![20, 21, 39, 47], ![25, 25, 6, 2], ![24, 24, 4,
    1], ![27, 27, 4, 1], ![26, 26, 7, 3], ![29, 29, 10, 6], ![28, 28, 8, 5], ![31, 31, 8, 5],
    ![30, 30, 11, 7], ![33, 33, 18, 10], ![32, 32, 16, 9], ![35, 35, 14, 9], ![34, 34, 12, 11],
    ![37, 37, 16, 14], ![36, 36, 19, 13], ![39, 39, 20, 13], ![38, 38, 23, 15], ![41, 41, 18, 2],
    ![40, 40, 17, 0], ![43, 43, 22, 17], ![42, 42, 20, 19], ![45, 45, 22, 0], ![44, 44, 21, 3],
    ![47, 47, 21, 12], ![46, 46, 23, 15]]

/-- The corners opposite to the faces across. -/
def fiveTwoPlace : Fin 48 → Fin 4 → Fin 4 :=
  ![![0, 1, 3, 3], ![0, 1, 3, 3], ![0, 1, 3, 3], ![0, 1, 3, 3], ![0, 1, 2, 2], ![0, 1, 3, 3],
    ![0, 1, 3, 2], ![0, 1, 2, 3], ![0, 1, 2, 2], ![0, 1, 3, 3], ![0, 1, 3, 2], ![0, 1, 2, 3], ![0,
    1, 3, 2], ![0, 1, 3, 3], ![0, 1, 3, 2], ![0, 1, 3, 3], ![0, 1, 2, 2], ![0, 1, 3, 2], ![0, 1,
    2, 2], ![0, 1, 3, 2], ![0, 1, 2, 2], ![0, 1, 2, 2], ![0, 1, 2, 2], ![0, 1, 2, 2], ![0, 1, 3,
    2], ![0, 1, 3, 2], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 2, 3],
    ![0, 1, 2, 3], ![0, 1, 2, 2], ![0, 1, 2, 2], ![0, 1, 3, 3], ![0, 1, 3, 3], ![0, 1, 3, 2], ![0,
    1, 3, 2], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 3, 3], ![0, 1, 3, 3], ![0, 1, 3, 2], ![0, 1,
    3, 2], ![0, 1, 2, 2], ![0, 1, 2, 2], ![0, 1, 3, 2], ![0, 1, 3, 2]]

/-- The edges of the link in each tetrahedron. -/
def fiveTwoMarks : Fin 48 → List (Fin 4 × Fin 4) :=
  ![[(1, 2)], [(1, 2)], [(0, 1), (1, 2)], [(1, 2)], [], [], [(0, 1)], [], [], [], [(0, 1)], [],
    [], [], [], [], [], [(0, 2)], [(0, 1), (0, 2)], [], [], [], [], [], [(0, 1), (2, 3)], [(2,
    3)], [(1, 2), (2, 3)], [(1, 2), (2, 3)], [(0, 1), (2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(0,
    1), (2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(0, 1),
    (0, 3), (1, 2)], [(0, 3), (1, 2)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)]]

/-- The table of the complex. -/
def fiveTwoGluing : MarkedGluing 48 where
  next := fiveTwoNext
  perm t a := Equiv.swap a (fiveTwoPlace t a)
  mark t a b := (fiveTwoMarks t).any fun e => e == (a, b) || e == (b, a)

/-- The table agrees with the evaluated tables of the closed braid. -/
theorem fiveTwoGluing_isTable : fiveTwoLookup.IsTable fiveTwoTet fiveTwoGluing := by
  unfold Lookup.IsTable
  decide +kernel

/-- **The pair of the sphere and the closed braid** is the glued space of the table with its marked
edges. -/
theorem exists_homeomorph_of_linkSet {M : Type*} [TopologicalSpace M]
    (φ : GluedSpace (side fiveTwoWord) (perm fiveTwoWord) (fun _ _ => False) ≃ₜ M) :
    ∃ ψ : fiveTwoGluing.Space ≃ₜ M, ψ '' fiveTwoGluing.markedSet = linkSet fiveTwoWord φ := by
  refine fiveTwoGluing_isTable.exists_homeomorph fiveTwoLookup_isCorrect (fun k hk => ?_) φ
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  exacts [⟨(0 : Fin 6), rfl⟩, ⟨(3 : Fin 6), rfl⟩]

end FurtherTheory.BraidTables

end
