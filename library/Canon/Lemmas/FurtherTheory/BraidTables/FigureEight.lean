/-
The complex of a braid whose closure is the figure-eight knot, as a table.
-/
import Canon.Lemmas.FurtherTheory.BraidComplexPair.FigureEight
import Canon.Lemmas.FurtherTheory.BraidTables.Marked

/-!
# The figure-eight knot in a table of 32 tetrahedra

The complex of the closure of the braid `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` has 32 tetrahedra.  Its gluings and
the edges of its link are listed here.

## Main definitions

* `FurtherTheory.BraidTables.figureEightGluing`: the table.

## Main results

* `FurtherTheory.BraidTables.exists_homeomorph_figureEightGluing`: the pair of the sphere and the
  knot is the glued space of the table with its marked edges.
-/

noncomputable section

open TuraevViro QuantumHyperbolic QuantumHyperbolic.BraidComplex
open FurtherTheory.BraidComplexPair (figureEightWord)
open scoped Manifold

namespace FurtherTheory.BraidTables

/-- The lengths and ends of the edges of the diagram. -/
def figureEightLookup : Lookup figureEightWord where
  length e := ![![2, 1], ![1, 2], ![2, 1], ![1, 2]] e.1
    (bif e.2 then 1 else 0)
  arriving x :=
    (![![(2, false), (3, false)], ![(0, true), (3, true)], ![(0, false), (1, false)], ![(2, true),
    (1, true)]] :
      Fin 4 → Fin 2 → Fin 4 × Bool) x.1 (bif x.2 then 1 else 0)

/-- The lengths and ends are right. -/
theorem figureEightLookup_isCorrect : figureEightLookup.IsCorrect := by decide +kernel

/-- The numbering of the 32 tetrahedra. -/
def figureEightTet : Tet figureEightWord ≃ Fin 32 := tetEquiv figureEightWord

/-- The tetrahedra across the faces. -/
def figureEightNext : Fin 32 → Fin 4 → Fin 32 :=
  ![![3, 2, 28, 25], ![2, 3, 17, 18], ![1, 0, 16, 24], ![0, 1, 29, 19], ![6, 7, 19, 30], ![7, 6,
    22, 21], ![4, 5, 18, 20], ![5, 4, 23, 31], ![11, 10, 20, 17], ![10, 11, 25, 26], ![9, 8, 24,
    16], ![8, 9, 21, 27], ![14, 15, 27, 22], ![15, 14, 30, 29], ![12, 13, 26, 28], ![13, 12, 31,
    23], ![17, 17, 10, 2], ![16, 16, 8, 1], ![19, 19, 6, 1], ![18, 18, 4, 3], ![21, 21, 8, 6],
    ![20, 20, 11, 5], ![23, 23, 12, 5], ![22, 22, 15, 7], ![25, 25, 10, 2], ![24, 24, 9, 0], ![27,
    27, 14, 9], ![26, 26, 12, 11], ![29, 29, 14, 0], ![28, 28, 13, 3], ![31, 31, 13, 4], ![30, 30,
    15, 7]]

/-- The corners opposite to the faces across. -/
def figureEightPlace : Fin 32 → Fin 4 → Fin 4 :=
  ![![0, 1, 3, 3], ![0, 1, 3, 3], ![0, 1, 3, 3], ![0, 1, 3, 3], ![0, 1, 2, 3], ![0, 1, 3, 3],
    ![0, 1, 2, 3], ![0, 1, 3, 3], ![0, 1, 2, 2], ![0, 1, 2, 3], ![0, 1, 2, 2], ![0, 1, 2, 3], ![0,
    1, 2, 2], ![0, 1, 2, 2], ![0, 1, 2, 2], ![0, 1, 2, 2], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1,
    2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 2,
    3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 1, 3, 2], ![0, 1, 2, 3],
    ![0, 1, 2, 3]]

/-- The edges of the link in each tetrahedron. -/
def figureEightMarks : Fin 32 → List (Fin 4 × Fin 4) :=
  ![[(1, 2)], [(1, 2)], [(0, 1), (1, 2)], [(1, 2)], [], [], [], [], [(0, 3)], [(0, 3)], [(0, 1),
    (0, 3)], [(0, 3)], [], [], [], [], [(0, 1), (2, 3)], [(2, 3)], [(1, 2), (2, 3)], [(1, 2), (2,
    3)], [(0, 3), (2, 3)], [(0, 3), (2, 3)], [(2, 3)], [(2, 3)], [(0, 1), (0, 3), (1, 2)], [(0,
    3), (1, 2)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)], [(2, 3)]]

/-- The table of the complex. -/
def figureEightGluing : MarkedGluing 32 where
  next := figureEightNext
  perm t a := Equiv.swap a (figureEightPlace t a)
  mark t a b := (figureEightMarks t).any fun e => e == (a, b) || e == (b, a)

/-- The table agrees with the evaluated tables of the closed braid. -/
theorem figureEightGluing_isTable : figureEightLookup.IsTable figureEightTet figureEightGluing := by
  unfold Lookup.IsTable
  decide +kernel

/-- **The pair of the sphere and the figure-eight knot** is the glued space of the table with its
marked edges. -/
theorem exists_homeomorph_figureEightGluing
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    ∃ ψ : figureEightGluing.Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' figureEightGluing.markedSet = K.carrier := by
  obtain ⟨φ, hφ⟩ := BraidComplexPair.exists_linkSet_figureEight hK
  rw [← hφ]
  refine figureEightGluing_isTable.exists_homeomorph figureEightLookup_isCorrect (fun k hk => ?_) φ
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  exacts [⟨(0 : Fin 4), rfl⟩, ⟨(1 : Fin 4), rfl⟩]

end FurtherTheory.BraidTables

end
