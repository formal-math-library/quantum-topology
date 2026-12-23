/-
The rows of the Neumann–Zagier matrices of the figure-eight triangulation.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Indexing the rows of the figure-eight triangulation

* `edgeRows`: the two edges listed by the two tetrahedra.
* `secondRow`: the row of the second edge, chosen to be replaced.
* `det_two`: the determinant of a matrix indexed by two elements.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra.FigureEightCusp

open IdealExamples

/-- The first edge goes to the row `false`, the second to the row `true`. -/
def edgeRows : Bool ≃ figureEight.Edge :=
  Equiv.ofBijective (fun b => if b then figureEight.edge false ⟨{0, 2}, rfl⟩
    else figureEight.edge false ⟨{0, 1}, rfl⟩)
    ⟨fun a b h => by
      have : figureEight.edge false ⟨{0, 1}, rfl⟩ ≠ figureEight.edge false ⟨{0, 2}, rfl⟩ := by
        rw [Ne, edge_figureEight_eq_iff]; decide
      cases a <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
      · exact absurd h this
      · exact absurd h.symm this,
    fun e => (IdealExamples.edge_cases e).elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩⟩

/-- The row of the second edge. -/
def secondRow : Fin 1 ↪ figureEight.Tet :=
  ⟨fun _ => true, fun a b _ => Subsingleton.elim a b⟩

/-- The determinant of a matrix indexed by two elements. -/
theorem det_two {ι R : Type*} [CommRing R] {_ : Fintype ι} {_ : DecidableEq ι} (e : Fin 2 ≃ ι)
    (m : Matrix ι ι R) : m.det = m (e 0) (e 0) * m (e 1) (e 1) - m (e 0) (e 1) * m (e 1) (e 0) := by
  rw [← Matrix.det_submatrix_equiv_self e m, Matrix.det_fin_two]
  rfl

end TuraevViro.GluedTetrahedra.FigureEightCusp

end
