/-
The triangles of a polygon step, by their fans.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepData

/-!
# The triangles of a polygon step

A triangle lies in the fan over a segment of the first web, over one of the second, or in the fan
of the membrane.

* `GlFoam.polygonLower`, `GlFoam.polygonUpper`, `GlFoam.polygonMembrane`: the three kinds.
* `GlFoam.polygonTriangle_cases`: there are no others.
-/

namespace GlFoam

variable {n : ℕ} [NeZero n] (Γ Γ' : PlaneWeb) (P : Fin n → ℝ × ℝ) (C : ℝ × ℝ)

/-- A triangle of the walls below. -/
def polygonLower (n : ℕ) (x : Fin Γ.numEdges × Fin 4) : Fin (polygonSize Γ Γ' n) :=
  Fin.castAdd _ (finProdFinEquiv x)

/-- A triangle of the walls above. -/
def polygonUpper (n : ℕ) (x : Fin Γ'.numEdges × Fin 4) : Fin (polygonSize Γ Γ' n) :=
  Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv x))

/-- A triangle of the membrane. -/
def polygonMembrane {n : ℕ} (j : Fin n) : Fin (polygonSize Γ Γ' n) :=
  Fin.natAdd _ (Fin.natAdd _ j)

/-- The corners of a triangle of the walls below. -/
theorem polygonVertex_lower (e : Fin Γ.numEdges) (j : Fin 4) :
    polygonVertex Γ Γ' P C (polygonLower Γ Γ' n (e, j)) =
      collarFan (Γ.head e) (Γ.tail e) 0 (1 / 2) j := by
  simp only [polygonVertex, polygonLower, Fin.append_left, Equiv.symm_apply_apply]

/-- The corners of a triangle of the walls above. -/
theorem polygonVertex_upper (e : Fin Γ'.numEdges) (j : Fin 4) :
    polygonVertex Γ Γ' P C (polygonUpper Γ Γ' n (e, j)) =
      collarFan (Γ'.tail e) (Γ'.head e) 1 (1 / 2) j := by
  simp only [polygonVertex, polygonUpper, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply]

/-- The corners of a triangle of the membrane. -/
theorem polygonVertex_membrane (j : Fin n) :
    polygonVertex Γ Γ' P C (polygonMembrane Γ Γ' j) =
      ![(P j, 1 / 2), (P (j + 1), 1 / 2), (C, 1 / 2)] := by
  simp only [polygonVertex, polygonMembrane, Fin.append_right]

omit [NeZero n] in
/-- Every triangle is of one of the three kinds. -/
theorem polygonTriangle_cases (t : Fin (polygonSize Γ Γ' n)) :
    (∃ x, t = polygonLower Γ Γ' n x) ∨ (∃ x, t = polygonUpper Γ Γ' n x) ∨
      ∃ j, t = polygonMembrane Γ Γ' j := by
  induction t using Fin.addCases with
  | left u => exact Or.inl ⟨finProdFinEquiv.symm u, by rw [polygonLower, Equiv.apply_symm_apply]⟩
  | right u =>
    induction u using Fin.addCases with
    | left u => exact Or.inr (Or.inl ⟨finProdFinEquiv.symm u, by rw [polygonUpper, Equiv.apply_symm_apply]⟩)
    | right u => exact Or.inr (Or.inr ⟨u, rfl⟩)

end GlFoam
