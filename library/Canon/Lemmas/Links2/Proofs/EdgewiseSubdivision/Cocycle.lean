/-
The midpoint subdivision of tetrahedra is the edgewise subdivision in two parts.
-/
import Canon.Lemmas.Links2.EdgewiseSubdivision.Midpoints
import Canon.Other.Proofs.Lemmas.LinearAlgebra.CocycleSubdivision

/-!
# The midpoint subdivision and the edgewise subdivision

`Canon.CocycleSubdivision` cuts an ordered triangle into four triangles and an ordered tetrahedron
into eight tetrahedra, all with vertices at the given vertices and the midpoints of the edges. This
is the edgewise subdivision `Published2.EdgewiseSubdivision` in the case that each edge is cut into
two parts, with the same order of the vertices and with the same signs. The edgewise subdivision
is defined for all dimensions and all numbers of parts, so the definitions of the proof are the
special cases `k = 2` and `d = 2` or `d = 3`.
-/

open Finset Canon.CocycleSubdivision Published2.EdgewiseSubdivision

namespace Published2.Links.EdgewiseSubdivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem halfway_eq_midpoint (a b : E) : halfway a b = midpoint ℝ a b := by
  rw [halfway, midpoint_eq_smul_add, smul_add, invOf_eq_inv]

private theorem halfway_self (a : E) : halfway a a = a := by
  rw [halfway_eq_midpoint, midpoint_self]

private theorem simplex_eq_halfway {d : ℕ} (χ : Fin 2 → Fin (d + 1) → Fin (d + 1))
    (v : Fin (d + 1) → E) : simplex χ v = fun j => halfway (v (χ 0 j)) (v (χ 1 j)) :=
  funext fun j => (simplex_two χ v j).trans (halfway_eq_midpoint _ _).symm

/-- The rows in which the columns of the colour scheme of a piece of the triangle grow. -/
private def triangleRows : Fin 4 → Fin 2 → Fin 2 := ![![1, 1], ![0, 1], ![0, 0], ![1, 0]]

/-- The rows in which the columns of the colour scheme of a piece of the tetrahedron grow. -/
private def tetrahedronRows : Fin 8 → Fin 3 → Fin 2 :=
  ![![1, 1, 1], ![0, 1, 1], ![0, 0, 1], ![0, 0, 0], ![1, 0, 1], ![1, 1, 0], ![0, 1, 0], ![1, 0, 0]]

/-- The colour schemes of the four pieces of a triangle, in the order of the pieces. -/
noncomputable def triangleSchemes :
    Fin 4 ≃ {χ : Fin 2 → Fin 3 → Fin 3 // IsColorScheme χ} :=
  (Equiv.ofBijective triangleRows (by decide)).trans (rowsEquiv 2 2)

/-- The colour schemes of the eight pieces of a tetrahedron, in the order of the pieces. -/
noncomputable def tetrahedronSchemes :
    Fin 8 ≃ {χ : Fin 2 → Fin 4 → Fin 4 // IsColorScheme χ} :=
  (Equiv.ofBijective tetrahedronRows (by decide)).trans (rowsEquiv 2 3)

private theorem triangleSchemes_eq (j : Fin 4) : (triangleSchemes j).1 =
    (![![![0, 0, 0], ![0, 1, 2]], ![![0, 1, 1], ![1, 1, 2]], ![![0, 1, 2], ![2, 2, 2]],
      ![![0, 0, 1], ![1, 2, 2]]] : Fin 4 → Fin 2 → Fin 3 → Fin 3) j := by
  change ofRows (triangleRows j) = _
  revert j
  decide

private theorem tetrahedronSchemes_eq (j : Fin 8) : (tetrahedronSchemes j).1 =
    (![![![0, 0, 0, 0], ![0, 1, 2, 3]], ![![0, 1, 1, 1], ![1, 1, 2, 3]],
      ![![0, 1, 2, 2], ![2, 2, 2, 3]], ![![0, 1, 2, 3], ![3, 3, 3, 3]],
      ![![0, 0, 1, 1], ![1, 2, 2, 3]], ![![0, 0, 0, 1], ![1, 2, 3, 3]],
      ![![0, 1, 1, 2], ![2, 2, 3, 3]], ![![0, 0, 1, 2], ![2, 3, 3, 3]]] :
        Fin 8 → Fin 2 → Fin 4 → Fin 4) j := by
  change ofRows (tetrahedronRows j) = _
  revert j
  decide

/-- The four pieces of an ordered triangle in the proof are the four simplices of its edgewise
subdivision with two parts on each edge, with the same order of the vertices. -/
theorem childTriangle_eq_simplex (t : Fin 3 → E) (j : Fin 4) :
    childTriangle t j = simplex (triangleSchemes j).1 t := by
  rw [simplex_eq_halfway, triangleSchemes_eq]
  funext i
  fin_cases j <;> fin_cases i <;> simp [childTriangle, halfway_self]

/-- The eight pieces of an ordered tetrahedron in the proof are the eight simplices of its edgewise
subdivision with two parts on each edge, with the same order of the vertices. -/
theorem childTuple_eq_simplex (y : Fin 4 → E) (j : Fin 8) :
    childTuple y j = simplex (tetrahedronSchemes j).1 y := by
  rw [simplex_eq_halfway, tetrahedronSchemes_eq]
  funext i
  fin_cases j <;> fin_cases i <;> simp [childTuple, halfway_self]

/-- The signs of the eight pieces are the orientations of the simplices of the subdivision. -/
theorem childSign_eq_orientation (j : Fin 8) :
    childSign j = ((orientation (tetrahedronSchemes j).1 : ℤ) : ℝ) := by
  have h : ∀ j, orientation (tetrahedronSchemes j).1 =
      (![1, 1, 1, 1, -1, 1, -1, 1] : Fin 8 → SignType) j := by
    simp only [tetrahedronSchemes_eq]
    decide
  rw [h]
  fin_cases j <;> simp [childSign]

/-- The subdivision of a function of ordered tetrahedra in the proof is its pullback along the
edgewise subdivision with two parts on each edge, for all functions and all tetrahedra. -/
theorem subdivide_eq_pullback (δ : (Fin 4 → E) → ℝ) (y : Fin 4 → E) :
    subdivide δ y = pullback 2 δ y := by
  classical
  rw [subdivide, pullback, sum_subtype _ (p := IsColorScheme) (by simp),
    ← tetrahedronSchemes.sum_comp]
  exact sum_congr rfl fun j _ => by
    rw [childTuple_eq_simplex, childSign_eq_orientation, zsmul_eq_mul]

/-- The subdivision of a function of ordered triangles in the proof is its pullback along the
edgewise subdivision with two parts on each edge, for all functions and all triangles. -/
theorem subdivideFace_eq_pullback (η : (Fin 3 → E) → ℝ) (t : Fin 3 → E) :
    subdivideFace η t = pullback 2 η t := by
  rw [pullback_two_triangle η t (m := fun i j => halfway (t i) (t j))
    fun i j => halfway_eq_midpoint _ _]
  rfl

end Published2.Links.EdgewiseSubdivision
