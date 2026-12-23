/-
Upper unitriangular matrices of size four, given by their entries.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TripleReading
import Canon.Ptolemy.BoundaryUnipotent

/-!
# Upper unitriangular matrices of size four

`FiniteTypeFoundations.Unitriangular R` has the six entries above the diagonal as its fields and the
product of matrices as its multiplication.  The official group of upper unitriangular matrices is a
subgroup of the matrices of determinant one.

## Main definition

* `Published2.Links.Algebra.unitriangularEquiv`: the two groups are isomorphic, over every
  commutative ring.

## Main result

* `Published2.Links.Algebra.range_unitriangularEquiv`: over the complex numbers the official group
  is `Ptolemy.unipotentSubgroup 4`.
-/

open Matrix FiniteTypeFoundations

namespace Published2.Links.Algebra

variable {R : Type*} [CommRing R]

/-- The matrix with given entries above the diagonal. -/
def toMatrix (u : Unitriangular R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, u.a, u.d, u.f; 0, 1, u.b, u.e; 0, 0, 1, u.c; 0, 0, 0, 1]

/-- The entries below the diagonal are zero. -/
theorem blockTriangular_toMatrix (u : Unitriangular R) : (toMatrix u).BlockTriangular id := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The determinant is one. -/
theorem det_toMatrix (u : Unitriangular R) : (toMatrix u).det = 1 := by
  rw [det_of_isUpperTriangular (blockTriangular_toMatrix u)]
  simp [Fin.prod_univ_succ, toMatrix]

/-- The matrix of a product is the product of the matrices. -/
theorem toMatrix_mul (u v : Unitriangular R) : toMatrix (u * v) = toMatrix u * toMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix, Unitriangular.mul_eq, mul_apply, Fin.sum_univ_succ] <;> ring

/-- The matrix is in the official group. -/
theorem toMatrix_mem (u : Unitriangular R) : (⟨toMatrix u, det_toMatrix u⟩ :
    SpecialLinearGroup (Fin 4) R) ∈
      SpecialLinearGroup.unitriangularSubgroup (id : Fin 4 → Fin 4) Function.injective_id :=
  ⟨⟨_, blockTriangular_toMatrix u⟩, funext fun i => by fin_cases i <;> rfl, rfl⟩

/-- **Upper unitriangular matrices of size four.**  Over every commutative ring the group
`FiniteTypeFoundations.Unitriangular R` is the official group
`Matrix.SpecialLinearGroup.unitriangularSubgroup` of the upper triangular matrices of size four with
ones on the diagonal, an entry being the entry of the matrix in its place. -/
def unitriangularEquiv : Unitriangular R ≃*
    SpecialLinearGroup.unitriangularSubgroup (R := R) (id : Fin 4 → Fin 4)
      Function.injective_id where
  toFun u := ⟨⟨toMatrix u, det_toMatrix u⟩, toMatrix_mem u⟩
  invFun g := ⟨g.1.1 0 1, g.1.1 1 2, g.1.1 2 3, g.1.1 0 2, g.1.1 1 3, g.1.1 0 3⟩
  left_inv _ := rfl
  right_inv g := by
    obtain ⟨_, ⟨h, hd, rfl⟩⟩ := g
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
    have h1 (i : Fin 4) : h.1.1 i i = 1 := congrFun hd i
    have h0 {i j : Fin 4} (hij : j < i) : h.1.1 i j = 0 := h.2 hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (h1 _).symm | exact (h0 (by decide)).symm
  map_mul' u v := Subtype.ext (Subtype.ext (toMatrix_mul u v))

/-- The matrix of an element. -/
@[simp]
theorem coe_unitriangularEquiv (u : Unitriangular R) :
    (unitriangularEquiv u).1.1 =
      !![1, u.a, u.d, u.f; 0, 1, u.b, u.e; 0, 0, 1, u.c; 0, 0, 0, 1] :=
  rfl

/-- Over the complex numbers the official group is `Ptolemy.unipotentSubgroup 4`. -/
theorem range_unitriangularEquiv :
    ((Subgroup.subtype _).comp (unitriangularEquiv (R := ℂ)).toMonoidHom).range =
      Ptolemy.unipotentSubgroup 4 := by
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 unitriangularEquiv.surjective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rfl

end Published2.Links.Algebra
