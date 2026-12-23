import Canon.Lemmas.Links.CompactQuantumGroup.CompactMatrix
import Canon.Lemmas.QuantumGroup.CompactMatrix.Transfer
import Canon.Published.CompactQuantumGroup.CoefficientAlgebra

/-!
# Matrix coefficients of a compact matrix quantum group

The coefficient algebra of a compact matrix quantum group is the `*`-algebra that the entries of
the fundamental matrix generate. That of a compact quantum group is the linear span of the entries
of the irreducible unitary corepresentations. For a compact matrix quantum group the two algebras
are equal, and so are the coefficients of a unitary corepresentation in them.

## Main results

* `Published.Links.CorepCoefficient.coefficientAlgebra_eq`: the coefficient algebras are equal.
* `Published.Links.CorepCoefficient.corepCoefficient_eq`: the coefficients of a unitary
  corepresentation are equal.
-/

universe u

namespace Published.Links.CorepCoefficient

open CompactMatrixQuantumGroup

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- The coefficient algebra `Published.CompactQuantumGroup.coefficientAlgebra` of a compact matrix
quantum group is its algebra `CompactMatrixQuantumGroup.coefficientAlgebra`. -/
theorem coefficientAlgebra_eq :
    CompactQuantumGroup.coefficientAlgebra (CompactQuantumGroup.isCompactQuantumGroup_comul G) =
      G.coefficientAlgebra := by
  refine le_antisymm ?_ (StarAlgebra.adjoin_le ?_)
  · refine (Submodule.span_le (p := G.coefficientAlgebra.toSubalgebra.toSubmodule)).2 ?_
    rintro _ ⟨m, v, hv, -, i, j, rfl⟩
    exact mem_coefficientAlgebra_of_isCorepMat (.of_comul hv.mem_unitary hv.comul_apply) i j
  · rintro _ ⟨p, rfl⟩
    exact CompactQuantumGroup.apply_mem_coefficientAlgebra _
      (CompactQuantumGroup.isUnitaryCorepMatrix_fund G) _ _

/-- **The matrix coefficients agree**: for a unitary corepresentation of a compact matrix quantum
group, the coefficient `CompactMatrixQuantumGroup.corepCoefficient V i j` is the coefficient
`Published.CompactQuantumGroup.coefficient` of its matrix, as an element of the coefficient
algebra. -/
theorem corepCoefficient_eq (V : UnitaryCorep G) (i j : Fin V.dim) :
    corepCoefficient V i j = StarSubalgebra.inclusion coefficientAlgebra_eq.le
      (CompactQuantumGroup.coefficient (CompactQuantumGroup.isCompactQuantumGroup_comul G)
        ⟨V.mat_mem_unitary, V.comul_mat⟩ i j) :=
  rfl

end Published.Links.CorepCoefficient
