import Canon.Published.Subfactor.BasisMatrix
import Canon.Subfactor.Witnesses.StepMaps

/-!
# Matrices over a factor as matrices over a subfactor

Finitely many isometries `v i : H → K` with orthogonal ranges that span `K` identify an operator on
`K` with a matrix of operators on `H`. The operators on `K` whose entries lie in a von Neumann
algebra `M` on `H` are then the matrices over `M`. A Pimsner–Popa basis of `M` over `N` turns a
matrix over `M` into a larger matrix over `N`. `Published.Subfactor.basisMatrix` is this map for
matrices, and `MatrixAmplification.stepHom` is the same map for operators.

## Main definition

* `Published.Links.BasisMatrix.matrixEquiv`: the operators with entries in `M` are the matrices
  over `M`.

## Main result

* `Published.Links.BasisMatrix.matrixEquiv_stepHom`: the two maps agree.
-/

open MatrixAmplification Subfactor

namespace Published.Links.BasisMatrix

variable {H K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {v : ι → H →L[ℂ] K} {v' : ι × κ → H →L[ℂ] K'}

/-- For an isometry family `v i : H → K` and a von Neumann algebra `M` on `H`, the operators on `K`
with entries in `M` are the matrices over `M`. -/
noncomputable def matrixEquiv (hv : IsIsometryFamily v) (M : VonNeumannAlgebra H) :
    (matrices v M).toStarSubalgebra ≃⋆ₐ[ℂ] Matrix ι ι M.toStarSubalgebra where
  toFun T := .of fun i j => ⟨entry v i j T, (mem_matrices_iff hv).1 T.2 i j⟩
  invFun A := ⟨ofEntries v fun i j => A i j, mem_matrices_ofEntries hv fun i j => (A i j).2⟩
  left_inv T := Subtype.ext (ofEntries_entry hv _)
  right_inv A := Matrix.ext fun i j => Subtype.ext (entry_ofEntries hv _ i j)
  map_add' S T := Matrix.ext fun i j => Subtype.ext (entry_add i j _ _)
  map_mul' S T := Matrix.ext fun i j => Subtype.ext <| by
    rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    exact entry_mul hv i j _ _
  map_star' T := Matrix.ext fun i j => Subtype.ext (entry_star i j _)
  map_smul' c T := Matrix.ext fun i j => Subtype.ext (entry_smul i j c _)

variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {b : κ → H →L[ℂ] H}

/-- **The two maps agree.** On the operators with entries in `M`, written as matrices over `M`, the
map `MatrixAmplification.stepHom` of a Pimsner–Popa basis of `M` over `N` is the homomorphism
`Published.Subfactor.basisMatrix`. -/
theorem matrixEquiv_stepHom (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (hv : IsIsometryFamily v) (hv' : IsIsometryFamily v')
    (T : (matrices v M).toStarSubalgebra) :
    matrixEquiv hv' N ⟨stepHom v v' E b T, stepHom_mem hE hb hv hv' T.2⟩ =
      Subfactor.basisMatrix hE hb ι (matrixEquiv hv M T) :=
  Matrix.ext fun p q => Subtype.ext (entry_stepHom hv' (T : K →L[ℂ] K) p q)

end Published.Links.BasisMatrix
