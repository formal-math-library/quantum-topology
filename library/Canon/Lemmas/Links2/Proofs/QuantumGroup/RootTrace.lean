import Canon.Hopf.QuantumTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootTrace

/-!
# The quantum trace of a representation of `U_√ℏ`

The quantum trace that the proofs attach to a representation of `U_ℏ` by series of matrices, on the
extension `U_√ℏ` to series in `t = √ℏ`, is the official quantum character of the representation of
`U_√ℏ` on column vectors, taken at the balanced element `K_{-2ρ}`.

## Main definitions

* `Published2.Links.RootTrace.rootRepresentation`: the representation on column vectors.

## Main statements

* `Published2.Links.RootTrace.rootTrace_eq_quantumCharacter`
-/

noncomputable section

open Canon Canon.FormalQuantumGroup PowerSeries

namespace Published2.Links.RootTrace

variable {I : Type*} [Fintype I] {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I}
  {d : I → kˣ} {n : ℕ}

/-- The matrix of the entries of an element of `U_√ℏ` in a representation of `U_ℏ` by series of
matrices, as a map of algebras. -/
def entryMatrix (φ : MatrixRep D.a d n) :
    RootPower D.a d 1 →ₐ[PowerSeries k] Matrix (Fin n) (Fin n) (PowerSeries k) :=
  AlgHom.ofLinearMap
    { toFun := fun x => Matrix.of fun i j => φ.rootEntry i j x
      map_add' := fun x y => Matrix.ext fun i j => map_add (φ.rootEntry i j) x y
      map_smul' := fun r x => Matrix.ext fun i j => map_smul (φ.rootEntry i j) r x }
    (Matrix.ext fun i j => PowerSeries.ext fun m => by
      change coeff m (matrixEntry i j (φ.rootHom 1)) = _
      rw [map_one, coeff_matrixEntry, coeff_one, Matrix.one_apply]
      rcases eq_or_ne i j with rfl | hij
      · rw [if_pos rfl, coeff_one]
        split_ifs <;> simp
      · rw [if_neg hij, map_zero]
        split_ifs <;> simp [hij])
    fun x y => Matrix.ext fun i j => by
      change matrixEntry i j (φ.rootHom (x * y)) = _
      rw [map_mul, matrixEntry_mul, Matrix.mul_apply]
      rfl

/-- The representation of `U_√ℏ` on column vectors of series in `t = √ℏ` that a representation of
`U_ℏ` by series of matrices gives. -/
def rootRepresentation (φ : MatrixRep D.a d n) :
    RootPower D.a d 1 →ₐ[PowerSeries k] Module.End (PowerSeries k) (Fin n → PowerSeries k) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) (PowerSeries k) ≃ₐ[PowerSeries k] _).toAlgHom.comp
    (entryMatrix φ)

/-- **The quantum traces agree.** The quantum trace of the proofs on `U_√ℏ` is the official quantum
character `x ↦ tr (ρ (g x))` of the representation on column vectors at `g = K_{-2ρ}`, for every
representation of `U_ℏ` by series of matrices; `2ρ` is the sum of the roots of the word `w`, which
are the positive roots for a reduced word of the longest element. -/
theorem rootTrace_eq_quantumCharacter (φ : MatrixRep D.a d n) (w : List I) :
    φ.rootTrace w = Hopf.quantumCharacter (rootRepresentation φ)
      (rootLeg D.a d 0 (K D.a d (-∑ r, D.wordRoot w r))) := by
  ext x
  rw [MatrixRep.rootTrace_apply, mk_balancedSeries_one]
  exact congrArg _ (Matrix.trace_toLin'_eq (entryMatrix φ _)).symm

end Published2.Links.RootTrace
