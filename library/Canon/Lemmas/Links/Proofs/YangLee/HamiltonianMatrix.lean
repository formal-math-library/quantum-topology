import Canon.Lemmas.YangLeeNet.Model

/-!
# The Hamiltonian matrix of a string net

The proof that the Yang-Lee string nets are gapped works with the matrix
`YangLeeNet.hamiltonianMatrix`, minus the sum of the plaquette operators, over any field with a root
`s` of `s⁴ = s² + 1` and on any torus of `a × b` hexagons. The Hamiltonian
`YangLee.StringNet.hamiltonian` is that of the torus of `L × L` hexagons, for any complex `s`. At
unit coupling it is the sum of the complements of the plaquette operators, so that it is larger by
the number `L ^ 2` of plaquettes.

## Main results

* `Published.Links.HamiltonianMatrix.toEuclideanLin_hamiltonianMatrix`: the operator of the matrix
  is the Hamiltonian at unit coupling, less the number of plaquettes.
-/

namespace Published.Links.HamiltonianMatrix

open YangLeeNet

section Map

variable {K K' : Type*} [Field K] [Field K'] (σ : K →+* K') (p : Param K)

/-- The image of a parameter under a homomorphism of fields. -/
def mapParam : Param K' :=
  ⟨σ p.s, by rw [← map_pow, p.s_pow_four, map_add, map_pow, map_one]⟩

/-- A homomorphism of fields sends the corner weights to those of the image of the parameter. -/
theorem map_corner (l x y x' y' : Bool) :
    σ (corner p l x y x' y') = corner (mapParam σ p) l x y x' y' := by
  cases l <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [corner, admissible, block, Param.d, Param.sInv, mapParam]

/-- A homomorphism of fields sends the Hamiltonian matrix to that of the image of the parameter. -/
theorem map_hamiltonianMatrix {a b : ℕ} [NeZero a] [NeZero b] (ha : a ≠ 1) (hb : b ≠ 1) :
    (hamiltonianMatrix p ha hb).map σ = hamiltonianMatrix (mapParam σ p) ha hb := by
  have hentry (f : ZMod a × ZMod b) (c c' : {c : TorusEdge a b → Bool // IsAdmissible c}) :
      σ (entryMatrix p ha hb f c c') = entryMatrix (mapParam σ p) ha hb f c c' := by
    simp [entryMatrix, entry, Hexagon.loop_apply, Hexagon.weightAt, weight, map_corner, apply_ite σ]
  ext c c'
  simp [hamiltonianMatrix, plaquetteMatrix, Matrix.sum_apply, hentry, Matrix.one_apply,
    apply_ite σ, Param.d, mapParam]

end Map

/-- Let `p` be a parameter over a field `K`, and `σ` an embedding of `K` into the complex numbers.
On the torus of `L × L` hexagons, with `L ≠ 1`, the operator of the image of the matrix
`YangLeeNet.hamiltonianMatrix` is the Hamiltonian `YangLee.StringNet.hamiltonian` at unit coupling
and at the image of the parameter, less the number of plaquettes. The admissible labellings that
are the indices of the matrix are those of the model, with the same label on every edge. -/
theorem toEuclideanLin_hamiltonianMatrix {K : Type*} [Field K] (σ : K →+* ℂ) (p : Param K) {L : ℕ}
    [NeZero L] (hL : L ≠ 1) :
    Matrix.toEuclideanLin (((hamiltonianMatrix p hL hL).map σ).submatrix
        (admissibleEquiv L).symm (admissibleEquiv L).symm) =
      YangLee.StringNet.hamiltonian 1 (σ p.s) - (L : ℂ) ^ 2 • 1 := by
  rw [map_hamiltonianMatrix, ← transport_eq_toEuclideanLin]
  exact (hamiltonian_eq (mapParam σ p) hL).symm

end Published.Links.HamiltonianMatrix
