import Canon.Lemmas.LinearAlgebraicGroup.CharacterLattice
import Canon.Published3.LinearAlgebraicGroup.DiagonalTorus

/-!
# Characters of a torus in diagonal form

The character lattice of a torus `T` of complex matrices is computed after a conjugation by a matrix
`P` that makes `T` diagonal. The characters and the weights of this computation are those of the
official diagonal torus, pulled back along the conjugation.

## Main results

* `Published3.Links.DiagonalTorus.torusCharacter_eq`: the characters.
* `Published3.Links.DiagonalTorus.torusWeight_eq`: the weights.
-/

open LinearAlgebraicGroup
open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

namespace Published3.Links.DiagonalTorus

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)} {P : GL n ℂ}
  (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)

/-- **Characters.** The monomial in the diagonal entries of the conjugate is the official character
of the diagonal torus there. -/
theorem torusCharacter_eq (k : n → ℤ) (t : T) :
    torusCharacter hP k t = (diagonalCharacter (R := ℂ) k ⟨P * t * P⁻¹, hP t t.2⟩ : ℂ) := by
  rw [torusCharacter_apply, torusMonomial]
  simp only [diagEntry_apply]
  change _ = (Units.coeHom ℂ) (∏ a, diagonalEntry a _ ^ k a)
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ => Eq.trans ?_ (map_zpow (Units.coeHom ℂ) _ _).symm
  rfl

include hP in
/-- Conjugation by `P` carries the Lie algebra of the torus into the diagonal matrices. -/
theorem conj_mem_lieAlgebra (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)))
    {X : Matrix n n ℂ} (hX : X ∈ lieAlgebra T) :
    (P : Matrix n n ℂ) * X * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) ∈ lieAlgebra (diagonalTorus n ℂ) := by
  refine mem_lieAlgebra_of_forall_expUnit_mem fun t => ?_
  have hd := isDiag_conj_of_mem_lieAlgebra hT hP hX
  change ((expUnit _ : GL n ℂ) : Matrix n n ℂ).IsDiag
  rw [val_expUnit, ← hd.diagonal_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  exact Matrix.isDiag_diagonal _

/-- **Weights.** The differential of a diagonal entry of the conjugate is the official weight of the
diagonal torus there. -/
theorem torusWeight_eq (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ))) (a : n)
    (H : lieSubalgebra G T) :
    torusWeight G T P a H = diagonalWeight a
      ⟨(P : Matrix n n ℂ) * ((H : lieAlgebra G) : Matrix n n ℂ) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ),
        conj_mem_lieAlgebra hP hT H.2⟩ :=
  diagEntry_apply P a _

end Published3.Links.DiagonalTorus
