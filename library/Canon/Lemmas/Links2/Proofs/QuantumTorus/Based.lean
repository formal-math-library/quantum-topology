import Canon.Lemmas.Links2.Proofs.QuantumTorus.TwoVariables
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis

/-!
# The quantum torus of an integer matrix and the official quantum torus

The proofs define the quantum torus of a unit `u` and an integer matrix `L` by monomials `M ^ a`,
`a : ι → ℤ`, with `M ^ a * M ^ b = u ^ (aᵀ L b) • M ^ (a + b)` (`Canon.BasedQuantumTorus u L`). It
is the official quantum torus `Skein.QuantumTorus R u ω` of the lattice `ι → ℤ` with the biadditive
form `ω` of the matrix, and every biadditive form on this lattice is the form of a matrix.

## Main statements

* `Published2.Links.QuantumTorus.basedEquiv`: the isomorphism of the two algebras.
* `Published2.Links.QuantumTorus.basedEquiv_e`: the official generators are the monomials.
* `Published2.Links.QuantumTorus.exists_matrixForm_eq`: every form comes from a matrix.
-/

noncomputable section

namespace Published2.Links.QuantumTorus

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The biadditive form `(a, b) ↦ aᵀ L b` of an integer matrix `L`. -/
def matrixForm (L : Matrix ι ι ℤ) : (ι → ℤ) →+ (ι → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => a ⬝ᵥ L.mulVec b) fun b c => by
    rw [Matrix.mulVec_add, dotProduct_add]) fun a b => by
      ext c
      exact add_dotProduct a b _

/-- The values of the form of a matrix. -/
theorem matrixForm_apply (L : Matrix ι ι ℤ) (a b : ι → ℤ) :
    matrixForm L a b = a ⬝ᵥ L.mulVec b := rfl

/-- Every biadditive form on `ι → ℤ` is the form of a matrix. -/
theorem exists_matrixForm_eq (ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ) :
    ∃ L : Matrix ι ι ℤ, matrixForm L = ω := by
  classical
  refine ⟨Matrix.of fun i j => ω (Pi.single i 1) (Pi.single j 1), ?_⟩
  ext i j
  simp [matrixForm_apply]

/-- The official quantum torus of the lattice `ι → ℤ` with the form of an integer matrix is
isomorphic to the quantum torus of the matrix in the proofs. -/
def basedEquiv (u : Rˣ) (L : Matrix ι ι ℤ) :
    Skein.QuantumTorus R u (matrixForm L) ≃ₐ[R] Canon.BasedQuantumTorus u L :=
  equivOfBasis (Canon.BasedQuantumTorus.basis u L)
    (fun a b => by
      simp only [Canon.BasedQuantumTorus.basis_apply, matrixForm_apply,
        Canon.BasedQuantumTorus.monomial_mul_monomial])
    (by simp)

/-- The official generator `e a` is the monomial `M ^ a` of the proofs. -/
@[simp] theorem basedEquiv_e (u : Rˣ) (L : Matrix ι ι ℤ) (a : ι → ℤ) :
    basedEquiv u L (Skein.QuantumTorus.e u (matrixForm L) a) =
      Canon.BasedQuantumTorus.monomial u L a :=
  (equivOfBasis_e _ _ _ a).trans (Canon.BasedQuantumTorus.basis_apply u L a)

end Published2.Links.QuantumTorus
