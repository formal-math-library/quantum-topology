import Canon.Lemmas.Links2.Proofs.QuantumTorus.Based
import Canon.Published2.QuantumTorus.MonomialBasis
import Canon.Published2.QuantumTorus.Variable

/-!
# The monomials of the quantum torus of a matrix and the maps out of it

The proofs work with the quantum torus of an integer matrix `L`, the official notions with the
quantum torus of a lattice with a form. For the lattice `ι → ℤ` with the form of `L` the isomorphism
of the two carries the official basis variables and the official basis of monomials to those of the
proofs, and the official map of algebras given by the images of the monomials to the one of the
proofs. Every form on `ι → ℤ` is the form of a matrix.

## Main statements

* `Published2.Links.QuantumTorus.basedTorusEquiv`: the isomorphism.
* `Published2.Links.QuantumTorus.basedEquiv_basisVariable`: the basis variables.
* `Published2.Links.QuantumTorus.map_monomialBasis`: the bases of monomials.
* `Published2.Links.QuantumTorus.lift_comp_basedTorusEquiv`: the maps out of the quantum torus.
-/

noncomputable section

namespace Published2.Links.QuantumTorus

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (u : Rˣ) (L : Matrix ι ι ℤ)

/-- The official based quantum torus of the lattice `ι → ℤ` with the form of an integer matrix is
isomorphic to the quantum torus of the matrix in the proofs. -/
def basedTorusEquiv :
    Skein.BasedQuantumTorus R u (matrixForm L) ≃ₐ[R] Canon.BasedQuantumTorus u L :=
  basedEquiv u L

/-- The official element `X ^ a` is the monomial `M ^ a` of the proofs. -/
@[simp] theorem basedTorusEquiv_X (a : ι → ℤ) :
    basedTorusEquiv u L (Skein.BasedQuantumTorus.X u (matrixForm L) a) =
      Canon.BasedQuantumTorus.monomial u L a :=
  basedEquiv_e u L a

/-- The official basis variable with index `i` is the generator with index `i` of the proofs. -/
theorem basedEquiv_basisVariable [DecidableEq ι] (i : ι) :
    basedEquiv u L (Published2.QuantumTorus.basisVariable u (matrixForm L) i) =
      Canon.BasedQuantumTorus.gen u L i :=
  basedEquiv_e u L (Pi.single i 1)

/-- The isomorphism carries the official basis of monomials to the basis of the proofs. -/
theorem map_monomialBasis :
    (Published2.QuantumTorus.monomialBasis u (matrixForm L)).map
        (basedTorusEquiv u L).toLinearEquiv = Canon.BasedQuantumTorus.basis u L := by
  refine Module.Basis.eq_of_apply_eq fun a => ?_
  rw [Module.Basis.map_apply, Canon.BasedQuantumTorus.basis_apply, ← basedTorusEquiv_X]
  exact congrArg (basedTorusEquiv u L) (Skein.QuantumTorus.basis_apply a)

/-- The official map of algebras that sends each monomial `X ^ a` to `f a` is the one of the
proofs. -/
theorem lift_comp_basedTorusEquiv {B : Type*} [Ring B] [Algebra R B] (f : (ι → ℤ) → B)
    (h₀ : f 0 = 1)
    (h : ∀ a b, f a * f b = ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R) • f (a + b)) :
    (Canon.BasedQuantumTorus.lift f h₀ h).comp (basedTorusEquiv u L).toAlgHom =
      Published2.QuantumTorus.lift u (matrixForm L) ⟨f, h₀, h⟩ := by
  refine Skein.QuantumTorus.algHom_ext fun a => ?_
  refine (congrArg (Canon.BasedQuantumTorus.lift f h₀ h) (basedTorusEquiv_X u L a)).trans ?_
  exact (Canon.BasedQuantumTorus.lift_monomial f h₀ h a).trans
    (Skein.QuantumTorus.lift_e f h h₀ a).symm

end Published2.Links.QuantumTorus
