import Canon.Lemmas.Links2.Proofs.Torsion.CellularComplex
import Canon.Lemmas.Torsion.Bridge

/-!
# The homology of a based complex of matrices

The theorems on torsions define the homology of a based complex of matrices as cycles modulo
boundaries.  It is the homology of the chain complex of modules that the matrices define, over every
commutative ring.

## Main definitions

* `Published2.Links.Torsion.matrixHomologyEquiv`: the isomorphism.

## Main results

* `Published2.Links.Torsion.matrixHomologyEquiv_homologyMk`: its value on the class of a cycle.
-/

open CategoryTheory

noncomputable section

namespace Published2.Links.Torsion

universe u

variable {R : Type u} [CommRing R] (B : Canon.BasedChainComplex R)

/-- The chains of the matrices are the chains of the complex of modules. -/
def matrixChainsEquiv (i : ℕ) : B.Chains i ≃ₗ[R] (chainComplex B).X i :=
  LinearEquiv.refl R (B.Chains i)

/-- The cycles of the matrices are the cycles of the complex of modules. -/
theorem map_cycles_chainComplex (i : ℕ) :
    (B.cycles i).map (matrixChainsEquiv B i : B.Chains i →ₗ[R] (chainComplex B).X i) =
      LinearMap.range ((chainComplex B).iCycles i).hom := by
  refine (Submodule.map_id (B.cycles i)).trans ?_
  cases i with
  | zero => exact (_root_.Torsion.range_iCycles_zero (chainComplex B)).symm
  | succ i =>
    rw [_root_.Torsion.range_iCycles_succ, chainComplex_d]
    rfl

/-- The isomorphism between the two modules of cycles. -/
def matrixCyclesEquiv (i : ℕ) : B.cycles i ≃ₗ[R] (chainComplex B).cycles i :=
  ((matrixChainsEquiv B i).submoduleMap (B.cycles i)).trans
    ((LinearEquiv.ofEq _ _ (map_cycles_chainComplex B i)).trans
      (LinearEquiv.ofInjective ((chainComplex B).iCycles i).hom
        (_root_.Torsion.iCycles_injective (chainComplex B) i)).symm)

/-- The isomorphism keeps the underlying chains. -/
theorem iCycles_matrixCyclesEquiv (i : ℕ) (z : B.cycles i) :
    ((chainComplex B).iCycles i).hom (matrixCyclesEquiv B i z) = (z : B.Chains i) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective ((chainComplex B).iCycles i).hom
    (_root_.Torsion.iCycles_injective (chainComplex B) i)).apply_symm_apply
      (LinearEquiv.ofEq _ _ (map_cycles_chainComplex B i)
        ((matrixChainsEquiv B i).submoduleMap (B.cycles i) z)))

/-- A cycle is a boundary in both senses or in neither. -/
theorem homologyπ_matrixCyclesEquiv_eq_zero_iff (i : ℕ) (z : B.cycles i) :
    ((chainComplex B).homologyπ i).hom (matrixCyclesEquiv B i z) = 0 ↔
      (z : B.Chains i) ∈ B.boundaries i := by
  rw [_root_.Torsion.homologyπ_eq_zero_iff, iCycles_matrixCyclesEquiv, chainComplex_d]
  rfl

/-- **The homology of a based complex of matrices** is the homology of the chain complex of modules
that the matrices define. -/
def matrixHomologyEquiv (i : ℕ) : B.Homology i ≃ₗ[R] (chainComplex B).homology i :=
  (Submodule.quotEquivOfEq _
      (LinearMap.ker (((chainComplex B).homologyπ i).hom ∘ₗ (matrixCyclesEquiv B i).toLinearMap))
      (Submodule.ext fun z => (homologyπ_matrixCyclesEquiv_eq_zero_iff B i z).symm)).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((_root_.Torsion.homologyπ_surjective (chainComplex B) i).comp
        (matrixCyclesEquiv B i).surjective))

/-- The class of a cycle goes to the class of the same cycle. -/
theorem matrixHomologyEquiv_homologyMk (i : ℕ) (z : B.cycles i) :
    matrixHomologyEquiv B i (B.homologyMk i z) =
      ((chainComplex B).homologyπ i).hom (matrixCyclesEquiv B i z) :=
  rfl

end Published2.Links.Torsion
