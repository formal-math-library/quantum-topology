import Canon.Lemmas.Links2.QuantumCluster.Lattice
import Canon.Lemmas.QuantumTeichmuller.Dilog.Mutation

/-!
# The forms and monomial maps of the quantum dilogarithm identities

The identities of quantum dilogarithms use the forms of the lattices of a feed with the factor
`2πħ`, and the same monomial maps.
-/

open Cluster

namespace Published2.QuantumCluster

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The two monomial maps of a mutation agree. -/
theorem monomialMap_eq (ε : Matrix I I ℤ) (k : I) :
    monomialMap ℝ ε k = QuantumTeichmuller.monomialMap ε k :=
  rfl

/-- The two monomial maps of a mutation for the double agree. -/
theorem doubleMonomialMap_eq (ε : Matrix I I ℤ) (k : I) :
    doubleMonomialMap ℝ ε k = QuantumTeichmuller.doubleMap ε k := by
  refine congrArg (LinearMap.prodMap (monomialMap ℝ ε k)) (congrArg _ (funext fun i => ?_))
  unfold QuantumTeichmuller.dualFrameMutation
  split_ifs
  · rw [neg_add_eq_sub]
    refine congrArg (· - _) (funext fun q => ?_)
    simp [Finset.sum_apply, Pi.single_apply]
  · rfl

/-- The form of the commutators is `2πħ` times the form of the lattice. -/
theorem smul_latticeForm (f : RationalFeed I) (ħ : ℝ) :
    (2 * Real.pi * ħ) • latticeForm ℝ f =
      QuantumTeichmuller.xForm ħ f.ε fun q => (f.d q : ℝ) := by
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ I) fun i j => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    latticeForm_single]
  refine Eq.trans ?_ (QuantumTeichmuller.xForm_apply ħ f.ε _ i j).symm
  simp [mul_div_assoc]

/-- The form of the commutators of the double is `2πħ` times the form of its lattice. -/
theorem smul_doubleForm (f : RationalFeed I) (ħ : ℝ) :
    (2 * Real.pi * ħ) • doubleForm ℝ f =
      QuantumTeichmuller.doubleForm ħ f.ε fun q => (f.d q : ℝ) := by
  have h : ∀ u v : I → ℝ, QuantumTeichmuller.doublePairing ħ (fun q => (f.d q : ℝ)) u v =
      2 * Real.pi * ħ * ∑ i, (f.d i : ℝ)⁻¹ * (u i * v i) := fun u v => by
    simp only [QuantumTeichmuller.doublePairing, Matrix.toBilin'_apply', Matrix.mulVec_diagonal,
      dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine LinearMap.ext₂ fun x y => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, doubleForm_apply, smul_add,
    ← LinearMap.smul_apply, ← LinearMap.smul_apply, smul_latticeForm]
  simp only [QuantumTeichmuller.doubleForm, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, h, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul,
    add_sub_assoc, ← mul_sub, ← Finset.sum_sub_distrib]
  simp

end Published2.QuantumCluster
