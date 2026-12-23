/-
The ℓ-weight spaces of modules over the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.QChar.LWeight
import Canon.Lemmas.QuantumAffine.CategoryO.LWeight

/-!
# The ℓ-weight spaces of modules over the Borel algebra

For a module `V` of category `O` over the Borel algebra of a quantum affine algebra and an ℓ-weight
`Ψ`, the proofs on q-characters use the subspace
`QuantumGroup.QuantumAffine.CategoryO.lWeightPart hB V Ψ`, on which the `k_i` are scalars and each
`φ⁺_{i,m}` has one generalised eigenvalue. It is the official ℓ-weight space
`GarsideBaxter.Borel.lWeightSpace C q V Ψ`. The argument `hB` says that the `φ⁺_{i,m}` lie in the
Borel algebra, which is so for an indecomposable Cartan datum of finite type and `q` no root of
unity.

## Main statements

* `Published2.Links.LWeightSpace.lWeightPart_eq`: the two subspaces are equal in category `O`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.LWeightSpace

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V]

/-- **The ℓ-weight spaces of an object of category `O`.** The subspace `lWeightPart` of the proofs
is the official ℓ-weight space, for every object of category `O` and every ℓ-weight. -/
theorem lWeightPart_eq (hB : CategoryO.BorelModes C q) (hV : Borel.IsCategoryO C q V)
    (Ψ : I → PowerSeries ℂ) :
    CategoryO.lWeightPart hB V Ψ = GarsideBaxter.Borel.lWeightSpace C q V Ψ := by
  rw [GarsideBaxter.QChar.lWeightSpace_eq_phiSpace hB.phi_mem hV]
  have h : (⨅ p : I × ℕ, (Algebra.lsmul ℂ ℂ V (CategoryO.phiPos hB p.1 p.2)).maxGenEigenspace
      (PowerSeries.coeff p.2 (Ψ p.1))) = GarsideBaxter.QChar.phiSpace C q V Ψ :=
    iInf_congr fun x => by
      rw [GarsideBaxter.QChar.phiPlus_eq hB.phi_mem]
      rfl
  rw [CategoryO.lWeightPart, h]
  refine inf_eq_right.2 (le_iInf fun i => (iInf_le _ (i, 0)).trans ?_)
  rw [GarsideBaxter.QChar.phiPlus_eq hB.phi_mem, GarsideBaxter.QChar.phiBorel_zero,
    PowerSeries.coeff_zero_eq_constantCoeff]
  exact GarsideBaxter.QChar.maxGenEigenspace_k_le_eigenspace hV.1 i _

end Published2.Links.LWeightSpace
