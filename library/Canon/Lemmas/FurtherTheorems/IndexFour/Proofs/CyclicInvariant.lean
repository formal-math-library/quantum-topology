import Canon.Lemmas.FurtherTheorems.IndexFour.Pair
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CyclicTower
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.FirstLevel
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.TowerInvariant
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.TracialFactor

/-!
# The standard invariant of the subfactor of an automorphism

The subfactor `{x ⊕ θ x}` of the matrices over a factor has the standard invariant that the outer
period and the obstruction of `θ` decide.

## Main results

* `FurtherTheorems.IndexFour.IsCyclicPair.isJonesTower`: the tower of the subfactor.
* `FurtherTheorems.IndexFour.IsCyclicPair.haveIsomorphicStandardInvariants`
-/

universe u v

open scoped TensorProduct
open VonNeumannAlgebra (jonesIndex)

namespace FurtherTheorems.IndexFour

open TensorTower Subfactor Subfactor.JonesAmplification Crossed

section Tower

variable {H A : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {θ : A ≃⋆ₐ[ℂ] A} {φ : A →ₗ[ℂ] ℂ}

/-- **The tower of the subfactor of an automorphism.** -/
theorem IsCyclicPair.isJonesTower (hp : IsCyclicPair θ N M) (hφ : IsTracialFactor φ)
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hidx : jonesIndex N M ≠ ⊤) :
    IsJonesTower N M (fixedLevel phase (rot θ)) (fun k => jones 2 k ⊗ₜ[ℂ] (1 : Crossed θ))
      (ampTr TensorTower.tr (extendTrace θ φ)) := by
  obtain ⟨Ψ, hΨ⟩ := hp
  let j : Matrix (Fin 2) (Fin 2) A ≃⋆ₐ[ℂ] fixedLevel phase (rot θ) 1 :=
    StarAlgEquiv.ofBijective ((matrixHom θ).codRestrict _ matrixHom_mem)
      ⟨fun x y hxy => matrixHom_injective (congrArg Subtype.val hxy), fun y => by
        obtain ⟨b, hb⟩ := exists_matrixHom_eq y.2
        exact ⟨b, Subtype.ext hb⟩⟩
  exact isJonesTower_of_starAlgEquiv hN hM hNM hidx (isAlgebraicJonesTower_cyclic hφ) (Ψ.trans j)
    fun x => matrixHom_mem_zero_iff.trans (hΨ x).symm

/-- The standard invariant of the subfactor of an automorphism is decided by the outer period and
the obstruction: the statement for the algebras alone. -/
theorem IsCyclicPair.haveIsomorphicStandardInvariants_of_isTracialFactor {K A' : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {N' M' : VonNeumannAlgebra K}
    [Ring A'] [StarRing A'] [Algebra ℂ A'] [StarModule ℂ A'] {θ' : A' ≃⋆ₐ[ℂ] A'} {n : ℕ} {u : A}
    {u' : A'} {γ : ℂ} {φ' : A' →ₗ[ℂ] ℂ} (h : IsTwist θ n u γ) (h' : IsTwist θ' n u' γ)
    (hp : IsCyclicPair θ N M) (hp' : IsCyclicPair θ' N' M') (hE : IsExtremal N M)
    (hE' : IsExtremal N' M') (hφ : IsTracialFactor φ) (hφ' : IsTracialFactor φ') :
    HaveIsomorphicStandardInvariants N M N' M' :=
  haveIsomorphicStandardInvariants_of_lattice
    (hp.isJonesTower hφ hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1)
    (hp'.isJonesTower hφ' hE'.1 hE'.2.1 hE'.2.2.1 hE'.2.2.2.1)
    (lattice_isomorphic_cyclic h h' hφ hφ' _ _)

end Tower

/-- **The subfactors of two automorphisms with the same outer period and the same obstruction have
isomorphic standard invariants.** -/
theorem IsCyclicPair.haveIsomorphicStandardInvariants {H L : Type u} {K J : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    {N M : VonNeumannAlgebra H} {N' M' : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
    {P' : VonNeumannAlgebra J} {θ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra}
    {θ' : P'.toStarSubalgebra ≃⋆ₐ[ℂ] P'.toStarSubalgebra} {n : ℕ} {u : P.toStarSubalgebra}
    {u' : P'.toStarSubalgebra} {γ : ℂ} (h : IsTwist θ n u γ) (h' : IsTwist θ' n u' γ)
    (hp : IsCyclicPair θ N M) (hp' : IsCyclicPair θ' N' M') (hP : P.IsIIOneFactor)
    (hP' : P'.IsIIOneFactor) (hE : IsExtremal N M) (hE' : IsExtremal N' M') :
    HaveIsomorphicStandardInvariants N M N' M' := by
  obtain ⟨φ, hφ⟩ := exists_isTracialFactor hP
  obtain ⟨φ', hφ'⟩ := exists_isTracialFactor hP'
  exact hp.haveIsomorphicStandardInvariants_of_isTracialFactor h h' hp' hE hE' hφ hφ'

end FurtherTheorems.IndexFour
