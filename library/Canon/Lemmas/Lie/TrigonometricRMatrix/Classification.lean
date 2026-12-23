import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Existence
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleCayley

/-!
# The trigonometric solutions of the triples

For a triple on the extended diagram the first set of labels is proper and independent, the triple
acts on `Δ₁` and has one isomorphism with the prescribed values. The tensors built from it do not
depend on the root vectors, and each is a nondegenerate trigonometric solution.

## Main results

* `LieAlgebra.BelavinDrinfeld.triple_wellDefined`: the properties of a triple.
* `LieAlgebra.BelavinDrinfeld.trigonometricRMatrix_independent`: independence of the root vectors.
* `LieAlgebra.BelavinDrinfeld.trigonometricRMatrix_isSolution`: the solutions.
-/

noncomputable section

open Module LieModule TensorProduct Set

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  {b : (IsKilling.rootSystem H).Base} {θ : H.root} {E F : Option b.support → g}

/-- The first set of a triple is proper and independent, the triple acts on `Δ₁` and has exactly
one isomorphism. -/
theorem triple_wellDefined (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g) (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) :
    (∃ o, o ∉ T.source) ∧
      LinearIndependent ℂ (fun γ : T.source => extendedSimpleRoot b θ hθ γ) ∧
      (∀ x, IsSourceRoot hθ T.source x →
        ∃ β : H.root, T.Maps x ((IsKilling.rootSystem H).root β)) ∧
      ∃! ϑ, IsTripleIsomorphism T E F ϑ := by
  have hex := existsUnique_isTripleIsomorphism hθ hEF hB hB_symm hB_inv T
  obtain ⟨ϑ, hϑ, -⟩ := id hex
  exact ⟨T.exists_notMem_source,
    linearIndependent_extendedSimpleRoot hθ T.exists_notMem_source,
    fun _ hx ↦ hϑ.exists_maps hEF hx, hex⟩

/-- The tensor of a triple does not depend on the normalised root vectors. -/
theorem trigonometricRMatrix_independent {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e e' : Dual ℂ H → g)
    (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H)
    (he : IsNormalisedRootVectors B H e) (he' : IsNormalisedRootVectors B H e') :
    trigonometricRMatrix T e ϑ r₀ = trigonometricRMatrix T e' ϑ r₀ :=
  trigonometricRMatrix_eq_of_isNormalisedRootVectors T he he' ϑ r₀

/-- The tensor of a triple is a nondegenerate trigonometric solution. -/
theorem trigonometricRMatrix_isSolution (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g) (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e : Dual ℂ H → g)
    (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H)
    (he : IsNormalisedRootVectors B H e) (hϑ : IsTripleIsomorphism T E F ϑ)
    (hr₀ : IsCompatibleCartanPart T r₀) :
    IsDifferenceYangBaxterSolution (trigonometricRMatrix T e ϑ r₀) univ ∧
      IsNondegenerateOn (trigonometricRMatrix T e ϑ r₀) univ ∧
      IsTrigonometric (trigonometricRMatrix T e ϑ r₀) :=
  IsLoopCayley.trigonometricRMatrix_solution hθ he hEF hϑ hB_symm hB_inv hB
    (isLoopCayley_tripleOperator hθ he hEF hϑ hB hB_symm hB_inv hr₀)

end LieAlgebra.BelavinDrinfeld

end
