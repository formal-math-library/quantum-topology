import Canon.Lemmas.GeometricCanonicalBasis.GenericallyLisse

/-!
# Direct summands of constructible and lisse complexes

Direct summands of constructible complexes are constructible, and direct summands of lisse complexes
on an irreducible scheme are lisse.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedCategory

universe u

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A class of objects that is closed under kernels is stable under retracts. -/
theorem isStableUnderRetracts_of_isClosedUnderKernels {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) [P.IsClosedUnderKernels] : P.IsStableUnderRetracts where
  of_retract {X Y} r h := P.prop_of_isLimit_kernelFork (f := 𝟙 Y - r.r ≫ r.i)
    (k := KernelFork.ofι r.i (by simp)) (KernelFork.IsLimit.ofι' _ _ fun g hg ↦ ⟨g ≫ r.r, by
      rw [Category.assoc, ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← hg, Preadditive.comp_sub,
        Category.comp_id]⟩) h h

/-- Let `P` be a class of objects that is stable under retracts. The bounded complexes with
cohomology in `P` are stable under retracts. -/
theorem isStableUnderRetracts_of_homology {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    [HasDerivedCategory 𝒜] (P : ObjectProperty 𝒜) [P.IsStableUnderRetracts] :
    ObjectProperty.IsStableUnderRetracts fun K : Plus 𝒜 ↦
      (∃ n : ℤ, K.IsLE n) ∧ ∀ i, P ((Plus.homologyFunctor 𝒜 i).obj K) where
  of_retract r := fun ⟨⟨n, hn⟩, h⟩ ↦ ⟨⟨n, (plus_isLE_iff _ n).2 fun i hi ↦
    .of_mono (r.map (Plus.homologyFunctor 𝒜 i)).i ((plus_isLE_iff _ n).1 hn i hi)⟩,
      fun i ↦ P.prop_of_retract (r.map (Plus.homologyFunctor 𝒜 i)) (h i)⟩

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

instance [NoetherianSpace X] :
    ObjectProperty.IsStableUnderRetracts (AdicSheaf.IsConstructible (ℓ := ℓ) (X := X)) :=
  isStableUnderRetracts_of_isClosedUnderKernels _

instance [NoetherianSpace X] :
    ObjectProperty.IsStableUnderRetracts (AdicComplex.IsConstructible (ℓ := ℓ) (X := X)) :=
  isStableUnderRetracts_of_homology AdicSheaf.IsConstructible

instance [IrreducibleSpace X] :
    ObjectProperty.IsStableUnderRetracts (AdicComplex.IsLisse (ℓ := ℓ) (X := X)) :=
  have := isStableUnderRetracts_of_isClosedUnderKernels (AdicSheaf.IsLisse (ℓ := ℓ) (X := X))
  isStableUnderRetracts_of_homology AdicSheaf.IsLisse

end ComparisonTheorems.GeometricCanonicalBasis
