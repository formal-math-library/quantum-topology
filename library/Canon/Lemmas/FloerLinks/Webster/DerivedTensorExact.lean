/-
Derived tensor products over blocks are exact and graded.
-/
import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.FloerLinks.Webster.DerivedExact

/-!
# Derived tensor products are exact and graded

Tensoring with a graded bimodule commutes with the shifts of the grading, so its left derived
functor exists, is exact and is graded, given resolutions of the modules of the source block.

## Main results

* `FloerLinks.Webster.exists_isDerivedTensor`: derived tensor products exist.
* `FloerLinks.Webster.isBlockExactGraded_of_isDerivedTensor`: they are exact and graded.
-/

universe u v w

open CategoryTheory

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}

section Bimodule

variable {A B : Type w} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

open RightGradedModuleCat.GradedBimodule MulOpposite in
omit [GradedAlgebra ℬ] in
/-- The degrees of the tensor product with a shifted module lie among the shifted degrees. -/
theorem tensorDeg_shift_le (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (M : GradedModuleCatB 𝒜) (a n : ℤ) :
    tensorDeg P ((toRight φ hφ).obj (M.shift a)) n ≤
      tensorDeg P ((toRight φ hφ).obj M) (n - a) := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨i, j, m, hm, p, hp, rfl, rfl⟩
  exact AddSubgroup.subset_closure ⟨i - a, j, m, hm, p, hp, by ring, rfl⟩

open RightGradedModuleCat.GradedBimodule MulOpposite in
omit [GradedAlgebra ℬ] in
/-- The shifted degrees lie among those of the tensor product with a shifted module. -/
theorem tensorDeg_le_shift (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (M : GradedModuleCatB 𝒜) (a n : ℤ) :
    tensorDeg P ((toRight φ hφ).obj M) (n - a) ≤
      tensorDeg P ((toRight φ hφ).obj (M.shift a)) n := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨i, j, m, hm, p, hp, hij, rfl⟩
  refine AddSubgroup.subset_closure ⟨i + a, j, m, ?_, p, hp, by omega, rfl⟩
  show m ∈ M.deg (i + a - a)
  rw [add_sub_cancel_right]
  exact hm

open MulOpposite in
/-- The isomorphism at one module. -/
noncomputable def bimoduleShiftHom (φ : A →ₐ[k] Aᵐᵒᵖ)
    (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n) (ψ : B →ₐ[k] Bᵐᵒᵖ)
    (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (a : ℤ) (M : GradedModuleCatB 𝒜) :
    (bimoduleFunctor φ hφ ψ hψ P).obj (M.shift a) ≅
      ((bimoduleFunctor φ hφ ψ hψ P).obj M).shift a where
  hom := ⟨{ toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun n _ hx => tensorDeg_shift_le φ hφ P M a n hx⟩
  inv := ⟨{ toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun n _ hx => tensorDeg_le_shift φ hφ P M a n hx⟩
  hom_inv_id := GradedModuleCatB.hom_ext_apply fun _ => rfl
  inv_hom_id := GradedModuleCatB.hom_ext_apply fun _ => rfl

open MulOpposite in
/-- The functor of a graded bimodule commutes with the shifts of the grading. -/
noncomputable def bimoduleFunctorShiftIso (φ : A →ₐ[k] Aᵐᵒᵖ)
    (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n) (ψ : B →ₐ[k] Bᵐᵒᵖ)
    (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) (a : ℤ) :
    GradedModuleCatB.shiftFunctor 𝒜 a ⋙ bimoduleFunctor φ hφ ψ hψ P ≅
      bimoduleFunctor φ hφ ψ hψ P ⋙ GradedModuleCatB.shiftFunctor ℬ a :=
  NatIso.ofComponents (bimoduleShiftHom φ hφ ψ hψ P a)
    fun _ => GradedModuleCatB.hom_ext_apply fun _ => rfl

/-- The functor of a graded bimodule on finite-dimensional modules commutes with the shifts of
the grading. -/
noncomputable def finiteBimoduleShiftIso (φ : A →ₐ[k] Aᵐᵒᵖ)
    (hφ : ∀ n, ∀ a ∈ 𝒜 n, MulOpposite.unop (φ a) ∈ 𝒜 n) (ψ : B →ₐ[k] Bᵐᵒᵖ)
    (hψ : ∀ n, ∀ b ∈ ℬ n, MulOpposite.unop (ψ b) ∈ ℬ n)
    (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)
    [Module.Finite k (RestrictScalars k A P.carrier)] (a : ℤ) :
    GradedModuleCatB.finiteShift a ⋙ finiteBimoduleFunctor φ hφ ψ hψ P ≅
      finiteBimoduleFunctor φ hφ ψ hψ P ⋙ GradedModuleCatB.finiteShift a :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
      ((bimoduleFunctorShiftIso φ hφ ψ hψ P a).app M.obj))
    fun f => ObjectProperty.hom_ext _
      ((bimoduleFunctorShiftIso φ hφ ψ hψ P a).hom.naturality f.hom)

end Bimodule

/-- Derived tensor products with finite-dimensional graded bimodules exist. -/
theorem exists_isDerivedTensor (h : HasUpperResolutions C Q D ls ν)
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)] :
    ∃ K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν',
      IsDerivedTensor P K := by
  obtain ⟨K, hK⟩ := exists_isLeftDerived C Q D h (tensorWith P)
    (isDegreeBounded_tensorWith C Q D P)
  exact ⟨K, inferInstance, hK⟩

/-- Derived tensor products are exact and graded. -/
theorem isBlockExactGraded_of_isDerivedTensor (h : HasUpperResolutions C Q D ls ν)
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) : IsBlockExactGraded C Q D K := by
  obtain ⟨_, hK⟩ := hK
  exact isBlockExactGraded_of_isLeftDerived h
    (fun a => ⟨finiteBimoduleShiftIso _ _ _ _ P (-a)⟩) hK

end FloerLinks.Webster
