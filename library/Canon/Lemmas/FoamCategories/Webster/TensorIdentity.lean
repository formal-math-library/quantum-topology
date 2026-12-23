import Canon.Lemmas.FoamCategories.Webster.ScalarTensor

/-!
# Tensoring with a line

For a block with nothing but scalars, tensoring with a bimodule over this block on both sides
that is spanned by one vector of degree `0` is the identity, and so is its derived tensor product.

## Main results

* `FoamCat.Webster.lineTensorIso`: tensoring with such a bimodule is the identity.
* `FoamCat.Webster.isDerivedTensor_id`: the identity is then the derived tensor product.
-/

universe u v

open CategoryTheory MulOpposite

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open RightGradedModuleCat.GradedBimodule (balanced_ext rightAct)

section Generic

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (P : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ)
  (hA : Function.Surjective (algebraMap k A))
  (θ : RestrictScalars k A P.carrier →ₗ[k] k) {x₀ : P.carrier} (hx : x₀ ∈ P.deg 0)
  (h1 : ∀ p : P.carrier, algebraMap k A (θ p) • x₀ = p) (h2 : algebraMap k A (θ x₀) = 1)

include h1 hx in
/-- A linear form dual to a vector of degree `0` that spans the bimodule keeps the degree. -/
theorem tensorFormMap_mem_deg (M : GradedModuleCatB 𝒜) (z : ℤ)
    (x : (bimoduleFunctor φ hφ φ hφ P).obj M)
    (hmem : x ∈ ((bimoduleFunctor φ hφ φ hφ P).obj M).deg z) :
    tensorFormMap φ hφ φ hφ P hA θ M x ∈ M.deg z := by
  induction hmem using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨a, b, m, hm, p, hp, rfl, rfl⟩ := h
    show algebraMap k A (θ p) • (show M from m) ∈ M.deg (a + b)
    by_cases hb : b = 0
    · subst hb
      have h := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 (θ p)) hm
      rw [zero_add] at h
      rwa [add_zero]
    · have hp0 : p ∈ P.deg 0 := by
        rw [← h1 p]
        exact P.algebraMap_smul_mem _ hx
      have h0 : p = 0 := by
        have h := GradedModule.component_of_mem P.isInternal hp
        rw [GradedModule.component_of_mem_ne P.isInternal hp0 (Ne.symm hb)] at h
        exact h.symm
      have hθ : θ p = 0 := (congrArg θ h0).trans (map_zero θ)
      rw [hθ, map_zero, zero_smul]
      exact (M.deg _).zero_mem
  | zero => exact (map_zero (tensorFormMap φ hφ φ hφ P hA θ M)).symm ▸ (M.deg z).zero_mem
  | add x y _ _ hx hy =>
    exact (map_add (tensorFormMap φ hφ φ hφ P hA θ M) x y).symm ▸ (M.deg z).add_mem hx hy
  | neg x _ hx => exact (map_neg (tensorFormMap φ hφ φ hφ P hA θ M) x).symm ▸ (M.deg z).neg_mem hx

/-- The map `m ⊗ p ↦ θ p • m`. -/
noncomputable def lineHom (M : GradedModuleCatB 𝒜) :
    (bimoduleFunctor φ hφ φ hφ P).obj M →ₗ[A] M where
  toFun := tensorFormMap φ hφ φ hφ P hA θ M
  map_add' := tensorFormMap_add φ hφ φ hφ P hA θ M
  map_smul' a x := by
    obtain ⟨r, rfl⟩ := hA a
    exact tensorFormMap_smul φ hφ φ hφ P hA θ M r x

/-- The map `m ↦ m ⊗ x₀`. -/
noncomputable def lineInv (M : GradedModuleCatB 𝒜) :
    M →ₗ[A] (bimoduleFunctor φ hφ φ hφ P).obj M where
  toFun m := tensorOf φ hφ φ hφ P M m x₀
  map_add' m m' := tensorOf_add φ hφ φ hφ P M m m' x₀
  map_smul' a m := by
    obtain ⟨r, rfl⟩ := hA a
    exact (tensorOf_scalar φ hφ φ hφ P M r m x₀).1.trans
      (tensorOf_scalar φ hφ φ hφ P M r m x₀).2.symm

include hx h1 h2 in
/-- Tensoring with such a bimodule is the identity. -/
noncomputable def lineIso : bimoduleFunctor φ hφ φ hφ P ≅ 𝟭 (GradedModuleCatB 𝒜) :=
  NatIso.ofComponents (fun M =>
    { hom := ⟨lineHom φ hφ P hA θ M, tensorFormMap_mem_deg φ hφ P hA θ hx h1 M⟩
      inv := ⟨lineInv φ hφ P hA M, fun z m hm => by
        have h : tensorOf φ hφ φ hφ P M m x₀ ∈ ((bimoduleFunctor φ hφ φ hφ P).obj M).deg (z + 0) :=
          AddSubgroup.subset_closure ⟨z, 0, m, hm, x₀, hx, rfl, rfl⟩
        rwa [add_zero] at h⟩
      hom_inv_id := Subtype.ext (LinearMap.ext fun x => by
        refine DFunLike.congr_fun (balanced_ext
          (f := ((tensorOf φ hφ φ hφ P M).flip x₀).comp (tensorFormMap φ hφ φ hφ P hA θ M))
          (g := AddMonoidHom.id _) fun m p => ?_) x
        show tensorOf φ hφ φ hφ P M (algebraMap k A (θ p) • (show M from m)) x₀ =
          tensorOf φ hφ φ hφ P M (show M from m) p
        rw [(tensorOf_scalar φ hφ φ hφ P M _ _ _).1, h1])
      inv_hom_id := Subtype.ext (LinearMap.ext fun m => by
        show algebraMap k A (θ x₀) • m = m
        rw [h2, one_smul]) })
    fun f => Subtype.ext (LinearMap.ext fun x => tensorFormMap_natural φ hφ φ hφ P hA θ f x)

include hx h1 h2 in
/-- On finite-dimensional modules it is the identity as well. -/
noncomputable def lineFiniteIso [Module.Finite k (RestrictScalars k A P.carrier)] :
    finiteBimoduleFunctor φ hφ φ hφ P ≅
      𝟭 (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _ ((lineIso φ hφ P hA θ hx h1 h2).app M.obj))
    fun f => ObjectProperty.hom_ext _ ((lineIso φ hφ P hA θ hx h1 h2).hom.naturality f.hom)

end Generic

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
  (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls ν) ℤ)
  [hP : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  (hA : Function.Surjective (algebraMap k (TensorProductAlgebra Q ls ν)))
  (θ : RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier →ₗ[k] k)
  {x₀ : P.carrier} (hx : x₀ ∈ P.deg 0)
  (h1 : ∀ p : P.carrier, algebraMap k (TensorProductAlgebra Q ls ν) (θ p) • x₀ = p)
  (h2 : algebraMap k (TensorProductAlgebra Q ls ν) (θ x₀) = 1)

include hA hx h1 h2 in
/-- On finite-dimensional modules, tensoring with such a bimodule is the identity. -/
noncomputable def lineTensorIso : tensorWith P ≅ 𝟭 (Mod C Q D ls ν) :=
  lineFiniteIso (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D) P hA θ hx h1 h2

/-- If tensoring with a bimodule is the identity, so is the derived tensor product. -/
theorem isDerivedTensor_id (e : tensorWith P ≅ 𝟭 (Mod C Q D ls ν)) :
    IsDerivedTensor P (𝟭 _) := by
  refine ⟨hP, ?_⟩
  let τ : (scaledQuasiIso C Q D ls ν).Q ⋙ 𝟭 _ ≅
      termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⋙
        (scaledQuasiIso C Q D ls ν).Q :=
    NatIso.ofComponents (fun K => (scaledQuasiIso C Q D ls ν).Q.mapIso (ObjectProperty.isoMk _
      (HomologicalComplex.Hom.isoOfComponents (fun i => (e.app (K.obj.X i)).symm)
        fun i j _ => (e.inv.naturality (K.obj.d i j)).symm))) fun {K L} g => by
      show (scaledQuasiIso C Q D ls ν).Q.map g ≫ _ = _ ≫ (scaledQuasiIso C Q D ls ν).Q.map _
      rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (scaledQuasiIso C Q D ls ν).Q.map (ObjectProperty.hom_ext _
        (HomologicalComplex.hom_ext _ _ fun i => e.inv.naturality (g.hom.f i)))
  exact ⟨τ.hom, Functor.isLeftDerivedFunctor_of_inverts _ _ τ⟩

end FoamCat.Webster
