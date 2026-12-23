import Canon.FoamCategories.Webster.DerivedTensor
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Derived tensor products over blocks with nothing but scalars

When the first of two blocks has nothing but scalars, tensoring with a bimodule is, on the
underlying vector spaces, a sum of copies of the identity, one for each vector of a basis of the
bimodule. So it keeps quasi-isomorphisms and its derived functor is computed termwise.

## Main results

* `FoamCat.Webster.scaledQuasiIso_termwise_tensorWith`: termwise tensoring keeps
  quasi-isomorphisms.
* `FoamCat.Webster.isDerivedTensor_scalarTensor`: it gives the derived tensor product.
-/

universe u v

open CategoryTheory Limits MulOpposite

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open RightGradedModuleCat.GradedBimodule (tmulHom tmulHom_smul rightAct rightAct_tmul balanced_ext)

section Generic

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (P : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)

/-- An element of a left module as one of the right module through the reflection. -/
abbrev asRight (M : GradedModuleCatB 𝒜) (m : M) : (toRight φ hφ).obj M := m

/-- The tensor `m ⊗ p`, in the left module over the second algebra. -/
noncomputable def tensorOf (M : GradedModuleCatB 𝒜) :
    M →+ P.carrier →+ (bimoduleFunctor φ hφ ψ hψ P).obj M :=
  tmulHom (A := A) (M := ((toRight φ hφ).obj M : Type u))

/-- A tensor is additive in the module. -/
theorem tensorOf_add (M : GradedModuleCatB 𝒜) (m m' : M) (p : P.carrier) :
    tensorOf φ hφ ψ hψ P M (m + m') p =
      tensorOf φ hφ ψ hψ P M m p + tensorOf φ hφ ψ hψ P M m' p :=
  DFunLike.congr_fun (map_add (tensorOf φ hφ ψ hψ P M) m m') p

/-- A scalar moves across a tensor and acts on it. -/
theorem tensorOf_scalar (M : GradedModuleCatB 𝒜) (r : k) (m : M) (p : P.carrier) :
    tensorOf φ hφ ψ hψ P M (algebraMap k A r • m) p =
        tensorOf φ hφ ψ hψ P M m (algebraMap k A r • p) ∧
      algebraMap k B r • tensorOf φ hφ ψ hψ P M m p =
        tensorOf φ hφ ψ hψ P M m (algebraMap k A r • p) := by
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ (tmulHom_smul (asRight φ hφ M m) (algebraMap k A r) p)
    refine congrArg (fun x => tensorOf φ hφ ψ hψ P M x p) ?_
    show algebraMap k A r • m = (AlgHom.opComm φ (op (algebraMap k A r))) • m
    rw [← MulOpposite.algebraMap_apply, AlgHom.commutes]
  · show rightAct (A := A) (ψ (algebraMap k B r)) (tensorOf φ hφ ψ hψ P M m p) = _
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply]
    exact (rightAct_tmul _ _ _).trans
      (congrArg (tensorOf φ hφ ψ hψ P M m) (P.central r p).symm)

variable (hA : Function.Surjective (algebraMap k A))
  (θ : RestrictScalars k A P.carrier →ₗ[k] k)

/-- The map `m ⊗ p ↦ θ p • m` of a linear form `θ` on the bimodule, when the first algebra has
nothing but scalars. -/
noncomputable def tensorFormMap (M : GradedModuleCatB 𝒜) :
    (bimoduleFunctor φ hφ ψ hψ P).obj M →+ M :=
  BalancedTensorProduct.lift (R := A) (M := ((toRight φ hφ).obj M : Type u)) (N := P.carrier)
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
        (fun p : P.carrier => (algebraMap k A (θ p) • (show M from m) : M.carrier))
        fun p q => by
          have h : θ ((p + q : P.carrier) : RestrictScalars k A P.carrier) = θ p + θ q :=
            θ.map_add p q
          show algebraMap k A (θ (p + q : P.carrier)) • (show M from m) = _
          rw [h, map_add, add_smul])
      fun m n => AddMonoidHom.ext fun p => smul_add (A := M.carrier) _ _ _)
    fun m a p => by
      obtain ⟨r, rfl⟩ := hA a
      show algebraMap k A (θ p) • (AlgHom.opComm φ (op (algebraMap k A r))) • (show M from m) =
        algebraMap k A (θ (r • (show RestrictScalars k A P.carrier from p))) • (show M from m)
      rw [← MulOpposite.algebraMap_apply, AlgHom.commutes, map_smul, smul_eq_mul, map_mul,
        mul_smul, GradedModuleCatB.smul_algebraMap_smul]

/-- Its value on an elementary tensor. -/
theorem tensorFormMap_tensorOf (M : GradedModuleCatB 𝒜) (m : M) (p : P.carrier) :
    tensorFormMap φ hφ ψ hψ P hA θ M (tensorOf φ hφ ψ hψ P M m p) =
      algebraMap k A (θ p) • m :=
  rfl

/-- It is additive. -/
theorem tensorFormMap_add (M : GradedModuleCatB 𝒜)
    (x y : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    tensorFormMap φ hφ ψ hψ P hA θ M (x + y) =
      tensorFormMap φ hφ ψ hψ P hA θ M x + tensorFormMap φ hφ ψ hψ P hA θ M y :=
  map_add _ x y

/-- It commutes with the scalars. -/
theorem tensorFormMap_smul (M : GradedModuleCatB 𝒜) (r : k)
    (x : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    tensorFormMap φ hφ ψ hψ P hA θ M (algebraMap k B r • x) =
      algebraMap k A r • tensorFormMap φ hφ ψ hψ P hA θ M x := by
  refine DFunLike.congr_fun (balanced_ext
    (f := (tensorFormMap φ hφ ψ hψ P hA θ M).comp (rightAct (A := A) (ψ (algebraMap k B r))))
    (g := (DistribSMul.toAddMonoidHom M.carrier (algebraMap k A r)).comp
      (tensorFormMap φ hφ ψ hψ P hA θ M)) fun m p => ?_) x
  refine ((congrArg (tensorFormMap φ hφ ψ hψ P hA θ M)
    (tensorOf_scalar φ hφ ψ hψ P M r (show M from m) p).2).trans
    (tensorFormMap_tensorOf φ hφ ψ hψ P hA θ M (show M from m) _)).trans ?_
  show algebraMap k A (θ (r • (show RestrictScalars k A P.carrier from p))) • (show M from m) =
    algebraMap k A r • algebraMap k A (θ p) • (show M from m)
  rw [map_smul, smul_eq_mul, map_mul, mul_smul]

/-- It is natural in the module. -/
theorem tensorFormMap_natural {M N : GradedModuleCatB 𝒜} (f : M ⟶ N)
    (x : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    tensorFormMap φ hφ ψ hψ P hA θ N (((bimoduleFunctor φ hφ ψ hψ P).map f).1 x) =
      f.1 (tensorFormMap φ hφ ψ hψ P hA θ M x) := by
  refine DFunLike.congr_fun (balanced_ext
    (f := (tensorFormMap φ hφ ψ hψ P hA θ N).comp
      (LinearMap.toAddMonoidHom ((bimoduleFunctor φ hφ ψ hψ P).map f).1))
    (g := (LinearMap.toAddMonoidHom f.1).comp (tensorFormMap φ hφ ψ hψ P hA θ M))
    fun m p => ?_) x
  exact (map_smul f.1 _ (show M from m)).symm

/-- The maps of a basis add up to the identity. -/
theorem sum_tensorOf_tensorFormMap {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (RestrictScalars k A P.carrier)) (M : GradedModuleCatB 𝒜)
    (x : (bimoduleFunctor φ hφ ψ hψ P).obj M) :
    ∑ a, tensorOf φ hφ ψ hψ P M (tensorFormMap φ hφ ψ hψ P hA (b.coord a) M x) (b a) = x := by
  refine Eq.trans (AddMonoidHom.finsetSum_apply
    (fun a => ((tensorOf φ hφ ψ hψ P M).flip (b a)).comp
      (tensorFormMap φ hφ ψ hψ P hA (b.coord a) M)) Finset.univ x).symm ?_
  refine DFunLike.congr_fun (balanced_ext (g := AddMonoidHom.id _) fun m p => ?_) x
  refine (AddMonoidHom.finsetSum_apply _ _ _).trans ?_
  show ∑ a, tensorOf φ hφ ψ hψ P M
    (algebraMap k A (b.coord a p) • (show M from m)) (b a) = tensorOf φ hφ ψ hψ P M m p
  refine (Finset.sum_congr rfl fun a _ => (tensorOf_scalar φ hφ ψ hψ P M _ _ _).1).trans ?_
  rw [← map_sum]
  exact congrArg (tensorOf φ hφ ψ hψ P M m)
    (b.sum_repr (show RestrictScalars k A P.carrier from p))

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- A finite-dimensional bimodule has a finite basis over the scalars. -/
theorem exists_basis_restrictScalars [hP : Module.Finite k (RestrictScalars k A P.carrier)] :
    ∃ n, Nonempty (Module.Basis (Fin n) k (RestrictScalars k A P.carrier)) := by
  let _ : Module k P.carrier := Module.compHom P.carrier (algebraMap k A)
  have : Module.Finite k P.carrier := hP
  have : Module.Free k P.carrier := Module.Free.of_divisionRing k P.carrier
  exact ⟨_, ⟨(Module.finBasis k P.carrier :)⟩⟩

end Generic

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
  [hP : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier)]
  (hA : Function.Surjective (algebraMap k (TensorProductAlgebra Q ls ν)))

/-- The underlying vector space of the tensor product. -/
noncomputable abbrev tensorVector : Mod C Q D ls ν ⥤ ModuleCat.{max u v} k :=
  tensorWith P ⋙ toVector C Q D ls'

/-- The map `m ↦ m ⊗ p`. -/
noncomputable def tensorIn (p : P.carrier) : toVector C Q D ls ⟶ tensorVector P where
  app M := ModuleCat.ofHom
    (X := ((toVector C Q D ls).obj M : Type _)) (Y := ((tensorVector P).obj M : Type _))
    { toFun := fun m => tensorOf (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
          (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P M.obj (ofVector m) p
      map_add' := fun m m' => tensorOf_add (TensorProductAlgebra.flipHom Q ls)
          (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D)
          P M.obj (ofVector m) (ofVector m') p
      map_smul' := fun r m => (tensorOf_scalar (TensorProductAlgebra.flipHom Q ls)
          (unop_flipHom_mem C Q D) _ (unop_flipHom_mem C Q D) P M.obj r (ofVector m) p).1.trans
        (tensorOf_scalar (TensorProductAlgebra.flipHom Q ls)
          (unop_flipHom_mem C Q D) _ (unop_flipHom_mem C Q D) P M.obj r (ofVector m) p).2.symm }
  naturality M N f := by
    ext m
    rfl

/-- The map `m ⊗ p ↦ θ p • m`, natural in the module. -/
noncomputable def tensorOut
    (θ : RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier →ₗ[k] k) :
    tensorVector P ⟶ toVector C Q D ls where
  app M := ModuleCat.ofHom
    (X := ((tensorVector P).obj M : Type _)) (Y := ((toVector C Q D ls).obj M : Type _))
    { toFun := tensorFormMap (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
          (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P hA θ M.obj
      map_add' := fun x y => tensorFormMap_add (TensorProductAlgebra.flipHom Q ls)
          (unop_flipHom_mem C Q D) (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D)
          P hA θ M.obj x y
      map_smul' := fun r x => tensorFormMap_smul (TensorProductAlgebra.flipHom Q ls)
          (unop_flipHom_mem C Q D)
          (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P hA θ M.obj r x }
  naturality M N f := by
    ext x
    exact tensorFormMap_natural (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
          (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P hA θ f.hom x

include hA in
/-- Termwise tensoring keeps quasi-isomorphisms. -/
theorem scaledQuasiIso_termwise_tensorWith {K L : Cplx C Q D ls ν} (f : K ⟶ L)
    (hf : scaledQuasiIso C Q D ls ν f) :
    scaledQuasiIso C Q D ls' ν'
      ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).map f) := by
  classical
  have hres : ∀ {m : ℕ} (lt : Fin m → I → ℕ) (μ : Multiset I), (ModuleCat.restrictScalars.{max u v}
      (algebraMap k (TensorProductAlgebra Q lt μ))).PreservesHomology := fun lt μ =>
    ((Functor.exact_tfae (ModuleCat.restrictScalars.{max u v}
      (algebraMap k (TensorProductAlgebra Q lt μ)))).out 1 2).1 fun S hS => by
      rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
      exact hS
  have := hres ls ν
  have := hres ls' ν'
  have : (toVector C Q D ls' (ν := ν')).Additive := ⟨rfl⟩
  let F₀ := (toVector C Q D ls (ν := ν)).mapHomologicalComplex (ComplexShape.up ℤ)
  let F₁ := (tensorVector P).mapHomologicalComplex (ComplexShape.up ℤ)
  have h₀ : QuasiIso (F₀.map f.hom) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology
      (((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls
        ν).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
      (ModuleCat.restrictScalars.{max u v} (algebraMap k (TensorProductAlgebra Q ls ν)))
      (hφ := hf)
  suffices h : QuasiIso (F₁.map f.hom) from
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (ModuleCat.restrictScalars.{max u v} (algebraMap k (TensorProductAlgebra Q ls' ν')))).1 h
  refine ⟨fun n => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  obtain ⟨_, ⟨b⟩⟩ := exists_basis_restrictScalars P
  let ι := fun a => NatTrans.mapHomologicalComplex (tensorIn P (b a)) (ComplexShape.up ℤ)
  let π := fun a => NatTrans.mapHomologicalComplex (tensorOut P hA (b.coord a)) (ComplexShape.up ℤ)
  have hsum : ∀ X, ∑ a, (π a).app X ≫ (ι a).app X = 𝟙 (F₁.obj X) := fun X => by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    rw [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum, HomologicalComplex.id_f]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_id, LinearMap.id_apply]
    exact sum_tensorOf_tensorFormMap (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
          (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) P hA b (X.X q).obj x
  have := h₀.quasiIsoAt n
  refine ⟨⟨∑ a, HomologicalComplex.homologyMap ((π a).app L.obj) n ≫
    inv (HomologicalComplex.homologyMap (F₀.map f.hom) n) ≫
      HomologicalComplex.homologyMap ((ι a).app K.obj) n, ?_, ?_⟩⟩
  · calc _ = ∑ a, HomologicalComplex.homologyMap ((π a).app K.obj) n ≫
          HomologicalComplex.homologyMap ((ι a).app K.obj) n := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, (π a).naturality,
            HomologicalComplex.homologyMap_comp, Category.assoc, IsIso.hom_inv_id_assoc]
      _ = _ := by
          rw [← HomologicalComplex.homologyMap_id, ← hsum K.obj]
          refine Eq.trans ?_ ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} k)
            (ComplexShape.up ℤ) n).map_sum _ _).symm
          exact Finset.sum_congr rfl fun a _ =>
            (HomologicalComplex.homologyMap_comp _ _ n).symm
  · calc _ = ∑ a, HomologicalComplex.homologyMap ((π a).app L.obj) n ≫
          HomologicalComplex.homologyMap ((ι a).app L.obj) n := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp,
            ← (ι a).naturality, HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id_assoc]
      _ = _ := by
          rw [← HomologicalComplex.homologyMap_id, ← hsum L.obj]
          refine Eq.trans ?_ ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} k)
            (ComplexShape.up ℤ) n).map_sum _ _).symm
          exact Finset.sum_congr rfl fun a _ =>
            (HomologicalComplex.homologyMap_comp _ _ n).symm

/-- Tensoring termwise, on the derived categories. -/
noncomputable def scalarTensor :
    ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν' :=
  Localization.Construction.lift
    (termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⋙
      (scaledQuasiIso C Q D ls' ν').Q)
    fun _ _ f hf => Localization.inverts (scaledQuasiIso C Q D ls' ν').Q _ _
      (scaledQuasiIso_termwise_tensorWith P hA f hf)

/-- On a complex it is the termwise tensor product. -/
theorem scalarTensor_obj (L : Cplx C Q D ls ν) :
    (scalarTensor P hA).obj ((scaledQuasiIso C Q D ls ν).Q.obj L) =
      (scaledQuasiIso C Q D ls' ν').Q.obj
        ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj L) :=
  rfl

/-- It is the derived tensor product. -/
theorem isDerivedTensor_scalarTensor : IsDerivedTensor P (scalarTensor P hA) := by
  refine ⟨hP, ?_⟩
  let e : (scaledQuasiIso C Q D ls ν).Q ⋙ scalarTensor P hA ≅
      termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ⋙
        (scaledQuasiIso C Q D ls' ν').Q :=
    eqToIso (Localization.Construction.fac _ _)
  exact ⟨e.hom, Functor.isLeftDerivedFunctor_of_inverts _ _ e⟩

include hA in
/-- Every derived tensor product with the bimodule is, on a complex, the termwise tensor
product. -/
theorem nonempty_iso_termwise_of_isDerivedTensor
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) (L : Cplx C Q D ls ν) :
    Nonempty (K.obj ((scaledQuasiIso C Q D ls ν).Q.obj L) ≅
      (scaledQuasiIso C Q D ls' ν').Q.obj
        ((termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)).obj L)) := by
  obtain ⟨_, α, hα⟩ := hK
  obtain ⟨_, β, hβ⟩ := isDerivedTensor_scalarTensor P hA
  exact ⟨(Functor.leftDerivedUnique (LF := K) (LF' := scalarTensor P hA) (α := α) (α'₂ := β)
    (W := scaledQuasiIso C Q D ls ν)).app _ ≪≫ eqToIso (scalarTensor_obj P hA L)⟩

end FoamCat.Webster
