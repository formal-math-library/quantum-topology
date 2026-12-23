/-
Singular cohomology under a change of coefficients.
-/
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Change of coefficients

A semilinear map of coefficients gives a map on singular cohomology.  For a field `k` and a
`k`-algebra `K` the combinations of classes of `X` with coefficients in `k` are classes with
coefficients in `K`, and these are all of them if the cohomology `H^q(X; k)` is finite-dimensional.

## Main definitions

* `FurtherNotions.WeightFiltration.coefficientMap X q f`: the map on cohomology.
* `FurtherNotions.WeightFiltration.realClass X q`: the real class of a rational one.
* `FurtherNotions.WeightFiltration.coefficientTensor k K X q`: the map from `K ⊗ H^q(X; k)` to
  `H^q(X; K)`.

## Main results

* `FurtherNotions.WeightFiltration.coefficientTensor_injective`
* `FurtherNotions.WeightFiltration.coefficientTensor_bijective`
* `FurtherNotions.WeightFiltration.coefficientTensor_map`: the map is natural in the space.
-/

open AlgebraicTopology Module
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.WeightFiltration

universe u v v' w w'

section Semilinear

variable {k : Type v} {k' : Type v'} [CommRing k] [CommRing k'] {h : k →+* k'} {A : Type w}
  {B : Type w'} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k' B] {X Y : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}

variable (k k') in
/-- An additive map of coefficients commutes with the coboundary. -/
theorem singularCoboundary_comp (f : A →+ B) (φ : singularCochain X A q) :
    singularCoboundary k' X B q (f ∘ φ) = f ∘ singularCoboundary k X A q φ :=
  funext fun σ => by simp [singularCoboundary]

variable (X q) in
/-- The cocycle with the images of the values of a cocycle. -/
def coefficientCocycle (f : A →ₛₗ[h] B) :
    singularCocyclesB k X A q →ₛₗ[h] singularCocyclesB k' X B q where
  toFun φ := ⟨f ∘ φ.1, LinearMap.mem_ker.2 <|
    (singularCoboundary_comp k k' (f : A →+ B) φ.1).trans <| by
      rw [show singularCoboundary k X A q φ.1 = 0 from φ.2]
      exact funext fun σ => map_zero f⟩
  map_add' φ ψ := Subtype.ext (funext fun σ => map_add f _ _)
  map_smul' r φ := Subtype.ext (funext fun σ => map_smulₛₗ f r _)

variable (X q) in
/-- The **change of coefficients** on cohomology. -/
def coefficientMap (f : A →ₛₗ[h] B) :
    singularCohomologyB k X A q →ₛₗ[h] singularCohomologyB k' X B q :=
  Submodule.mapQ _ _ (coefficientCocycle X q f) <| by
    rintro ⟨φ, hφ⟩ hb
    show f ∘ φ ∈ singularCoboundariesB k' X B q
    cases q with
    | zero =>
      obtain rfl : φ = 0 := (Submodule.mem_bot k).1 hb
      exact (Submodule.mem_bot k').2 (funext fun σ => map_zero f)
    | succ q =>
      obtain ⟨η, rfl⟩ : φ ∈ LinearMap.range (singularCoboundary k X A q) := hb
      exact ⟨_, singularCoboundary_comp k k' (f : A →+ B) η⟩

/-- The change of coefficients is natural in the space. -/
theorem coefficientMap_map (f : A →ₛₗ[h] B) (g : C(X, Y)) (c : singularCohomologyB k Y A q) :
    coefficientMap X q f (singularCohomologyB.map k A q g c) =
      singularCohomologyB.map k' B q g (coefficientMap Y q f c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The change to coefficients that contain the old ones as a summand is injective. -/
theorem coefficientMap_injective {f : A →ₛₗ[h] B} {π : B →+ A} (hπ : ∀ a, π (f a) = a) :
    Function.Injective (coefficientMap X q f) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have hφ : f ∘ φ.1 ∈ singularCoboundariesB k' X B q :=
    (Submodule.Quotient.mk_eq_zero ((singularCoboundariesB k' X B q).submoduleOf _)).1 hc
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show φ.1 ∈ singularCoboundariesB k X A q
  rw [← show π ∘ f ∘ φ.1 = φ.1 from funext fun σ => hπ _]
  cases q with
  | zero =>
    rw [(Submodule.mem_bot k').1 hφ]
    exact (Submodule.mem_bot k).2 (funext fun σ => map_zero π)
  | succ q =>
    obtain ⟨η, hη⟩ := hφ
    exact ⟨π ∘ η, by rw [singularCoboundary_comp k' k, hη]⟩

variable (X q) in
/-- The **real class** of a rational cohomology class. -/
abbrev realClass : singularCohomologyB ℚ X ℚ q →ₛₗ[Rat.castHom ℝ] singularCohomologyB ℝ X ℝ q :=
  coefficientMap X q (Rat.castHom ℝ).toSemilinearMap

variable (X q) in
/-- A rational class whose real class vanishes is zero. -/
theorem realClass_injective : Function.Injective (realClass X q) := by
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  exact coefficientMap_injective (π := π.toAddMonoidHom) (LinearMap.congr_fun hπ)

end Semilinear

section BaseChange

variable {k : Type} [Field k] {K : Type} [CommRing K] [Algebra k K] {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y] {q : ℕ}

/-- The Kronecker pairing is natural in the coefficients. -/
theorem kronecker_coefficientMap {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module k A]
    [Module k B] (f : A →ₗ[k] B) (c : singularCohomologyB k X A q) :
    singularCohomologyB.kronecker k X B q (coefficientMap X q f c) =
      f ∘ₗ singularCohomologyB.kronecker k X A q c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine LinearMap.ext fun z => ?_
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat _ q z
  have h : singularChainEval k q (f ∘ φ.1) = f ∘ₗ singularChainEval k q φ.1 :=
    singularChain_linearMap_ext k fun σ => by
      rw [LinearMap.comp_apply, singularChainEval_singularSimplexChain,
        singularChainEval_singularSimplexChain]
      rfl
  refine (singularCohomologyB.kronecker_mk_homologyπ k (coefficientCocycle X q f φ) z).trans ?_
  refine (LinearMap.congr_fun h _).trans ?_
  exact congrArg f (singularCohomologyB.kronecker_mk_homologyπ k φ z).symm

variable (k K X q) in
/-- The class with coefficients in an algebra of a combination of classes. -/
def coefficientTensor : K ⊗[k] singularCohomologyB k X k q →ₗ[K] singularCohomologyB K X K q :=
  letI := Module.compHom (singularCohomologyB K X K q) (algebraMap k K)
  haveI : IsScalarTower k K (singularCohomologyB K X K q) := .of_algebraMap_smul fun _ _ => rfl
  LinearMap.liftBaseChange K
    { toFun := coefficientMap X q (algebraMap k K).toSemilinearMap
      map_add' := map_add _
      map_smul' := (coefficientMap X q (algebraMap k K).toSemilinearMap).map_smulₛₗ }

/-- The map on a multiple of a class. -/
theorem coefficientTensor_tmul (a : K) (c : singularCohomologyB k X k q) :
    coefficientTensor k K X q (a ⊗ₜ c) =
      a • coefficientMap X q (algebraMap k K).toSemilinearMap c := rfl

/-- The map is natural in the space. -/
theorem coefficientTensor_map (f : C(X, Y)) (x : K ⊗[k] singularCohomologyB k Y k q) :
    coefficientTensor k K X q ((singularCohomologyB.map k k q f).baseChange K x) =
      singularCohomologyB.map K K q f (coefficientTensor k K Y q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a c =>
    rw [LinearMap.baseChange_tmul, coefficientTensor_tmul, coefficientMap_map,
      coefficientTensor_tmul, map_smul]

variable (k K X q) in
/-- The cohomology with coefficients in an algebra does not depend on the ring of scalars. -/
def scalarsEquiv : singularCohomologyB k X K q ≃+ singularCohomologyB K X K q :=
  AddEquiv.ofBijective (coefficientMap X q
      ({ toFun := id
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => Algebra.smul_def _ _ } : K →ₛₗ[algebraMap k K] K)).toAddMonoidHom
    ⟨coefficientMap_injective (π := AddMonoidHom.id K) fun _ => rfl, fun c => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      exact ⟨Submodule.Quotient.mk
        ⟨φ.1, (singularCoboundary_comp K k (AddMonoidHom.id K) φ.1).trans φ.2⟩, rfl⟩⟩

/-- A multiple of a class is given by a linear map of coefficients. -/
theorem coefficientTensor_tmul_eq (a : K) (c : singularCohomologyB k X k q) :
    coefficientTensor k K X q (a ⊗ₜ c) =
      scalarsEquiv k K X q (coefficientMap X q (LinearMap.toSpanSingleton k K a) c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => ?_))
  exact (mul_comm _ _).trans (Algebra.smul_def _ _).symm

variable (k K X q) in
/-- Combinations of classes that vanish are zero. -/
theorem coefficientTensor_injective : Function.Injective (coefficientTensor k K X q) := by
  classical
  let b := Basis.ofVectorSpace k K
  have h : ∀ x i, TensorProduct.equivFinsuppOfBasisLeft b x i = coefficientMap X q (b.coord i)
      ((scalarsEquiv k K X q).symm (coefficientTensor k K X q x)) := by
    intro x i
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, ← hx, ← hy, Finsupp.add_apply]
    | tmul a c =>
      rw [coefficientTensor_tmul_eq, AddEquiv.symm_apply_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => ?_))
      exact (mul_comm _ _).trans (map_smul (b.coord i) (φ.1 s) a).symm
  refine (injective_iff_map_eq_zero _).2 fun x hx =>
    (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  rw [h, hx, map_zero, map_zero, map_zero, Finsupp.zero_apply]

/-- The combinations of the classes of `Y` that vanish on `X` are the combinations that vanish
on `X`. -/
theorem mem_baseChange_ker_iff (f : C(X, Y)) {x : K ⊗[k] singularCohomologyB k Y k q} :
    x ∈ (LinearMap.ker (singularCohomologyB.map k k q f)).baseChange K ↔
      singularCohomologyB.map K K q f (coefficientTensor k K Y q x) = 0 := by
  rw [← coefficientTensor_map, (coefficientTensor_injective k K X q).eq_iff' (map_zero _)]
  refine Iff.trans ?_ (SetLike.ext_iff.1
    (Module.Flat.ker_lTensor_eq k K (singularCohomologyB.map k k q f)) x).symm
  exact Iff.rfl

/-- **The classes with coefficients in an algebra** are the combinations of the classes with
coefficients in the field, if these form a space of finite dimension. -/
theorem coefficientTensor_bijective [FiniteDimensional k (singularCohomologyB k X k q)] :
    Function.Bijective (coefficientTensor k K X q) := by
  let κ := LinearEquiv.ofBijective _ (singularCohomologyB.kronecker_bijective_of_field k X k q)
  let κ' := LinearEquiv.ofBijective _ (singularCohomologyB.kronecker_bijective_of_field k X K q)
  have := (finite_dual_iff k).1 (Module.Finite.equiv κ)
  let e := TensorProduct.comm k K _ ≪≫ₗ TensorProduct.congr κ (LinearEquiv.refl k K) ≪≫ₗ
    LinearEquiv.ofBijective _ dualTensorHom_bijective ≪≫ₗ κ'.symm
  have h : ⇑(coefficientTensor k K X q) = scalarsEquiv k K X q ∘ e := funext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, Function.comp_apply, Function.comp_apply, ← map_add,
        ← map_add, Function.comp_apply]
    | tmul a c =>
      rw [coefficientTensor_tmul_eq]
      refine congrArg (scalarsEquiv k K X q) ((LinearEquiv.symm_apply_eq κ').2
        (Eq.trans ?_ (kronecker_coefficientMap _ c).symm)).symm
      exact LinearMap.ext fun _ => rfl
  rw [h]
  exact (scalarsEquiv k K X q).bijective.comp e.bijective

end BaseChange

end FurtherNotions.WeightFiltration
