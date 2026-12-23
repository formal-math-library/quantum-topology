/-
The monoidal category of topologically free modules, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.InvariantAction
import Canon.Published2.DrinfeldCategory.Monoidal

/-!
# The monoidal category of topologically free modules

The official topologically free modules of a Lie algebra over `k[[ℏ]]` are the modules of the proofs
with free coefficients, so all of them if `k` is a field.  This inclusion of categories respects the
monoidal structures with the usual associativity constraint: the tensor products, the unit and the
constraints are the same.

## Main definitions

* `Published2.Links.TopologicallyFree.coreMonoidal`: the inclusion
  `Published2.Links.TopologicallyFree.functor` is a monoidal functor.

## Main results

* `Published2.Links.TopologicallyFree.fullyFaithful`,
  `Published2.Links.TopologicallyFree.essImage_functor_iff`: it is an equivalence onto the modules
  with free coefficients.
* `Published2.Links.TopologicallyFree.isEquivalence_functor`: over a field it is an equivalence.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Published2.Links.TopologicallyFree

open Canon.FiniteType Canon.FiniteType.TopologicallyFreeModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The official modules have the same morphisms in the two categories. -/
def fullyFaithful : (functor (k := k) (g := g)).FullyFaithful where
  preimage f := ⟨f.series, f.comm⟩

/-- A constant series of linear maps that is the identity changes nothing. -/
theorem comp_const_refl {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : ℕ → A →ₗ[k] B) :
    LinearSeries.comp f (LinearSeries.const (LinearEquiv.refl k B).toLinearMap) = f :=
  LinearSeries.comp_const _ _

/-- A constant series of linear maps that is the identity changes nothing. -/
theorem const_refl_comp {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (f : ℕ → A →ₗ[k] B) :
    LinearSeries.comp (LinearSeries.const (LinearEquiv.refl k A).toLinearMap) f = f :=
  LinearSeries.const_comp _ _

/-- The identity as a constant series, tensored with a module. -/
theorem rTensor_const_refl (A B : Type*) [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] :
    (fun N => (LinearSeries.const (LinearEquiv.refl k A).toLinearMap N).rTensor B) =
      LinearSeries.const (LinearEquiv.refl k (A ⊗[k] B)).toLinearMap := by
  funext N
  simp only [LinearSeries.const]
  split_ifs
  · exact LinearMap.rTensor_id B A
  · exact LinearMap.rTensor_zero B

/-- The identity as a constant series, tensored with a module. -/
theorem lTensor_const_refl (A B : Type*) [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] :
    (fun N => (LinearSeries.const (LinearEquiv.refl k B).toLinearMap N).lTensor A) =
      LinearSeries.const (LinearEquiv.refl k (A ⊗[k] B)).toLinearMap := by
  funext N
  simp only [LinearSeries.const]
  split_ifs
  · exact LinearMap.lTensor_id A B
  · exact LinearMap.lTensor_zero A

/-- The modules of the proofs that are official modules up to isomorphism are those with free
coefficients. -/
theorem essImage_functor_iff (X : TopologicallyFreeModule k g) :
    functor.essImage X ↔ Module.Free k X.space := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    have : Module.Free k (functor.obj Y).space := Y.free
    have h1 := congrFun (congrArg Hom.series e.hom_inv_id) 0
    have h2 := congrFun (congrArg Hom.series e.inv_hom_id) 0
    rw [comp_series, id_series, LinearSeries.comp, LinearSeries.const, if_pos rfl,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h1 h2
    exact Module.Free.of_equiv (LinearEquiv.ofLinearMap (e.hom.series 0) (e.inv.series 0) h2 h1)
  · intro h
    refine ⟨toOfficial X, ⟨isoOfLinearEquiv (LinearEquiv.refl k X.space) fun x N => ?_⟩⟩
    exact congrArg (PowerSeries.coeff N) (ρ_toOfficial x)

attribute [local instance] BraidedPair.monoidal DrinfeldCategory.monoidal

variable (k g) in
/-- **The monoidal category of topologically free modules.** The inclusion of the official modules
among those of the proofs is a monoidal functor for the monoidal structures with the usual
associativity constraint; its comparison maps are identities. -/
def coreMonoidal : (functor (k := k) (g := g)).CoreMonoidal where
  εIso := isoOfLinearEquiv (LinearEquiv.refl k k) fun x N =>
    congrArg (PowerSeries.coeff N) (TopologicallyFreeLieModule.unit_ρ_apply x).symm
  μIso X Y := isoOfLinearEquiv (LinearEquiv.refl k (X.V ⊗[k] Y.V)) fun x N =>
    congrArg (PowerSeries.coeff N) (TopologicallyFreeLieModule.tensorObj_ρ_apply X Y x).symm
  μIso_hom_natural_left f X' := hom_ext ((comp_const_refl _).trans (const_refl_comp _).symm)
  μIso_hom_natural_right X' f := hom_ext ((comp_const_refl _).trans (const_refl_comp _).symm)
  associativity X Y Z := hom_ext <| by
    change LinearSeries.comp (fun N => (LinearSeries.const
        (LinearEquiv.refl k (X.V ⊗[k] Y.V)).toLinearMap N).rTensor Z.V)
        (LinearSeries.comp (LinearSeries.const (LinearEquiv.refl k _).toLinearMap)
          (TopologicallyFreeLieModule.assocSeries 1 X Y Z)) =
      LinearSeries.comp (LinearSeries.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap)
        (LinearSeries.comp (fun N => (LinearSeries.const
          (LinearEquiv.refl k (Y.V ⊗[k] Z.V)).toLinearMap N).lTensor X.V)
          (LinearSeries.const (LinearEquiv.refl k _).toLinearMap))
    rw [rTensor_const_refl, lTensor_const_refl, const_refl_comp, const_refl_comp, comp_const_refl,
      comp_const_refl, TopologicallyFreeLieModule.assocSeries_one]
    rfl
  left_unitality X := hom_ext <| by
    change LinearSeries.const (TensorProduct.lid k X.V).toLinearMap =
      LinearSeries.comp (fun N => (LinearSeries.const
        (LinearEquiv.refl k k).toLinearMap N).rTensor X.V)
        (LinearSeries.comp (LinearSeries.const (LinearEquiv.refl k _).toLinearMap)
          (FormalHom.const (TensorProduct.lid k X.V).toLinearMap))
    rw [rTensor_const_refl, const_refl_comp, const_refl_comp]
    rfl
  right_unitality X := hom_ext <| by
    change LinearSeries.const (TensorProduct.rid k X.V).toLinearMap =
      LinearSeries.comp (fun N => (LinearSeries.const
        (LinearEquiv.refl k k).toLinearMap N).lTensor X.V)
        (LinearSeries.comp (LinearSeries.const (LinearEquiv.refl k _).toLinearMap)
          (FormalHom.const (TensorProduct.rid k X.V).toLinearMap))
    rw [lTensor_const_refl, const_refl_comp, const_refl_comp]
    rfl

/-- Over a field the official category and that of the proofs are equivalent. -/
theorem isEquivalence_functor {k : Type u} [Field k] {g : Type u} [LieRing g] [LieAlgebra k g] :
    (functor (k := k) (g := g)).IsEquivalence where
  faithful := fullyFaithful.faithful
  full := fullyFaithful.full
  essSurj := ⟨fun X => (essImage_functor_iff X).2 inferInstance⟩

end Published2.Links.TopologicallyFree
