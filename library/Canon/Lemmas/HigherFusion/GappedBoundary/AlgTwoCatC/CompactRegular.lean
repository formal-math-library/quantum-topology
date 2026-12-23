/-
The compact objects of the identities in the Morita 4-category of braided tensor categories.
-/
import Canon.Lemmas.FurtherTheory.AlgTwoRex
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactCentered
import Canon.Lemmas.PrTensor.ModuleCompact
import Canon.Lemmas.PrTensor.RegularFunctorLaws

/-!
# Compact objects of the identities

* `HigherFusion.compactBraided_vect`: the compact objects of the unit object of the presentable
  Morita 4-category are the unit object of `Alg₂(Cat_k)`.
* `HigherFusion.compactCentral_regular`: the same for the identity 1-morphisms.
* `HigherFusion.compactCentered_regular`: the same for the identity 2-morphisms.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor SharedLemmasB
open HigherFusion.IsInvertibleBraidedCategory

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion

section Centre

variable {A : Type*} [Category A] [MonoidalCategory A] [BraidedCategory A] (P : ObjectProperty A)
  [P.IsMonoidal]

attribute [local instance] PrTensorLemmas.regularFunctorMonoidal

/-- The regular functor of a full subcategory is the restriction of the regular functor. -/
theorem centreLiftMonoidal_regularFunctor
    (h : ∀ a b, P a → P b → P ((PrTensorLemmas.regularFunctor A).obj (a, b)).1) :
    centreLiftMonoidal (P := P) (Q := P) (R := P) (PrTensorLemmas.regularFunctor A) h =
      PrTensorLemmas.regularFunctorMonoidal P.FullSubcategory := by
  refine Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext ?_ ?_)
  · ext
    exact (PrTensorLemmas.regularFunctor_ε_f A).trans
      (congrArg InducedCategory.Hom.hom (PrTensorLemmas.regularFunctor_ε_f P.FullSubcategory)).symm
  · ext p q
    exact (PrTensorLemmas.regularFunctor_μ_f A (p.1.obj, p.2.obj) (q.1.obj, q.2.obj)).trans
      (congrArg InducedCategory.Hom.hom
        (PrTensorLemmas.regularFunctor_μ_f P.FullSubcategory p q)).symm

end Centre

section Unit

variable (k : Type u) [Field k]

/-- The compact vector spaces are the finite-dimensional ones. -/
theorem isFinitelyPresentable_eq_isFG :
    ObjectProperty.isFinitelyPresentable.{u} (ModuleCat.{u} k) = ModuleCat.isFG k := by
  ext V
  exact PrTensorLemmas.isFinitelyPresentable_iff_finite V

/-- The compact objects of the unit object are the unit object. -/
theorem compactBraided_vect :
    compactBraided (BrTensCat.vect k) (isObj_vect k) = BrTensorCatC.vect k := by
  have key (P Q : ObjectProperty (ModuleCat.{u} k)) (_ : P = Q) [P.IsMonoidal] [Q.IsMonoidal]
      [HasFiniteColimits P.FullSubcategory] [HasFiniteColimits Q.FullSubcategory]
      [EssentiallySmall.{u} P.FullSubcategory] [EssentiallySmall.{u} Q.FullSubcategory]
      (h : TensorCat.IsRightExactBilinear k (curriedTensor P.FullSubcategory))
      (h' : TensorCat.IsRightExactBilinear k (curriedTensor Q.FullSubcategory)) :
      BrTensorCatC.mk P.FullSubcategory h = BrTensorCatC.mk Q.FullSubcategory h' := by
    subst Q
    rfl
  have : IsLocallyFinitelyPresentable.{u} (ModuleCat.{u} k) := (isObj_vect k).1
  have : (ObjectProperty.isFinitelyPresentable.{u} (ModuleCat.{u} k)).IsMonoidal :=
    isMonoidal_isFinitelyPresentable (isObj_vect k)
  exact key _ _ (isFinitelyPresentable_eq_isFG k) _ _

end Unit

variable {k : Type u} [Field k]

/-- Central algebras with the same central functor are equal when its monoidal structures are. -/
theorem centralAlgC_mk_congr {A B : BrTensorCatC k} {T : TensorCatC k}
    {F : A.carrier × B.bop.carrier ⥤ Center T.carrier} {m m' : F.Monoidal} (h : m = m')
    (h₁ : @TensorCat.IsProdBraided _ _ _ _ _ _ _ _ _ _ _ _ F m)
    (h₁' : @TensorCat.IsProdBraided _ _ _ _ _ _ _ _ _ _ _ _ F m')
    (h₂ : TensorCat.IsRightExactBilinear k (Functor.curry.obj (F ⋙ Center.forget T.carrier))) :
    (CentralAlgC.mk T F (monoidal := m) h₁ h₂ : CentralAlgC A B) =
      CentralAlgC.mk T F (monoidal := m') h₁' h₂ := by
  subst h
  rfl

variable {X Y : BrTensCat k} (hX : IsObj X) (hY : IsObj Y)

/-- The compact objects of the identity 1-morphism are the identity 1-morphism. -/
theorem compactCentral_regular :
    compactCentral hX hX (CentralAlg.regular X) hX.isOne_regular =
      CentralAlgC.regular (compactBraided X hX) :=
  haveI : IsLocallyFinitelyPresentable.{u} X.carrier := hX.1
  haveI : (ObjectProperty.isFinitelyPresentable.{u} X.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hX
  centralAlgC_mk_congr (centreLiftMonoidal_regularFunctor
    (ObjectProperty.isFinitelyPresentable.{u} X.carrier) fun _ _ h h' => hX.2.2 _ _ h h') _ _ _

/-- The compact objects of the identity 2-morphism are the identity 2-morphism. -/
theorem compactCentered_regular {C : CentralAlg X Y} (hC : IsOne C) :
    compactCentered hX hY hC hC (CenteredBimod.regular C) hC.isTwo_regular =
      CenteredBimodC.regular (compactCentral hX hY C hC) :=
  rfl

end HigherFusion
