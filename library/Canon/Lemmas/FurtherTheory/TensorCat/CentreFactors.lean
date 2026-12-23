/-
Linearity and right exactness of the functors from the two centres to the centre of the bimodule
endofunctors, below the bundled notions that record them.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.DrinfeldCenterCat

/-!
# The two centre functors of a bimodule category are linear and right exact

For a finite bimodule category `M` from `C` to `D` the functors `z ↦ z ⊙ₗ -` and `w ↦ - ⊙ᵣ w`
to the centre of the bimodule endofunctors are additive, linear and right exact. These are the
facts that the monoidal modules `leftCentreModule` and `rightCentreModule` record, so they are
proved here below those definitions; colimits of bimodule endofunctors are computed at each
object of `M`.
-/

noncomputable section

namespace FurtherTheory.CentreFactors

open TensorCat TensorCat.FinBimodCat
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalLeftAction
  MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u v' u'

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- The value of a bimodule endofunctor at an object. -/
def evalAt (m : M.carrier) : M.oppositeEndCat ⥤ M.carrier where
  obj F := F.toFunctor.obj m
  map η := η.1.app m

variable {M}

section Pointwise

variable {J : Type u'} [Category.{v'} J] {K : J ⥤ M.oppositeEndCat} {c : Cocone K}

/-- A family of maps `η m` through which transformations `t i` factor along jointly epimorphic
transformations `ℓ i` is a bimodule transformation. -/
theorem natural_and_isBimoduleTransformation_of_factor {I : Type u'} {A : I → (M ⟶ M)}
    {F G : M ⟶ M} (ℓ : ∀ i, A i ⟶ F) (t : ∀ i, A i ⟶ G)
    (η : ∀ m, F.toFunctor.obj m ⟶ G.toFunctor.obj m)
    (hη : ∀ i m, (ℓ i).1.app m ≫ η m = (t i).1.app m)
    (hℓ : ∀ m {X : M.carrier} (f g : F.toFunctor.obj m ⟶ X),
      (∀ i, (ℓ i).1.app m ≫ f = (ℓ i).1.app m ≫ g) → f = g) :
    ∃ hn : ∀ ⦃m m' : M.carrier⦄ (g : m ⟶ m'),
        F.toFunctor.map g ≫ η m' = η m ≫ G.toFunctor.map g,
      IsBimoduleTransformation C.carrier D.carrier
        ({ app := η, naturality := hn } : F.toFunctor ⟶ G.toFunctor) := by
  refine ⟨fun m m' g => hℓ _ _ _ fun i => ?_, fun a m => hℓ _ _ _ fun i => ?_,
    fun m b => hℓ _ _ _ fun i => ?_⟩
  · rw [← NatTrans.naturality_assoc, hη, reassoc_of% (hη i m)]
    exact (t i).1.naturality g
  · change _ ≫ δₗ F.toFunctor a m ≫ a ⊴ₗ η m = _ ≫ η _ ≫ δₗ G.toFunctor a m
    rw [← reassoc_of% ((ℓ i).2.1 a m), ← MonoidalLeftAction.actionHomRight_comp, hη,
      reassoc_of% (hη i _)]
    exact (t i).2.1 a m
  · change _ ≫ δᵣ F.toFunctor m b ≫ η m ⊵ᵣ b = _ ≫ η _ ≫ δᵣ G.toFunctor m b
    rw [← reassoc_of% ((ℓ i).2.2 m b), ← MonoidalRightAction.comp_actionHomLeft, hη,
      reassoc_of% (hη i _)]
    exact (t i).2.2 m b

/-- A cocone of bimodule endofunctors that is a colimit at every object is a colimit. -/
def isColimitOfPointwise (h : ∀ m, IsColimit ((evalAt M m).mapCocone c)) : IsColimit c where
  desc s :=
    have e := natural_and_isBimoduleTransformation_of_factor (M := M)
      (A := fun j => K.obj j) (F := c.pt) (G := s.pt)
      (fun j => c.ι.app j) (fun j => s.ι.app j) (fun m => (h m).desc ((evalAt M m).mapCocone s))
      (fun j m => (h m).fac ((evalAt M m).mapCocone s) j)
      (fun m _ _ _ hfg => (h m).hom_ext hfg)
    ⟨{ app := fun m => (h m).desc ((evalAt M m).mapCocone s), naturality := e.fst }, e.snd⟩
  fac s j := BimoduleFunctor.hom_ext (by
    ext m
    exact (h m).fac ((evalAt M m).mapCocone s) j)
  uniq s t ht := BimoduleFunctor.hom_ext (by
    ext m
    exact (h m).uniq ((evalAt M m).mapCocone s) _ fun j =>
      congrArg (fun η => (evalAt M m).map η) (ht j))

end Pointwise

/-- A functor to the centre of the bimodule endofunctors preserves finite colimits when its
value at each object does. -/
theorem preservesFiniteColimits_of_evalAt {J : Type u'} [Category.{v'} J]
    (F : J ⥤ DrinfeldCenter M.oppositeEndCat)
    [∀ m, PreservesFiniteColimits (F ⋙ DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙
      evalAt M m)] :
    PreservesFiniteColimits F :=
  ⟨fun I _ _ => ⟨fun {K} => ⟨fun {c} hc => by
    have hf : IsColimit ((DrinfeldCenter.forget M.oppositeEndCat.carrier).mapCocone
        (F.mapCocone c)) :=
      isColimitOfPointwise fun m => isColimitOfPreserves
        (F ⋙ DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙ evalAt M m) hc
    have hU : ∀ U : M.oppositeEndCat.carrier,
        PreservesColimit ((K ⋙ F) ⋙ DrinfeldCenter.forget M.oppositeEndCat.carrier)
          (tensorRight U) := fun U =>
      preservesColimit_of_preserves_colimit_cocone hf (isColimitOfPointwise fun m => by
        have : PreservesFiniteColimits U.toFunctor := U.isRightExactLinear.2.2
        exact isColimitOfPreserves U.toFunctor (isColimitOfPreserves
          (F ⋙ DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙ evalAt M m) hc))
    exact ⟨DrinfeldCenter.isColimitOfForget hf⟩⟩⟩⟩

variable (M)

/-- The forgetful functor of the centre of a finite tensor category is right exact. -/
theorem preservesFiniteColimits_forget (A : FinTensorCat.{w, v, u} k) :
    PreservesFiniteColimits (DrinfeldCenter.forget A.carrier) := by
  obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := A.carrier)
  obtain ⟨r⟩ := A.rigid
  let _ := a
  have : HasFiniteColimits A.carrier := Abelian.hasFiniteColimits
  have : ∀ U : A.carrier, PreservesFiniteColimits (tensorRight U) := fun U =>
    preservesFiniteColimits_tensorRight_of_hasRightDual U
  have : ∀ U : A.carrier, PreservesFiniteColimits (tensorLeft U) := fun U =>
    preservesFiniteColimits_tensorLeft_of_hasLeftDual U
  exact DrinfeldCenter.preservesFiniteColimits_forget

/-- The functor `z ↦ z ⊙ₗ -`, read as a functor between the library's centres. -/
abbrev left : DrinfeldCenter C.carrier ⥤ DrinfeldCenter M.oppositeEndCat :=
  M.leftCentre

/-- The functor `w ↦ - ⊙ᵣ w`, read as a functor between the library's centres. -/
abbrev right : DrinfeldCenter D.carrier ⥤ DrinfeldCenter M.oppositeEndCat :=
  M.rightCentre

/-- `z ↦ z ⊙ₗ -` is additive. -/
theorem additive_left : (left M).Additive where
  map_add {_ _ f g} := DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    exact @Functor.map_add _ _ _ _ _ _ _ (M.leftAction_bilinear.2 m).1 _ _ f.f g.f))

/-- `z ↦ z ⊙ₗ -` is linear on morphisms. -/
theorem linear_left : (left M).Linear k where
  map_smul f r := DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    have := (M.leftAction_bilinear.2 m).2.1
    exact ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).map_smul r f.f))

/-- `w ↦ - ⊙ᵣ w` is additive. -/
theorem additive_right : (right M).Additive where
  map_add {_ _ f g} := DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    exact @Functor.map_add _ _ _ _ _ _ _ (M.rightAction_bilinear.2 m).1 _ _ f.f g.f))

/-- `w ↦ - ⊙ᵣ w` is linear on morphisms. -/
theorem linear_right : (right M).Linear k where
  map_smul f r := DrinfeldCenter.hom_ext (BimoduleFunctor.hom_ext (by
    ext m
    have := (M.rightAction_bilinear.2 m).2.1
    exact ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).map_smul r f.f))

/-- `z ↦ z ⊙ₗ -` is right exact. -/
theorem preservesFiniteColimits_left : PreservesFiniteColimits (left M) := by
  have := preservesFiniteColimits_forget C
  have : ∀ m, PreservesFiniteColimits (left M ⋙
      DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙ evalAt M m) := fun m =>
    have := (M.leftAction_bilinear.2 m).2.2
    comp_preservesFiniteColimits (DrinfeldCenter.forget C.carrier)
      ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m)
  exact preservesFiniteColimits_of_evalAt _

/-- `w ↦ - ⊙ᵣ w` is right exact. -/
theorem preservesFiniteColimits_right : PreservesFiniteColimits (right M) := by
  have := preservesFiniteColimits_forget D
  have : ∀ m, PreservesFiniteColimits (right M ⋙
      DrinfeldCenter.forget M.oppositeEndCat.carrier ⋙ evalAt M m) := fun m =>
    have := (M.rightAction_bilinear.2 m).2.2
    comp_preservesFiniteColimits (DrinfeldCenter.forget D.carrier)
      ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m)
  exact preservesFiniteColimits_of_evalAt _

end FurtherTheory.CentreFactors

end
