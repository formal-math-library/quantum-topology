import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingSwap
import Canon.Lemmas.HigherFusion.FusionTwo.HomomorphismEndSwap
import Canon.Lemmas.HigherFusion.InterchangeDelooping
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The endomorphisms of the unit of a monoidal 2-category under a delooping

Let `F` be a monoidal homomorphism from the delooping of a braided category `B` to `M` and `H` one
from `MD` to `M`. When `F` is an equivalence on the endomorphisms of the point and `H` on those of
the unit, composition makes the endomorphisms of the unit of `MD` monoidally equivalent to `B`,
and the equivalence takes their interchange to the braiding of `B`.

## Main results

* `HigherFusion.exists_braided_unitEnd_equivalence`: that equivalence.
* `HigherFusion.nonempty_sourceTheta`: identifications of the unitors pull back along `H`.
-/

universe v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory MonoidalCategory Bicategory

namespace HigherFusion

/-- Conjugation by an adjoint equivalence is an equivalence on endomorphisms. -/
theorem endFunctor_isEquivalence {C : Type*} [Bicategory C] {a b : C}
    (e : Bicategory.Equivalence a b) : e.endFunctor.IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (NatIso.ofComponents (F := (e.precompEquivalence b).functor ⋙
      (e.postcompEquivalence a).inverse) (G := e.endFunctor)
      (fun f => Bicategory.associator e.hom f e.inv)
      (fun η => Bicategory.associator_naturality_middle e.hom η e.inv))
    inferInstance

/-- Identifications of the two unitors of the target of a monoidal homomorphism that is an
equivalence on 1-morphisms come from identifications of those of the source. -/
theorem nonempty_sourceTheta {C : Type u₁} [Bicategory.{w₁, v₁} C] {M : MonoidalBicategory C}
    {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
    (H : MonoidalHomomorphism MD M)
    (hH : (H.toPseudofunctor.mapFunctor (MD.tensorObj MD.tensorUnit.unit MD.tensorUnit.unit)
      MD.tensorUnit.unit).IsEquivalence)
    (θ' : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit) :
    Nonempty (MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit) := by
  have hι : Bicategory.IsEquivalence H.ι.hom := ⟨H.ι.inv, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩
  obtain ⟨g, -, ⟨c⟩⟩ := (isEquivalence_map M.tensor (isEquivalence_prod hι hι)).comp
    (TensorComparison.isEquivalence_app H.χ (MD.tensorUnit.unit, MD.tensorUnit.unit)).1
  have e := UnitBraiding.leftComparison H ≪≫ whiskerRightIso θ' H.ι.hom ≪≫
    (UnitBraiding.rightComparison H).symm
  exact ⟨(H.toPseudofunctor.mapFunctor _ _).preimageIso ((Bicategory.leftUnitor _).symm ≪≫
    whiskerRightIso c.symm _ ≪≫ Bicategory.associator _ _ _ ≪≫ whiskerLeftIso g e ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ whiskerRightIso c _ ≪≫ Bicategory.leftUnitor _)⟩

section Exchange

open Functor.LaxMonoidal

variable {P Q : Type*} [Category* P] [Category* Q] [MonoidalCategory P] [MonoidalCategory Q]
  [BraidedCategory P] [BraidedCategory Q]

/-- The inverse of a monoidal equivalence compatible with the braidings is compatible with
them. -/
theorem inverse_map_braiding (e : P ≌ Q) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    (h : ∀ a b : P, μ e.functor a b ≫ e.functor.map (β_ a b).hom =
      (β_ (e.functor.obj a) (e.functor.obj b)).hom ≫ μ e.functor b a) (x y : Q) :
    μ e.inverse x y ≫ e.inverse.map (β_ x y).hom =
      (β_ (e.inverse.obj x) (e.inverse.obj y)).hom ≫ μ e.inverse y x := by
  apply e.functor.map_injective
  rw [← cancel_epi (μ e.functor _ _), ← cancel_mono (e.counitIso.hom.app (y ⊗ x)),
    Functor.map_comp, Functor.map_comp, reassoc_of% h]
  simp [e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
    e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor_assoc]

end Exchange

/-- The endomorphisms of the unit of `MD`, under composition, are equivalent to `B` as a monoidal
category, by a functor that takes their interchange, for either identification of the unitors, to
the braiding. -/
theorem exists_braided_unitEnd_equivalence {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] {C : Type u₁} [Bicategory.{w₁, v₁} C] {M : MonoidalBicategory C}
    {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
    (F : MonoidalHomomorphism (interchangeDelooping B) M) (H : MonoidalHomomorphism MD M)
    (hF : (F.toPseudofunctor.mapFunctor (MonoidalSingleObj.star B)
      (MonoidalSingleObj.star B)).IsEquivalence)
    (hH : (H.toPseudofunctor.mapFunctor MD.tensorUnit.unit MD.tensorUnit.unit).IsEquivalence) :
    ∃ (Φ : EndMonoidal MD.tensorUnit.unit ⥤ B) (_ : Φ.Monoidal), Φ.IsEquivalence ∧
      ∀ (θ : MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit)
        (f g : EndMonoidal MD.tensorUnit.unit),
        Functor.LaxMonoidal.μ Φ f g ≫ Φ.map (MD.tensorUnit.endSwap θ f g).hom =
          (β_ (Φ.obj f) (Φ.obj g)).hom ≫ Functor.LaxMonoidal.μ Φ g f := by
  let I := MD.tensorUnit.unit
  let S := MonoidalSingleObj.star B
  let F₁ := F.toPseudofunctor.endFunctor S
  let F₂ := F.ι.endFunctor
  let i₁ := Pseudofunctor.endFunctorMonoidal F.toPseudofunctor S
  let i₂ := Bicategory.Equivalence.endFunctorMonoidal F.ι
  let G₁ := H.toPseudofunctor.endFunctor I
  let G₂ := H.ι.endFunctor
  let j₁ := Pseudofunctor.endFunctorMonoidal H.toPseudofunctor I
  let j₂ := Bicategory.Equivalence.endFunctorMonoidal H.ι
  let i := @Functor.Monoidal.instComp _ _ (instMonoidalCategoryHom S) _ _ _ _ _ _ F₁ F₂ i₁ i₂
  let j := @Functor.Monoidal.instComp _ _ _ _ _ _ _ _ _ G₁ G₂ j₁ j₂
  have : (F₁ ⋙ F₂).IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ F₁ F₂
    hF (endFunctor_isEquivalence F.ι)
  have : (G₁ ⋙ G₂).IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ G₁ G₂
    hH (endFunctor_isEquivalence H.ι)
  let E := (F₁ ⋙ F₂).asEquivalence
  let e := @Equivalence.inverseMonoidal _ _ (instMonoidalCategoryHom S) _ _ _ E i
  let Φ := ((G₁ ⋙ G₂) ⋙ E.inverse) ⋙ DeloopingPoints.toBase (B := B)
  let k := @Functor.Monoidal.instComp _ _ _ _ _ _ _ _ (instMonoidalCategoryHom S) (G₁ ⋙ G₂)
    E.inverse j e
  refine ⟨Φ, @Functor.Monoidal.instComp _ _ _ _ _ (instMonoidalCategoryHom S) _ _ _ _ _
      k DeloopingPoints.toBaseMonoidal,
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      (@Functor.isEquivalence_trans _ _ _ _ _ _ (G₁ ⋙ G₂) E.inverse ‹_›
        E.isEquivalence_inverse)
      (DeloopingPoints.baseEquiv (B := B)).isEquivalence_functor, fun θ f g => ?_⟩
  obtain ⟨θ', -⟩ := UnitBraiding.exists_inducedTheta H θ
  let U := (interchangeDelooping B).tensorUnit
  let _ := UnitBraiding.endSwapBraided U deloopTheta
  let _ := UnitBraiding.endSwapBraided M.tensorUnit θ'
  have he : @Equivalence.IsMonoidal _ _ (instMonoidalCategoryHom S) _ _ _ E i e :=
    @Adjunction.instIsMonoidal _ _ (instMonoidalCategoryHom S) _ _ _ _ _ E.toAdjunction
      (@Functor.Monoidal.toOplaxMonoidal _ _ (instMonoidalCategoryHom S) _ _ _ E.functor i)
  have hR := @inverse_map_braiding _ _ _ _ (instMonoidalCategoryHom S) _ _ _ E i e he
    (fun a b => UnitBraiding.map_endSwap F θ' a b) ((G₁ ⋙ G₂).obj f) ((G₁ ⋙ G₂).obj g)
  have hH := UnitBraiding.map_endSwap H θ' (θ := θ) f g
  have hβ := endSwap_deloop deloopTheta (E.inverse.obj ((G₁ ⋙ G₂).obj f))
    (E.inverse.obj ((G₁ ⋙ G₂).obj g))
  have h₁ := congrArg (fun m => E.inverse.map m) hH
  simp only [Functor.map_comp] at h₁
  refine ((congrArg (· ≫ _) (Category.id_comp _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR).trans
      ((Category.assoc _ _ _).trans ?_))))))
  exact (congrArg (· ≫ _) hβ).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)

end HigherFusion
