import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.LoopAction
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreCrossing
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPush

/-!
# The action of loops in two readings

* `isReadingFactor_push`: comparisons pushed along the inverse of a monoidal equivalence are
  carried back by it.
* `isReadingFactor_push_inverse`: comparisons pushed along the inverse of a monoidal equivalence
  are carried back by it, for the monoidal structure that the equivalence gives to its inverse.
* `exists_transferIso`: a functor of readings carries the half-braidings of the actions to each
  other.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

universe u v w v' w' v'' w''

open CategoryTheory MonoidalCategory _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace HigherFusion

section Push

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B']

/-- Comparisons pushed along the inverse of a monoidal equivalence are carried back by it. -/
theorem isReadingFactor_push (c : EndComparisons Y y B) (e : B' ≌ B) [e.functor.Monoidal]
    [e.inverse.Monoidal] [e.IsMonoidal] :
    IsReadingFactor (c.push e.inverse).toReading c.toReading e.functor := by
  refine ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft c.realize e.counitIso ≪≫
    Functor.rightUnitor _, IsReadingMap.of_tensor fun T => ?_⟩
  have h := NatTrans.IsMonoidal.tensor (τ := e.counit)
    (c.realize.obj ((edgeArrow Y y (SimplexCategory.δ (0 : Fin 3))).obj T))
    (c.realize.obj ((edgeArrow Y y (SimplexCategory.δ (2 : Fin 3))).obj T))
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Category.comp_id,
    Category.assoc] at h
  change μ e.functor _ _ ≫ e.functor.map (μ e.inverse _ _ ≫
      e.inverse.map (c.toReading.tensorCell T).hom) ≫ (𝟙 _ ≫ e.counit.app _ ≫ 𝟙 _) =
    ((𝟙 _ ≫ e.counit.app _ ≫ 𝟙 _) ⊗ₘ (𝟙 _ ≫ e.counit.app _ ≫ 𝟙 _)) ≫
      (c.toReading.tensorCell T).hom
  simp only [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  have hn : e.functor.map (e.inverse.map (c.toReading.tensorCell T).hom) ≫ e.counit.app _ =
      e.counit.app _ ≫ (c.toReading.tensorCell T).hom :=
    e.counit.naturality _
  rw [hn]
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((Category.assoc _ _ _).trans h)))

set_option backward.isDefEq.respectTransparency false in
/-- Comparisons pushed along the inverse of a monoidal equivalence are carried back by it, for the
monoidal structure that the equivalence gives to its inverse. -/
theorem isReadingFactor_push_inverse (c : EndComparisons Y y B) (e : B' ≌ B)
    [e.functor.Monoidal] :
    letI := e.inverseMonoidal
    IsReadingFactor (c.push e.inverse).toReading c.toReading e.functor :=
  letI := e.inverseMonoidal
  isReadingFactor_push c e

end Push

section Transfer

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {u x : X.Obj} {f : (X.homSpace u x).Obj}
  {Φ : Type w'} [Category.{v'} Φ] [MonoidalCategory Φ]
  {Ψ : Type w''} [Category.{v''} Ψ] [MonoidalCategory Ψ]
  (E : EndComparisons (X.homSpace u x) f Φ) (E' : EndComparisons (X.homSpace u x) f Ψ)
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons X x B) (h : (ArrowOver u x).Obj) (hh : objMap (arrowOverFst u x) h = f)
  (hX : IsCompleteNFoldSegal X) {L : Φ ⥤ Ψ} [L.Monoidal]

attribute [local instance] loopActionMonoidal prodFstMonoidal prodSndMonoidal

/-- **A functor of readings carries the half-braidings of the actions to each other.** -/
theorem exists_transferIso (hL : IsReadingFactor E.toReading E'.toReading L)
    (i : ∀ φ, (loopAction E LC h hh hX).obj (φ, 𝟙_ B) ≅ φ)
    (i' : ∀ ψ, (loopAction E' LC h hh hX).obj (ψ, 𝟙_ B) ≅ ψ)
    (hi' : ∀ {ψ ψ' : Ψ} (g : ψ ⟶ ψ'),
      actionMapLeft (loopAction E' LC h hh hX) g ≫ (i' ψ').hom = (i' ψ).hom ≫ g) (z : B) :
    ∃ j : L.obj (actionObj (loopAction E LC h hh hX) z) ≅
        actionObj (loopAction E' LC h hh hX) z,
      ∀ φ : Φ, j.hom ▷ L.obj φ ≫
          (actionBraiding (loopAction E' LC h hh hX) i' z (L.obj φ)).hom =
        (imageCross L (actionBraiding (loopAction E LC h hh hX) i z φ)).hom ≫
          L.obj φ ◁ j.hom := by
  let N := loopAction E LC h hh hX
  let N' := loopAction E' LC h hh hX
  have := isEquivalence_sourceReading E LC h hh hX
  obtain ⟨θ, hθ⟩ := IsReadingFactor.exists_iso
    (H := (CategoryTheory.Prod.fst Φ B ⋙ L).prod' (CategoryTheory.Prod.snd Φ B) ⋙ N')
    (H' := N ⋙ L)
    (isSegalChains _ (isCompleteNFoldSegal_witness u x hX))
    (IsReadingFactor.comp
      (IsReadingFactor.prod'
        ((IsReadingFactor.fst (firstReading E h hh) (secondReading LC h)).comp (hL.pull _ _))
        (IsReadingFactor.snd (firstReading E h hh) (secondReading LC h)))
      (isReadingFactor_loopAction E' LC h hh hX))
    ((isReadingFactor_loopAction E LC h hh hX).comp (hL.pull _ _))
  let u₁ : (CategoryTheory.Prod.fst Φ B ⋙ L).obj (𝟙_ Φ, z) ≅ 𝟙_ Ψ :=
    L.mapIso (Iso.refl (𝟙_ Φ)) ≪≫ (Functor.Monoidal.εIso L).symm
  refine ⟨crossComparison θ u₁ (Iso.refl z), fun φ => ?_⟩
  let A := actionObj N z
  let S := L.obj (N.obj (φ, 𝟙_ B))
  have hfst : (imageCross (CategoryTheory.Prod.fst Φ B) (prodCross z φ)).hom =
      (Iso.refl (𝟙_ Φ)).hom ▷ φ ≫ (λ_ φ).hom ≫ (ρ_ φ).inv ≫ φ ◁ (Iso.refl (𝟙_ Φ)).inv := by
    rw [← cancel_mono (μ (CategoryTheory.Prod.fst Φ B) (φ, 𝟙_ B) (𝟙_ Φ, z)), imageCross_μ,
      prodFst_μ, prodFst_μ]
    simp [prodCross]
  have hsnd : (imageCross (CategoryTheory.Prod.snd Φ B) (prodCross z φ)).hom =
      z ◁ (Iso.refl (𝟙_ B)).hom ≫ (ρ_ z).hom ≫ (λ_ z).inv ≫ (Iso.refl (𝟙_ B)).inv ▷ z := by
    rw [← cancel_mono (μ (CategoryTheory.Prod.snd Φ B) (φ, 𝟙_ B) (𝟙_ Φ, z)), imageCross_μ,
      prodSnd_μ, prodSnd_μ]
    simp [prodCross]
  have key := crossComparison_actionBraiding (h := (φ, 𝟙_ B)) θ hi' u₁ (Iso.refl z)
    (Iso.refl (𝟙_ B))
    (prodCross z φ)
    (imageCross_comp_first (l := (𝟙_ Φ, z)) (h := (φ, 𝟙_ B)) (CategoryTheory.Prod.fst Φ B) L
      (Iso.refl (𝟙_ Φ)) hfst) hsnd
  have hS : (imageCross (N ⋙ L) (prodCross z φ)).hom =
      (imageCross L (imageCross N (prodCross z φ))).hom := by
    rw [← cancel_mono (μ (N ⋙ L) (φ, 𝟙_ B) (𝟙_ Φ, z)), imageCross_μ, comp_μ, comp_μ,
      Functor.comp_map, reassoc_of% imageCross_μ, ← L.map_comp, imageCross_μ, L.map_comp,
      Category.assoc]
  rw [hS] at key
  replace key : (crossComparison θ u₁ (Iso.refl z)).hom ▷ S ≫
      (actionBraiding N' i' z S).hom =
    (imageCross L (imageCross N (prodCross z φ))).hom ≫
      S ◁ (crossComparison θ u₁ (Iso.refl z)).hom := key
  generalize (crossComparison θ u₁ (Iso.refl z)).hom = j at key ⊢
  change L.obj A ⟶ actionObj N' z at j
  rw [← cancel_epi (L.obj A ◁ L.map (i φ).hom), whisker_exchange_assoc,
    actionBraiding_natural hi' z (L.map (i φ).hom), reassoc_of% key, ← cancel_mono
      (𝟙 (L.obj φ ⊗ actionObj N' z)), Category.assoc, Category.assoc]
  simp only [A, S, N, actionObj, Category.comp_id, actionBraiding, imageCross, Iso.trans_hom,
    Iso.symm_hom,
    Functor.mapIso_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Functor.map_comp, Category.assoc, μ_natural_right_assoc]
  rw [← L.map_comp_assoc (_ ◁ (i φ).hom), whiskerLeft_hom_inv, CategoryTheory.Functor.map_id,
    Category.id_comp, ← δ_natural_left_assoc, whisker_exchange]

end Transfer

end HigherFusion

end

end FurtherTheory.FusionLoops
