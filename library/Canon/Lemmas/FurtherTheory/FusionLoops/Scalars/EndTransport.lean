import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.LoopModel
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.ArrowPaths

/-!
# Endomorphism comparisons along maps and paths

* `exists_endComparisons_map`: comparisons carried forward.
* `exists_linear_endComparisons`: Between arrows in one component comparisons of endomorphisms are
  carried over, linearity for any classes of endomorphisms of the unit included.
* `exists_linear_endComparisons_incl`: Linear comparisons at a 1-morphism of finite tensor
  categories are carried to the image in the part of every model 1-morphism over it.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

universe u v w

open CategoryTheory MonoidalCategory Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord _root_.TensorCat TensorCat

open _root_.TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- **Comparisons carried forward.** Along a map that is an equivalence on endomorphisms,
comparisons at an object give comparisons at its image with the same monoidal category. -/
theorem exists_endComparisons_map {n : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) (hY' : IsCompleteNFoldSegal Y') (g : Y ⟶ Y') {y : Y.Obj}
    {y' : Y'.Obj} (h : objMap g y = y') [(hoCat.map (homSpaceMapOfEq g h h)).IsEquivalence]
    (c : EndComparisons Y y B) :
    ∃ c' : EndComparisons Y' y' B,
      Nonempty (hoCat.map (homSpaceMapOfEq g h h) ⋙ c'.realize ≅ c.realize) := by
  obtain ⟨B₁, _, _, ⟨c₁⟩⟩ := exists_endComparisons y' hY'
  let R₀ := (c₁.pullback g h).toReading
  let R := c.toReading
  have : R₀.realize.IsEquivalence := (c₁.pullback g h).isEquivalence
  have : R.realize.IsEquivalence := c.isEquivalence
  let H := EndReading.functor R₀ R
  have : H.IsEquivalence := inferInstanceAs (R₀.realize.inv ⋙ R.realize).IsEquivalence
  let := EndReading.functorMonoidal R₀ R (isSegalChains y hY)
  exact ⟨c₁.push H, ⟨(Functor.associator _ _ _).symm ≪≫ EndReading.functorIso R₀ R⟩⟩

omit [MonoidalCategory B] in
/-- A comparison through an equivalence, solved for the second functor. -/
def isoOfCompIso {A A' A'' : Type*} [Category A] [Category A'] [Category A''] {F₀ : A ⥤ A'}
    [F₀.IsEquivalence] {F₁ : A ⥤ A''} {G : A'' ⥤ B} {G' : A' ⥤ B} (i : F₀ ⋙ G' ≅ F₁ ⋙ G) :
    G' ≅ (F₀.inv ⋙ F₁) ⋙ G :=
  G'.leftUnitor.symm ≪≫ Functor.isoWhiskerRight F₀.asEquivalence.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F₀.inv i ≪≫ (Functor.associator _ _ _).symm

/-- The ends of paths are equivalences on endomorphisms of arrows. -/
theorem isEquivalence_twoHomMap_ev {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) (i : Fin 2) {γ δ : ((pathGamma A).obj (1 : ℕ)).Obj}
    {k : (((pathGamma A).obj (1 : ℕ)).homSpace γ δ).Obj} {u v : (A.obj (1 : ℕ)).Obj}
    (hu : objMap ((pathGamma.ev A i).app (1 : ℕ)) γ = u)
    (hv : objMap ((pathGamma.ev A i).app (1 : ℕ)) δ = v) {m : ((A.obj (1 : ℕ)).homSpace u v).Obj}
    (hm : objMap (homSpaceMapOfEq ((pathGamma.ev A i).app (1 : ℕ)) hu hv) k = m) :
    (hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq ((pathGamma.ev A i).app (1 : ℕ)) hu hv)
      hm hm)).IsEquivalence :=
  FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq
    (isCompleteNFoldSegal_homSpace ((isSymmetricMonoidalComplete_pathGamma hA).2 (1 : ℕ)) γ δ)
    (isCompleteNFoldSegal_homSpace (hA.2 (1 : ℕ)) u v)
    (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev (hA.2 (1 : ℕ)) i hu hv) _ _

omit [MonoidalCategory B] in
/-- Multiples along a path of arrows, read by the maps of endomorphisms. -/
theorem isMultipleBy_pathEnds {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A)
    (S : ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)
    {γ δ : ((pathGamma A).obj (1 : ℕ)).Obj} {k : (((pathGamma A).obj (1 : ℕ)).homSpace γ δ).Obj}
    {x y x' y' : (A.obj (1 : ℕ)).Obj} {f : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {f' : ((A.obj (1 : ℕ)).homSpace x' y').Obj}
    (h₀ : objMap ((pathGamma.ev A 0).app (1 : ℕ)) γ = x')
    (g₀ : objMap ((pathGamma.ev A 0).app (1 : ℕ)) δ = y')
    (k₀ : objMap (homSpaceMapOfEq ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀) k = f')
    (h₁ : objMap ((pathGamma.ev A 1).app (1 : ℕ)) γ = x)
    (g₁ : objMap ((pathGamma.ev A 1).app (1 : ℕ)) δ = y)
    (k₁ : objMap (homSpaceMapOfEq ((pathGamma.ev A 1).app (1 : ℕ)) h₁ g₁) k = f)
    [(hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀ k₀
      k₀)).IsEquivalence]
    {p q : hoCat (((A.obj (1 : ℕ)).homSpace x' y').homSpace f' f')} (η θ : p ⟶ q)
    (H : IsMultipleBy S η θ) :
    IsMultipleBy S
      (((hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀ k₀ k₀)).inv ⋙
        hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 1).app (1 : ℕ)) h₁ g₁ k₁ k₁)).map η)
      (((hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀ k₀ k₀)).inv ⋙
        hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 1).app (1 : ℕ))
          h₁ g₁ k₁ k₁)).map θ) := by
  obtain ⟨a, φ, hφ, hm⟩ := H
  refine ⟨a, φ, hφ, ?_⟩
  simp only [Functor.comp_map]
  exact hm.pathEnds hA h₀ g₀ k₀ k₀ h₁ g₁ k₁ k₁

variable [Preadditive B] [Linear ℂ B]

/-- Comparisons at one end of an arrow of paths give linear comparisons at the other. -/
theorem exists_linear_endComparisons_pathEnds {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A)
    (S : ℂ → ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)
    {γ δ : ((pathGamma A).obj (1 : ℕ)).Obj} {k : (((pathGamma A).obj (1 : ℕ)).homSpace γ δ).Obj}
    {x y x' y' : (A.obj (1 : ℕ)).Obj} {f : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {f' : ((A.obj (1 : ℕ)).homSpace x' y').Obj}
    (h₀ : objMap ((pathGamma.ev A 0).app (1 : ℕ)) γ = x')
    (g₀ : objMap ((pathGamma.ev A 0).app (1 : ℕ)) δ = y')
    (k₀ : objMap (homSpaceMapOfEq ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀) k = f')
    (h₁ : objMap ((pathGamma.ev A 1).app (1 : ℕ)) γ = x)
    (g₁ : objMap ((pathGamma.ev A 1).app (1 : ℕ)) δ = y)
    (k₁ : objMap (homSpaceMapOfEq ((pathGamma.ev A 1).app (1 : ℕ)) h₁ g₁) k = f)
    (c : EndComparisons ((A.obj (1 : ℕ)).homSpace x y) f B)
    (hc : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) c.realize) :
    ∃ c' : EndComparisons ((A.obj (1 : ℕ)).homSpace x' y') f' B,
      IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) c'.realize := by
  have := isEquivalence_twoHomMap_ev hA 0 h₀ g₀ k₀
  have := isEquivalence_twoHomMap_ev hA 1 h₁ g₁ k₁
  obtain ⟨c', ⟨i⟩⟩ := exists_endComparisons_map
    (isCompleteNFoldSegal_homSpace ((isSymmetricMonoidalComplete_pathGamma hA).2 (1 : ℕ)) γ δ)
    (isCompleteNFoldSegal_homSpace (hA.2 (1 : ℕ)) x' y')
    (homSpaceMapOfEq ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀) k₀
    (c.pullback (homSpaceMapOfEq ((pathGamma.ev A 1).app (1 : ℕ)) h₁ g₁) k₁)
  dsimp only [EndComparisons.pullback] at i
  have h₂ : (hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀ k₀
      k₀)).IsEquivalence := isEquivalence_twoHomMap_ev hA 0 h₀ g₀ k₀
  have i' : hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 0).app (1 : ℕ)) h₀ g₀ k₀ k₀) ⋙
      c'.realize ≅ hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev A 1).app (1 : ℕ)) h₁ g₁ k₁ k₁) ⋙
        c.realize := i
  exact ⟨c', hc.of_iso_comp (isoOfCompIso i') fun z {_ _} η θ H =>
    isMultipleBy_pathEnds hA _ h₀ g₀ k₀ h₁ g₁ k₁ η θ H⟩

/-- Between arrows in one component comparisons of endomorphisms are carried over, linearity for
any classes of endomorphisms of the unit included. -/
theorem exists_linear_endComparisons {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A)
    (S : ℂ → ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)
    {x y x' y' : (A.obj (1 : ℕ)).Obj} {f : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    {f' : ((A.obj (1 : ℕ)).homSpace x' y').Obj}
    (e : SSet.π₀.mk (objMap (homSpaceArrow _ x' y') f') =
      SSet.π₀.mk (objMap (homSpaceArrow _ x y) f))
    (c : EndComparisons ((A.obj (1 : ℕ)).homSpace x y) f B)
    (hc : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) c.realize) :
    ∃ c' : EndComparisons ((A.obj (1 : ℕ)).homSpace x' y') f' B,
      IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) c'.realize := by
  obtain ⟨γ, δ, h₀, g₀, h₁, g₁, k, k₀, k₁⟩ :=
    exists_pathUple_arrow (fun M => (hA.2 (1 : ℕ)).2.1 M.unop) f' f e
  exact exists_linear_endComparisons_pathEnds hA S (γ := γ) (δ := δ) (k := k) h₀ g₀ k₀ h₁ g₁ k₁
    c hc

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion
open _root_.HigherFusion.FusEmbedding

open CategoryTheory MonoidalCategory Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace _root_.TensorCat TensorCat

open _root_.TensorCat.TCPresentation (homSpaceArrow)

open _root_.FusionFieldTheory FusionFieldTheory FusionFieldTheory.Dualizable CobordismProgram
  _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Linear comparisons at a 1-morphism of finite tensor categories are carried to the image in the
part of every model 1-morphism over it. -/
theorem exists_linear_endComparisons_incl {B : Type*} [Category B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B]
    {x y : (E.model.obj (1 : ℕ)).Obj}
    (f : ((E.model.obj (1 : ℕ)).homSpace x y).Obj)
    (c : EndComparisons ((E.tc.obj (1 : ℕ)).homSpace
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x)
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y))
      (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) f) B)
    (hc : IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) η θ) c.realize) :
    ∃ c' : EndComparisons ((E.part.obj (1 : ℕ)).homSpace _ _)
        (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) f) B,
      E.PreservesScalarMultiples c'.realize := by
  have h₁ : (hoCat.map (homSpaceMapOfEq (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      x y) (rfl : objMap _ f = _) (rfl : objMap _ f = _))).IsEquivalence :=
    E.isEquivalence_twoHomImage_tc (f := f) (f' := f)
  have h₂ : (hoCat.map (homSpaceMapOfEq (homSpaceMap (E.incl.app (1 : ℕ)) x y)
      (rfl : objMap _ f = _) (rfl : objMap _ f = _))).IsEquivalence :=
    E.isEquivalence_twoHomImage_incl (f := f) (f' := f)
  obtain ⟨c', ⟨i⟩⟩ := exists_endComparisons_map
    (isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) x y)
    (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) _ _)
    (homSpaceMap (E.incl.app (1 : ℕ)) x y) rfl
    (c.pullback (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) rfl)
  dsimp only [EndComparisons.pullback] at i
  exact ⟨c', E.preservesScalarMultiples_of_model_image c'.realize c.realize hc i⟩

end HigherFusion.FusEmbedding

end

end FurtherTheory.FusionLoops
