import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.LoopExists
import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.LabelledLoops
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.ActionMultiples
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreNondegenerate
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The functor that returns labels

* `exists_loopComparisons_centre_of_labels`: comparisons of the double loops with the centre, given
  a functor that returns the labels.
* `exists_linear_centreFunctor`: the action of the double loops gives a braided linear functor to
  the centre, with every property that the functor of any associator of the action has.
* `hasLabelFunctor_of_centre`: the label functor.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory MonoidalCategory Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram _root_.TensorCat TensorCat
  _root_.TensorCat.FinBimodCat TensorCat.FinBimodCat

open _root_.FurtherTheory.FusionLoops.FusionFieldTheory (isCompleteNFoldSegal_oneHom)

open _root_.FusionFieldTheory.Dualizable FusionFieldTheory.Dualizable
  _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart

open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- A braided functor from a category of double loops at `Φ` to its centre that turns products
with scalars into multiples and takes every loop labelled by `z` to `z` up to isomorphism. -/
abbrev HasLabelFunctor {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
    (Φ : FinTensorCat.{0, 0, 1} ℂ) {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    [BraidedCategory B] (c : GridComparisons (A.obj (1 : ℕ)) (P.obj Φ) B) : Prop :=
  ∃ (G : B ⥤ DrinfeldCenter Φ.carrier) (_ : G.Braided),
    IsLinearFor (fun w {_ _} η θ => IsMultipleBy (fun {_} φ =>
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P w)) η θ) (c.realize ⋙ G) ∧
    ∀ (b₀ : twoPt P (regular Φ) ≌ idPt (P.obj Φ) P.complete) (z : DrinfeldCenter Φ.carrier)
      (l : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj Φ) (P.obj Φ)).homSpace
        ((A.obj (1 : ℕ)).idHom (P.obj Φ)) ((A.obj (1 : ℕ)).idHom (P.obj Φ)))),
      Nonempty ((arrFunctor (isCompleteNFoldSegal_oneHom P Φ Φ) _ _).obj l ≅
          labelledLoop P b₀ z) →
        Nonempty (G.obj (c.realize.obj l) ≅ z)

/-- **Comparisons of the double loops with the centre**, given a functor that returns the
labels. -/
theorem exists_loopComparisons_centre_of_labels {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) (Φ : FinTensorCat.{0, 0, 1} ℂ) [IsMultifusion ℂ Φ.carrier]
    (h : ∀ {B : Type 1} [Category.{0} B] [MonoidalCategory B] [BraidedCategory B]
      (c : GridComparisons (A.obj (1 : ℕ)) (P.obj Φ) B), HasLabelFunctor P Φ c) :
    ∃ c : GridComparisons (A.obj (1 : ℕ)) (P.obj Φ) (DrinfeldCenter Φ.carrier),
      IsLinearFor (fun w {_ _} η θ => IsMultipleBy (fun {_} φ =>
        IsUnitMultiple φ (vectScalar P 1) (vectScalar P w)) η θ) c.realize := by
  have := DrinfeldCenter.isMultifusion_of_isMultifusion ℂ (C := Φ.carrier)
  obtain ⟨B, _, _, _, ⟨c₁⟩⟩ := exists_loopComparisons (x := P.obj Φ) (P.monoidal.2 (1 : ℕ))
  obtain ⟨b₀, J, hJ, hJm, hJl⟩ := exists_labelledLoops P (C := Φ)
  have := c₁.isEquivalence
  let : Category.{0} (ULift.{1} B) := uliftCategory B
  let c₂ := c₁.push
    (Monoidal.equivalenceTransported
      (ULift.equivalence : CategoryTheory.Equivalence B (ULift.{1} B))).functor
  obtain ⟨G, _, hG, hl⟩ := h c₂
  exact exists_loopComparisons_of_labels P c₂ G hG J hJm fun z => hl b₀ z _ (hJl z)

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory MonoidalCategory Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace _root_.TensorCat TensorCat _root_.TensorCat.FinBimodCat
  TensorCat.FinBimodCat

open _root_.FusionFieldTheory FusionFieldTheory

open _root_.FusionFieldTheory.Dualizable FusionFieldTheory.Dualizable
  _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart

open scoped Bicategory

noncomputable section

namespace HigherFusion

section Generic

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {u x : (C.obj (1 : ℕ)).Obj}
  {f : (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x).Obj}
  {Φ : Type*} [Category Φ] [MonoidalCategory Φ] [Preadditive Φ] [Linear ℂ Φ]
  [MonoidalPreadditive Φ] [MonoidalLinear ℂ Φ]
  (E : EndComparisons (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x) f Φ)
  {B : Type*} [Category B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons (n := 0) (C.obj (1 : ℕ)) x B) (h : (ArrowOver (n := 0 + 1) u x).Obj)
  (hh : objMap (arrowOverFst (n := 0 + 1) u x) h = f)
  (S : ℂ → ∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)

attribute [local instance] loopActionMonoidal ActionAssociator.centreMonoidal

set_option maxHeartbeats 800000 in
/-- The action of the double loops gives a braided linear functor to the centre, with every
property that the functor of any associator of the action has. -/
theorem exists_linear_centreFunctor
    (hE : ∀ {z : ℂ} {a} {φ : a ⟶ a}, S z φ →
      ∀ {g g' : hoCat (((C.obj (1 : ℕ)).homSpace u x).homSpace f f)} {η θ : g ⟶ g'},
        IsUnitMultiple φ η θ → E.realize.map θ = z • E.realize.map η)
    (Q : (B ⥤ DrinfeldCenter Φ) → Prop)
    (e : ∀ T : ActionAssociator (loopAction (n := 0) E LC h hh (hC.2 (1 : ℕ))), Q T.centre) :
    ∃ (G : B ⥤ DrinfeldCenter Φ) (_ : G.Braided),
      IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) (LC.realize ⋙ G) ∧ Q G := by
  obtain ⟨T⟩ := exists_actionAssociator_loopAction (n := 0) E LC h hh (hC.2 (1 : ℕ))
  obtain ⟨α, -⟩ := isReadingFactor_loopAction (n := 0) E LC h hh (hC.2 (1 : ℕ))
  exact ⟨T.centre, T.centreBraided, isLinearFor_centre hC E LC h hh S _ α T hE, e T⟩

end Generic

section Regular

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {Φ : FinTensorCat.{0, 0, 1} ℂ}

attribute [local instance] loopActionMonoidal ActionAssociator.centreMonoidal

set_option maxHeartbeats 800000 in
/-- **The label functor.** For a linear reading of the endomorphisms of the regular module
category, it suffices that the functor of the action of the double loops returns the labels. -/
theorem hasLabelFunctor_of_centre {B : Type 1} [Category.{0} B] [MonoidalCategory B]
    [BraidedCategory B] (LC : GridComparisons (n := 0) (A.obj (1 : ℕ)) (P.obj Φ) B)
    (c : EndComparisons (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (A.obj (1 : ℕ))
      (P.obj (FinTensorCat.vect ℂ)) (P.obj Φ)) (P.one (vectRegular Φ)) Φ.carrier)
    (hc : ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {z : ℂ},
      IsUnitMultiple φ (vectScalar P 1) (vectScalar P z) →
      ∀ {g h} {η θ : g ⟶ h}, IsUnitMultiple φ η θ → c.realize.map θ = z • c.realize.map η)
    (h : (ArrowOver (n := 0 + 1) (P.obj (FinTensorCat.vect ℂ)) (P.obj Φ)).Obj)
    (hh : objMap (arrowOverFst (n := 0 + 1) _ _) h = P.one (vectRegular Φ))
    (e : ∀ T : ActionAssociator (loopAction (n := 0) c LC h hh (P.monoidal.2 (1 : ℕ))),
      ∀ (b₀ : twoPt P (regular Φ) ≌ idPt (P.obj Φ) P.complete) (z : DrinfeldCenter Φ.carrier)
        (l : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj Φ) (P.obj Φ)).homSpace
          ((A.obj (1 : ℕ)).idHom (P.obj Φ)) ((A.obj (1 : ℕ)).idHom (P.obj Φ)))),
        Nonempty ((arrFunctor (isCompleteNFoldSegal_oneHom P Φ Φ) _ _).obj l ≅
            labelledLoop P b₀ z) →
          Nonempty (T.centre.obj (LC.realize.obj l) ≅ z)) :
    HasLabelFunctor P Φ LC :=
  exists_linear_centreFunctor P.monoidal c LC h hh
    (fun w {_} φ => IsUnitMultiple φ (vectScalar P 1) (vectScalar P w))
    (fun hφ _ _ _ _ H => hc hφ H) _ e

end Regular

end HigherFusion

end

end FurtherTheory.FusionLoops
