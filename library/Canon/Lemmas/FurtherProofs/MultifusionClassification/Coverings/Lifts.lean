/-
Strict lifts to a numbered covering are the homotopy fibre product of spaces of maps.
-/
import Canon.Lemmas.CobordismLurie.Equivariant.Projection
import Canon.Lemmas.FusionFieldTheory.FixedPoints.MapFibration
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Selections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Model
import Canon.Lemmas.FurtherProofs.MultifusionClassification.StrictMaps.Free

/-!
# Strict lifts and homotopy fibre products

For free superspaces the strictly equivariant maps are all maps of superspaces. So strict lifts
along a Kan fibration form a homotopy fibre product of spaces of maps.

## Main results

* `areEquivalent_pullback_strictMaps`: the fibre product of strictly equivariant maps out of free
  superspaces.
* `areEquivalent_strictLifts`: the strict lifts to a numbered covering.
-/

universe v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat HigherFusion Limits
  HomotopicalAlgebra
open homotopyFixedPoints (universalSpace)
open scoped SSet.modelCategoryQuillen

namespace FurtherProofs.MultifusionClassification

/-- Strictly equivariant maps are maps of superspaces. -/
noncomputable def strictToMap (X Y : Superspace.{w}) [SSet.KanComplex Y.X] :
    strictMaps X Y ⟶ Superspace.mapSpace X Y :=
  letI := tensorModObj BZTwo.{w}.X (universalSpace BZTwo.{w}.X) X.X
  haveI := isModHom_snd_tensorModObj BZTwo.{w}.X (universalSpace BZTwo.{w}.X) X.X
  equivariantHom.precomp (CobordismLow.equivariantVertex (snd (universalSpace BZTwo.{w}.X) X.X))

/-- The maps out of a free superspace are strictly equivariant up to homotopy. -/
theorem isWeakEquivalence_strictToMap {X Y : Superspace.{w}} [SSet.KanComplex Y.X]
    (hX : CobordismLurie.IsLevelwiseFree BZTwo.{w}.X X.X) :
    IsWeakEquivalence (strictToMap X Y) :=
  CobordismLurie.Equivariant.isWeakEquivalence_precomp_snd_universalSpace hX

/-- Strict lifts along a Kan fibration form a homotopy fibre product of spaces of maps. -/
theorem areEquivalent_pullback_strictMaps {X X' B W : Superspace.{w}} [SSet.KanComplex B.X]
    [SSet.KanComplex W.X] (hX : CobordismLurie.IsLevelwiseFree BZTwo.{w}.X X.X)
    (hX' : CobordismLurie.IsLevelwiseFree BZTwo.{w}.X X'.X) (f : X ⟶ X') (Br : B ⟶ W)
    [Fibration Br.hom] :
    AreEquivalent (pullback (strictMapsPost X Br) (strictMapsPre f W))
      (hoPullback (Superspace.mapSpacePost X Br) (Superspace.mapSpacePre f W)) := by
  have : Fibration (strictMapsPost X Br) :=
    FusionFieldTheory.fibration_equivariantPostcomp hX Br.hom
  have h (A C : Superspace.{w}) [SSet.KanComplex C.X]
      (hA : CobordismLurie.IsLevelwiseFree BZTwo.{w}.X A.X) : SSet.KanComplex (strictMaps A C) :=
    CobordismLurie.Equivariant.kanComplex_equivariantHom hA
  have := h X B hX
  have := h X W hX
  have := h X' W hX'
  have := kanComplex_mapSpace X (Y := B)
  have := kanComplex_mapSpace X (Y := W)
  have := kanComplex_mapSpace X' (Y := W)
  refine (AreEquivalent.of_map (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback _ _))).trans (.of_map
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_strictToMap hX)
        (isWeakEquivalence_strictToMap hX') (isWeakEquivalence_strictToMap hX) ?_ ?_))
  · rfl
  · rfl

variable {Q : Type w} [Category.{v} Q] (τ : IdInvolution Q) (s : Q ⥤ Numbers)
  (hs : ∀ q, s.map (τ.app q) = 𝟙 (s.obj q)) {B W : Superspace.{max w v}} (Br : B ⟶ W)

/-- The projection of the selections, as a map of superspaces. -/
noncomputable def selectionForget : (selectionInvolution τ s).superspace ⟶ τ.superspace :=
  IdInvolution.superspaceMap (Selection.forget s) fun _ => rfl

/-- A base has the weak homotopy type of its selections. -/
theorem isEquivariantWeakEquivalence_selectionForget :
    IsEquivariantWeakEquivalence (selectionForget τ s) := by
  have : (Selection.forget s).IsEquivalence :=
    { faithful := ⟨fun h => h⟩
      full := ⟨fun f => ⟨f, rfl⟩⟩
      essSurj := ⟨fun q => ⟨⟨q, 0⟩, ⟨Iso.refl q⟩⟩⟩ }
  exact isWeakEquivalence_nerveMap_of_isEquivalence (Selection.forget s)

/-- The selections of the points of a covering lie over its base. -/
theorem selectionMap_comp_selectionForget :
    selectionMap τ s hs ≫ selectionForget τ s = coveringMap τ s hs := rfl

/-- **The strict lifts to a numbered covering are the homotopy fibre product of spaces of maps.** -/
theorem areEquivalent_strictLifts (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f)
    [SSet.KanComplex B.X] [SSet.KanComplex W.X] [Fibration Br.hom] :
    AreEquivalent (strictLifts τ s hs Br)
      (hoPullback (Superspace.mapSpacePost (coveringInvolution τ s hs).superspace Br)
        (Superspace.mapSpacePre (coveringMap τ s hs) W)) := by
  have h : CobordismLurie.IsLevelwiseFree BZTwo.{max w v}.X
      (coveringInvolution τ s hs).superspace.X :=
    isLevelwiseFree_superspace fun x y f h => hτ f.1 (congrArg Subtype.val h)
  have h' : CobordismLurie.IsLevelwiseFree BZTwo.{max w v}.X
      (selectionInvolution τ s).superspace.X :=
    isLevelwiseFree_superspace fun x y f h => hτ (x := x.base) (y := y.base) f h
  refine (areEquivalent_pullback_strictMaps h h' (selectionMap τ s hs) Br).trans ?_
  exact (areEquivalent_hoPullback_mapSpace (𝟙 _) (selectionForget τ s) (isWeakEquivalence_id _)
    (isEquivariantWeakEquivalence_selectionForget τ s)
    ((selectionMap_comp_selectionForget τ s hs).trans (Category.id_comp _).symm) Br).symm

end FurtherProofs.MultifusionClassification
