import Canon.HigherFusion.GappedBoundary.Scalars
import Canon.Lemmas.FurtherTheory.FusionLoops.Fus.FusDuals
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.PartTwoHom
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopPullback

/-!
# 3-morphisms in the model of `Fus`

An embedding of `Fus` comes with a model that maps to finite tensor categories. The levels of `Fus`
are unions of components, so the map is an equivalence on the 3-morphisms between two 1-morphisms,
and on double loops.

## Main results

* `FurtherTheory.FusionLoops.HigherFusion.FusEmbedding.isEquivalence_twoHomImage_tc`
* `FurtherTheory.FusionLoops.HigherFusion.FusEmbedding.isEquivalence_loopMap_toTC`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

noncomputable section

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops FurtherTheory.FusionLoops.HigherCat

namespace HigherFusion

open _root_.HigherFusion

/-- The levels of `Fus` are Kan complexes. -/
theorem kanComplex_fusGamma {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
    (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((fusGamma P).obj m).obj K) :=
  have : SSet.KanComplex ((A.obj m).obj K) := (P.monoidal.2 m).2.1 K.unop
  (isComponentInclusion_fusGamma P m K).kanComplex

/-- A levelwise weak equivalence from a complete 3-fold Segal space followed by an isomorphism on
the 3-morphisms between two 1-morphisms is an equivalence on them. -/
theorem isEquivalence_twoHomMap_of_isIso {X X' X'' : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X) (hX'' : IsCompleteNFoldSegal X'') (g : X ⟶ X') (g' : X' ⟶ X'')
    (kX' : ∀ M, SSet.KanComplex (X'.obj M)) (hg : ∀ M, IsWeakEquivalence (g.app M)) {a b : X.Obj}
    {a' b' : X'.Obj} {a'' b'' : X''.Obj} {f f' : (X.homSpace a b).Obj}
    {h h' : (X'.homSpace a' b').Obj} {k k' : (X''.homSpace a'' b'').Obj} (ha : objMap g a = a')
    (hb : objMap g b = b') (ha' : objMap g' a' = a'') (hb' : objMap g' b' = b'')
    (hf : objMap (homSpaceMapOfEq g ha hb) f = h) (hf' : objMap (homSpaceMapOfEq g ha hb) f' = h')
    (hk : objMap (homSpaceMapOfEq g' ha' hb') h = k)
    (hk' : objMap (homSpaceMapOfEq g' ha' hb') h' = k') [IsIso (twoHomMap g' ha' hb' hk hk')] :
    (hoCat.map (twoHomMap g ha hb hf hf' ≫ twoHomMap g' ha' hb' hk hk')).IsEquivalence := by
  have hL := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX a b) f f'
  have hL'' := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX'' a'' b'') k k'
  refine HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hL.1 hL''.1 _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun M => hL.2.1 M.unop)
      (fun M => hL''.2.1 M.unop) fun M => ?_)
  rw [NatTrans.comp_app]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_of_isIso _)
  exact isWeakEquivalence_homSpaceMapOfEq_app _ _ _
    (kanComplex_homSpace_obj (fun M => hX.2.1 M.unop) a b) (kanComplex_homSpace_obj kX' a' b')
    (isWeakEquivalence_homSpaceMapOfEq_app g ha hb (fun M => hX.2.1 M.unop) kX' hg) M

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The map from the model to finite tensor categories is an equivalence on the 3-morphisms between
two 1-morphisms with given images. -/
theorem isEquivalence_twoHomMap_tc {x y : (E.model.obj (1 : ℕ)).Obj}
    {f f' : ((E.model.obj (1 : ℕ)).homSpace x y).Obj} {a b : (E.tc.obj (1 : ℕ)).Obj}
    {k k' : ((E.tc.obj (1 : ℕ)).homSpace a b).Obj}
    (ha : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x = a)
    (hb : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y = b)
    (hk : objMap (homSpaceMapOfEq ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) ha hb) f = k)
    (hk' : objMap (homSpaceMapOfEq ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) ha hb) f' = k') :
    (hoCat.map (twoHomMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      ha hb hk hk')).IsEquivalence := by
  have ha' : objMap ((fusGamma.ι E.pres).app (1 : ℕ)) (objMap (E.toFus.app (1 : ℕ)) x) = a := ha
  have hb' : objMap ((fusGamma.ι E.pres).app (1 : ℕ)) (objMap (E.toFus.app (1 : ℕ)) y) = b := hb
  have e : ∀ z : ((E.model.obj (1 : ℕ)).homSpace x y).Obj,
      objMap (homSpaceMapOfEq ((fusGamma.ι E.pres).app (1 : ℕ)) ha' hb')
        (objMap (homSpaceMapOfEq (E.toFus.app (1 : ℕ)) rfl rfl) z) =
      objMap (homSpaceMapOfEq ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) ha hb) z := fun z =>
    (congrArg (fun t => objMap t z) (homSpaceMapOfEq_comp (E.toFus.app (1 : ℕ))
      ((fusGamma.ι E.pres).app (1 : ℕ)) rfl rfl ha' hb' ha hb)).symm
  have : IsIso (twoHomMap ((fusGamma.ι E.pres).app (1 : ℕ)) ha' hb' ((e f).trans hk)
      ((e f').trans hk')) := FusionFieldTheory.isIso_twoHom_part (fusGamma_part E.pres) ha' hb' _ _
  have h := isEquivalence_twoHomMap_of_isIso (E.model_complete.2 (1 : ℕ))
    (E.pres.monoidal.2 (1 : ℕ)) (E.toFus.app (1 : ℕ)) ((fusGamma.ι E.pres).app (1 : ℕ))
    (kanComplex_fusGamma E.pres (1 : ℕ)) (E.toFus_weakEquivalence _) rfl rfl ha' hb' rfl rfl
    ((e f).trans hk) ((e f').trans hk')
  exact (twoHomMap_comp (E.toFus.app (1 : ℕ)) ((fusGamma.ι E.pres).app (1 : ℕ)) rfl rfl ha' hb'
    rfl rfl ((e f).trans hk) ((e f').trans hk')) ▸ h

/-- The model maps to finite tensor categories by an equivalence on the 3-morphisms between two
1-morphisms. -/
theorem isEquivalence_twoHomImage_tc {x y : (E.model.obj (1 : ℕ)).Obj}
    {f f' : ((E.model.obj (1 : ℕ)).homSpace x y).Obj} :
    (hoCat.map (twoHomImage ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) f f')).IsEquivalence :=
  isEquivalence_twoHomMap_tc E rfl rfl rfl rfl

/-- The model maps to finite tensor categories by an equivalence on double loops. -/
theorem isEquivalence_loopMap_toTC (y : (E.model.obj (1 : ℕ)).Obj) :
    (hoCat.map (loopMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
      (rfl : objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y = _))).IsEquivalence :=
  isEquivalence_twoHomMap_tc E rfl rfl (objMap_homSpaceMapOfEq_idHom _ rfl)
    (objMap_homSpaceMapOfEq_idHom _ rfl)

end FusEmbedding

end HigherFusion

end FurtherTheory.FusionLoops
