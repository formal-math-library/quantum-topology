import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.ArrowClasses
import Canon.Lemmas.FurtherTheory.FusionLoops.Labels.HomBridge
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Products of tensor categories as pairs of labelled objects

* `homSpaceMapOfEq_comp_pairPins`: Arrows as pinned edges are natural.
* `mapPoint_edge_arrFunctor`: the edge of the image of an arrow is the image of its edge.
* `exists_comp_arr_iso`: the composite of two arrows is an arrow of the composite class.
* `isInvertible_arr`: an arrow whose class is an isomorphism is an invertible 1-morphism.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open _root_.HigherCat HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

open _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Dualizable

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{u} (n + 2)} (φ : X ⟶ X')

/-- A map carries the marks of objects to the marks of their images. -/
theorem mapPoint_objMark (x : X.Obj) :
    mapPoint (Bridge.cellsMap 1 φ) (objMark X x) = objMark X' (objMap φ x) :=
  congrArg (fun k => k.app (op ⦋0⦌) x)
    (φ.naturality (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op)

/-- The identification of the levels with those of the cells is natural. -/
theorem curryMap_placeInv (a b : SimplexCategoryᵒᵖ) :
    ((curryMap φ).app a).app ((onePlace n).op.obj b) ≫ (placeInv X' a).app b =
      (placeInv X a).app b ≫ ((Bridge.cellsMap 1 φ).app a).app b :=
  (φ.naturality _).symm

variable {x y : X.Obj} {x' y' : X'.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')

/-- **Arrows as pinned edges are natural.** -/
theorem homSpaceMapOfEq_comp_pairPins (b : SimplexCategoryᵒᵖ) :
    (homSpaceMapOfEq φ hx hy).app ((onePlace n).op.obj b) ≫ (pairPins X' x' y').app b =
      (pairPins X x y).app b ≫ ((Bridge.pinnedMap (Bridge.cellsMap 1 φ)).app (op ⦋1⦌)).app b := by
  subst hx hy
  dsimp only [homSpaceMapOfEq, pairPins, hoPullbackFunctor.map, Bridge.pinnedMap,
    hoPullbackRows.map, homSpace, hoPullbackFunctor, Bridge.pinned, hoPullbackRows]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ (curryMap_placeInv φ _ b) ?_ ?_
  · refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (funext fun v : Fin 2 => by
      fin_cases v
      · exact (mapPoint_objMark φ x).symm
      · exact (mapPoint_objMark φ y).symm)
  · refine vertexPower.hom_ext fun v : Fin 2 => ?_
    fin_cases v
    · exact congrArg (fst _ _ ≫ ·) (curryMap_placeInv φ _ b)
    · exact congrArg (snd _ _ ≫ ·) (curryMap_placeInv φ _ b)

variable (hX : IsCompleteNFoldSegal X) (hX' : IsCompleteNFoldSegal X')

/-- The edge of the image of an arrow is the image of its edge. -/
theorem mapPoint_edge_arrFunctor (a : (X.homSpace x y).Obj) :
    mapPoint (Bridge.pinnedMap (Bridge.cellsMap 1 φ)) ((arrFunctor hX x y).obj (hoCat.mk a)).edge =
      ((arrFunctor hX' x' y').obj (hoCat.mk (objMap (homSpaceMapOfEq φ hx hy) a))).edge := by
  refine Eq.trans ?_ (congrArg (((pairPins X' x' y').app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (fun k => k.app (op ⦋0⦌) a) ((homSpaceMapOfEq φ hx hy).naturality
      (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)))
  exact (congrArg (fun k => k.app (op ⦋0⦌) ((X.homSpace x y).objZero a))
    (homSpaceMapOfEq_comp_pairPins φ hx hy (op ⦋0⦌))).symm

end FusionFieldTheory.Dualizable

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u w

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace

open _root_.CobordismLow.DimensionTwo.DualPart CobordismLow.DimensionTwo.DualPart _root_.TensorCat
  TensorCat

open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Dualizable

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj}

/-- The 1-morphism of an arrow. -/
abbrev arr (a : (X.homSpace x y).Obj) : pt hX x ⟶ pt hX y :=
  (arrFunctor hX x y).obj (hoCat.mk a)

/-- Arrows with one class are isomorphic 1-morphisms. -/
theorem nonempty_arr_iso {a b : (X.homSpace x y).Obj}
    (h : hoCat.homMk a = hoCat.homMk b) : Nonempty (arr hX a ≅ arr hX b) :=
  (HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj ((homMk_eq_iff hX).1 h)).map
    (arrFunctor hX x y).mapIso

/-- The composite of two arrows is an arrow of the composite class. -/
theorem exists_comp_arr_iso (a : (X.homSpace x y).Obj) (b : (X.homSpace y z).Obj) :
    ∃ c : (X.homSpace x z).Obj, hoCat.homMk c = hoCat.homMk a ≫ hoCat.homMk b ∧
      Nonempty (arr hX a ≫ arr hX b ≅ arr hX c) := by
  obtain ⟨_, ⟨(t : (X.compSpace x y z).Obj), h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique
    (isCompleteSegalSpace_zeroSlice hX).1
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk a) (SSet.π₀.mk b)
  have e₁ : hoCat.homMk (objMap (X.compFirst x y z) t) = hoCat.homMk a :=
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₁)
  have e₂ : hoCat.homMk (objMap (X.compSecond x y z) t) = hoCat.homMk b :=
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₂)
  obtain ⟨i⟩ := nonempty_arr_iso hX e₁
  obtain ⟨j⟩ := nonempty_arr_iso hX e₂
  refine ⟨objMap (X.compComposite x y z) t, ?_, ⟨?_⟩⟩
  · rw [← hoCat.homMk_comp, e₁, e₂]
  · exact Bicategory.whiskerRightIso i.symm _ ≪≫ Bicategory.whiskerLeftIso _ j.symm ≪≫
      compIso hX t

/-- An arrow whose class is an isomorphism is an invertible 1-morphism. -/
theorem isInvertible_arr {a : (X.homSpace x y).Obj} (e : hoCat.mk x ≅ hoCat.mk y)
    (ha : hoCat.homMk a = e.hom) : IsInvertible (arr hX a) := by
  obtain ⟨b, hb⟩ := exists_homMk_eq hX e.inv
  have key : ∀ {p q : X.Obj} (f : (X.homSpace p q).Obj) (g : (X.homSpace q p).Obj),
      hoCat.homMk f ≫ hoCat.homMk g = 𝟙 _ → Nonempty (arr hX f ≫ arr hX g ≅ 𝟙 (pt hX p)) := by
    intro p q f g h
    obtain ⟨c, hc, ⟨i⟩⟩ := exists_comp_arr_iso hX f g
    obtain ⟨j⟩ := nonempty_arr_iso hX (hc.trans (h.trans (hoCat.homMk_idHom p).symm))
    exact ⟨i ≪≫ j ≪≫ arrIdIso hX p⟩
  obtain ⟨i⟩ := key a b (by rw [ha, hb, e.hom_inv_id])
  obtain ⟨j⟩ := key b a (by rw [ha, hb, e.inv_hom_id])
  exact ⟨arr hX b, ⟨i.symm⟩, ⟨j⟩⟩

end Arrows

end FusionFieldTheory.Dualizable

end

end FurtherTheory.FusionLoops
