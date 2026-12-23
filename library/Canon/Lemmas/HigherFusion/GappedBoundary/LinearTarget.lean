import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.Lemmas.TensorCat.TC.Comparison
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Nonzero boundary theories with values in a linear target

Let the 2-morphisms between two 1-morphisms of a target be the objects of a preadditive category,
with the classes of 3-morphisms as its morphisms.  Then a boundary theory is nonzero exactly when
its value at some nonempty closed curve times the half-interval is a nonzero object, or its value
at some nonempty closed surface times the half-interval is a nonzero morphism.

## Main definitions

* `HigherFusion.LinearTarget.IsNonzeroObject X p`: the 2-morphism `p` is a nonzero object.
* `HigherFusion.LinearTarget.IsNonzeroVector X p`: the 3-morphism `p` is a nonzero morphism.

## Main results

* `HigherFusion.LinearTarget.isNonzeroTwoMorphism_iff`,
  `HigherFusion.LinearTarget.isNonzeroThreeMorphism_iff`: the notions read without a linear
  structure are these.
* `HigherFusion.LinearTarget.isNonzeroBoundaryTheory_iff`: the nonzero boundary theories.
-/

namespace HigherFusion.LinearTarget

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation
open HigherBord CobordismProgram

noncomputable section

section Arrows

variable {n : ℕ} {W : NUpleSimplicialSpace.{0} (n + 1)} (hW : IsCompleteNFoldSegal W)
include hW

/-- In a complete fold Segal space an arrow is a composite of two exactly when its class is the
composite of theirs. -/
theorem isCompositeArrow_iff {x y z : W.Obj} {f : (W.homSpace x y).Obj}
    {g : (W.homSpace y z).Obj} {h : (W.homSpace x z).Obj} :
    IsCompositeArrow W f g h ↔ hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h := by
  refine ⟨LabelComparison.homMk_comp_of_isCompositeArrow, fun e => ?_⟩
  have hS : IsSegalSpace W.zeroSlice :=
    (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice hW).1
  obtain ⟨w, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique hS (x := W.objZero x)
    (y := W.objZero y) (z := W.objZero z) (SSet.π₀.mk f) (SSet.π₀.mk g)
  have e₁ := (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hW x y)
    (objMap (W.compFirst x y z) t) f).2 h₁
  have e₂ := (FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hW y z)
    (objMap (W.compSecond x y z) t) g).2 h₂
  refine ⟨t, e₁, e₂, (LabelComparison.homMk_eq_iff_isEquivalentObj hW).1 ?_⟩
  have c := hoCat.homMk_comp (X := W) (x := x) (y := y) (z := z) t
  exact c.symm.trans ((congrArg (· ≫ _) (hoCat.homMk_eq_of_isEquivalentObj e₁)).trans
    ((congrArg (_ ≫ ·) (hoCat.homMk_eq_of_isEquivalentObj e₂)).trans e))

variable [Preadditive (hoCat W)]

/-- Where the classes of arrows form a preadditive category, an object has an endomorphism other
than the identity exactly when it is not a zero object. -/
theorem exists_endomorphism_iff (x : W.Obj) :
    (∃ η : (W.homSpace x x).Obj, ¬ IsEquivalentObj (W.homSpace x x) η (W.idHom x)) ↔
      ¬ Limits.IsZero (hoCat.mk x) := by
  have key (η : (W.homSpace x x).Obj) :
      IsEquivalentObj (W.homSpace x x) η (W.idHom x) ↔ hoCat.homMk η = 𝟙 (hoCat.mk x) := by
    rw [← LabelComparison.homMk_eq_iff_isEquivalentObj hW, hoCat.homMk_idHom]
  constructor
  · rintro ⟨η, hη⟩ h
    exact hη ((key η).2 (h.eq_of_src _ _))
  · intro h
    obtain ⟨η, hη⟩ := hoCat.exists_homMk_eq
      (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice hW).1
      (0 : hoCat.mk x ⟶ hoCat.mk x)
    exact ⟨η, fun e => h ((Limits.IsZero.iff_id_eq_zero _).2 (((key η).1 e).symm.trans hη))⟩

/-- Where the classes of arrows form a preadditive category, some endomorphism of its source changes
an arrow by composition exactly when the class of the arrow is not `0`. -/
theorem exists_not_isCompositeArrow_iff {x y : W.Obj} (v : (W.homSpace x y).Obj) :
    (∃ s : (W.homSpace x x).Obj, ¬ IsCompositeArrow W s v v) ↔ hoCat.homMk v ≠ 0 := by
  simp only [isCompositeArrow_iff hW]
  constructor
  · rintro ⟨s, hs⟩ h
    exact hs (by rw [h, Limits.comp_zero])
  · intro h
    obtain ⟨s, hs⟩ := hoCat.exists_homMk_eq
      (FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_zeroSlice hW).1
      (0 : hoCat.mk x ⟶ hoCat.mk x)
    exact ⟨s, fun e => h (by rw [← e, hs, Limits.zero_comp])⟩

end Arrows

section Morphisms

variable (X : NUpleSimplicialSpace.{0} 3)
  [∀ (a b : X.Obj) (f g : (oneHom X a b).Obj), Preadditive (hoCat (twoHom X f g))]

/-- The 2-morphism `p` of a linear target is, up to equivalence, an object `V` of the category of
2-morphisms between two 1-morphisms that is not a zero object. -/
def IsNonzeroObject (p : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj) : Prop :=
  ∃ (a b : X.Obj) (f g : (oneHom X a b).Obj) (V : (twoHom X f g).Obj),
    IsEquivalentObj ((X.curry _⦋1⦌).curry _⦋1⦌) (objMap (doubleArrowMap X f g) V) p ∧
      ¬ Limits.IsZero (hoCat.mk V)

/-- The 3-morphism `p` of a linear target is, up to equivalence, a morphism `v` of the category of
2-morphisms between two 1-morphisms that is not `0`. -/
def IsNonzeroVector (p : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) : Prop :=
  ∃ (a b : X.Obj) (f g : (oneHom X a b).Obj) (V V' : (twoHom X f g).Obj)
    (v : ((twoHom X f g).homSpace V V').Obj),
    IsEquivalentObj (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌)
        (objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (doubleArrowMap X f g) V V') v)) p ∧
      hoCat.homMk v ≠ 0

variable {X}

/-- The 2-morphisms between two 1-morphisms form a complete Segal space. -/
theorem isCompleteNFoldSegal_twoHom {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {a b : X.Obj} (f g : (oneHom X a b).Obj) : IsCompleteNFoldSegal (twoHom X f g) :=
  FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace
    (FurtherTheory.FusionLoops.HigherCat.isCompleteNFoldSegal_homSpace hX a b) f g

/-- In a linear target the nonzero 2-morphisms are the nonzero objects. -/
theorem isNonzeroTwoMorphism_iff (hX : IsCompleteNFoldSegal X)
    (p : ((X.curry _⦋1⦌).curry _⦋1⦌).Obj) : IsNonzeroTwoMorphism X p ↔ IsNonzeroObject X p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun f => exists_congr fun g =>
    exists_congr fun V => and_congr_right fun _ =>
      exists_endomorphism_iff (isCompleteNFoldSegal_twoHom hX f g) V

/-- In a linear target the nonzero 3-morphisms are the nonzero morphisms. -/
theorem isNonzeroThreeMorphism_iff (hX : IsCompleteNFoldSegal X)
    (p : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    IsNonzeroThreeMorphism X p ↔ IsNonzeroVector X p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun f => exists_congr fun g =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun v => and_congr_right fun _ =>
      exists_not_isCompositeArrow_iff (isCompleteNFoldSegal_twoHom hX f g) v

end Morphisms

/-- **The nonzero boundary theories with values in a linear target.**  Let the 2-morphisms between
any two 1-morphisms of the target `C` form a preadditive category.  A boundary theory `Zb` with
values in `C` is nonzero exactly when its value at some nonempty closed curve times the
half-interval is a nonzero object, or its value at some nonempty closed surface times the
half-interval is a nonzero morphism, a vector of the space of morphisms. -/
theorem isNonzeroBoundaryTheory_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    [∀ (a b : (C.obj (1 : ℕ)).Obj) (f g : (oneHom (C.obj (1 : ℕ)) a b).Obj),
      Preadditive (hoCat (twoHom (C.obj (1 : ℕ)) f g))]
    (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj) :
    IsNonzeroBoundaryTheory Zb ↔
      (∃ (q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 1)))) _⦋0⦌)
          (p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌),
        IsClosedCell 1 q ∧ IsTimesHalfInterval 1 (Fin.last 2) q p.1.1.1 (p.1.1.2 0) ∧
          IsNonzeroObject (C.obj (1 : ℕ))
            ((symmMonoidalFun.evalAt C (op (loopIndex 2 (zeroIndex 1))) p).app (op ⦋0⦌) Zb)) ∨
      ∃ (q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
          (p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌),
        IsClosedCell 2 q ∧ IsTimesHalfInterval 2 (Fin.last 2) q p.1.1.1 (p.1.1.2 0) ∧
          IsNonzeroVector (C.obj (1 : ℕ))
            ((symmMonoidalFun.evalAt C (op (loopIndex 3 (zeroIndex 0))) p).app (op ⦋0⦌) Zb) :=
  or_congr
    (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      isNonzeroTwoMorphism_iff hC _)
    (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      isNonzeroThreeMorphism_iff hC _)

end

end HigherFusion.LinearTarget
