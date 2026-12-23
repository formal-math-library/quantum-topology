/-
The sign of closed 1-manifolds with a 3-framing.
-/
import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.Bordism.Higher.SliceSign
import Canon.Lemmas.HigherCat.ArrowEnds
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.LoopingSlice
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleParity

/-!
# The sign of closed framed 1-manifolds

A closed 1-manifold with a 3-framing has a sign, multiplicative in disjoint unions, which the two
ends of a framed surface share.  So the sign is a symmetric monoidal functor from the framed
bordisms of dimensions one to three to the group `{1, -1}`, as a symmetric monoidal 2-category with
only identity morphisms.

## Main definitions

* `HigherFusion.loopTuple`: the framed bordisms under a simplex of the looping.
* `HigherFusion.frameSign`: the sign.

## Main results

* `HigherFusion.frameSign_eq_of_homSpace`: the two ends of a framed surface have the same sign.
-/

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

universe u

variable {m : SegalGamma} {K : (Fin 2 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The tuple of framed bordisms under a simplex of the looping. -/
def loopTuple (q : (((framedBordLoop.{u}).obj m).obj K).obj L) :
    StableStrTuple (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 m
      (fun i => (loopIndex 1 K.unop i).len) L.unop.len :=
  ((iteratedLooping.toCell 1 _ _ K.unop).app L q).down

section

variable (q : (((framedBordLoop.{u}).obj m).obj K).obj L)

/-- The bordisms under the faces of a simplex. -/
theorem loopTuple_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') :
    loopTuple ((((framedBordLoop.{u}).obj m).obj K).map f q) =
      (loopTuple q).spatial f.unop.toOrderHom :=
  congrArg ULift.down (NatTrans.naturality_apply (iteratedLooping.toCell 1 _ _ K.unop) f q)

/-- The bordisms under the images of a simplex in the other levels. -/
theorem loopTuple_app {K' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : K ⟶ K') :
    loopTuple ((((framedBordLoop.{u}).obj m).map f).app L q) =
      (loopTuple q).reindex fun i => (loopIndexMap 1 f.unop i).toOrderHom :=
  congrArg (fun t => (t.app L q).down) (toCell_naturality 1 _ _ f.unop)

/-- The bordisms under a disjoint union. -/
theorem loopTuple_gamma {m' : SegalGamma} (f : m ⟶ m') :
    loopTuple ((((framedBordLoop.{u}).map f).app K).app L q) =
      (loopTuple q).gamma f.hom.toFun :=
  congrArg (fun t => (t.app L q).down) (iteratedLoopingMap_app_comp_toCell 1 (framedBordThree.map f)
    (objMap_map_gammaBase framedBordThree emptyBordBase f) K.unop)

/-- The base of the looping of the framed bordisms has no points. -/
theorem graph_gammaBase_eq_empty (β : Fin m) :
    (gammaBase framedBordThree.{u} emptyBordBase m).down.1.2 β = ∅ :=
  Set.iUnion_eq_empty.2 fun β => β.elim0

/-- The bordisms under a simplex of the looping have no points over the ends of the first
direction. -/
theorem emptyEnds_loopTuple (β : Fin m) : (loopTuple q).EmptyEnds β := by
  let v : ⦋0⦌ ⟶ L.unop := SimplexCategory.const _ _ 0
  let X := (framedBordThree.{u}).obj m
  let x := gammaBase framedBordThree.{u} emptyBordBase m
  let q' : ((X.homSpace x x).obj (op K.unop)) _⦋0⦌ :=
    (((framedBordLoop.{u}).obj m).obj K).map v.op q
  have hq : (loopTuple q).spatial v.toOrderHom = (X.homSpaceCell q').down :=
    (loopTuple_map q v.op).symm
  rw [← StableStrTuple.emptyEnds_spatial_iff v.toOrderHom, hq]
  refine (StableStrTuple.emptyEnds_iff (g := fun j i => (consEnd K.unop j i).toOrderHom) ?_
    ?_).2 fun j => ?_
  · exact Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩
  · exact fun j => Fin.cases (absurd rfl) fun _ _ => ⟨rfl, rfl⟩
  · refine (iff_of_π₀_eq (P := fun _ p => p.1.2 β = ∅)
      (fun _ _ v => StableStrTuple.graph_spatial_eq_empty_iff v)
      (π₀_mk_eq_of_ulift (X.π₀_mk_map_homSpaceCell q' j))).2 ?_
    rw [show ![x, x] j = x by fin_cases j <;> rfl]
    exact Set.eq_empty_of_subset_empty
      (Set.inter_subset_left.trans (graph_gammaBase_eq_empty.{u} β).le)

/-- The bordisms under a simplex of the looping have a sign. -/
theorem hasSign_loopTuple (β : Fin m) : (loopTuple q).HasSign β ((loopTuple q).sign β) :=
  (emptyEnds_loopTuple q β).hasSign_sign

end

/-- Pushing signs forward multiplies them. -/
theorem gammaPush_sign {n n' : ℕ} (f : Fin (n + 1) → Fin (n' + 1)) (s : Fin n → ℤˣ) (j : Fin n') :
    gammaPush f (fun i => ULift.up.{u} (Additive.ofMul (s i))) j =
      ULift.up (Additive.ofMul (∏ i, if f i.succ = j.succ then s i else 1)) := by
  rw [ofMul_prod]
  refine Eq.trans ?_ (map_sum AddEquiv.ulift.symm _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

/-- **The sign of closed framed 1-manifolds**, as a map of `Γ`-objects from the framed bordisms of
dimensions one to three to the group `{1, -1}`. -/
def frameSign : framedBordLoop.{u} ⟶
    (gammaConst 2).obj (AddCommMonCat.of (ULift.{u} (Additive ℤˣ))) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun q : (((framedBordLoop.{u}).obj m).obj K).obj L =>
            fun β : Fin m => ULift.up (Additive.ofMul ((loopTuple q).sign β))
          naturality := fun L L' f => by
            ext q
            exact funext fun β => congrArg (fun s => ULift.up (Additive.ofMul s))
              ((congrArg (StableStrTuple.sign · β) (loopTuple_map q f)).trans
                ((hasSign_loopTuple q β).spatial _).sign_eq) }
      naturality := fun K K' f => by
        ext L q
        exact funext fun β => congrArg (fun s => ULift.up (Additive.ofMul s))
          ((congrArg (StableStrTuple.sign · β) (loopTuple_app q f)).trans
            ((hasSign_loopTuple q β).reindex ⟨rfl, rfl⟩).sign_eq) }
  naturality m m' f := by
    ext K L q
    exact funext fun β => (congrArg (fun s => ULift.up (Additive.ofMul s))
      ((congrArg (StableStrTuple.sign · β) (loopTuple_gamma q f)).trans
        (StableStrTuple.HasSign.gamma (hasSign_loopTuple q) f.hom.toFun β).sign_eq)).trans
          (gammaPush_sign f.hom.toFun (loopTuple q).sign β).symm

/-- **The two ends of a framed surface** have the same sign. -/
theorem frameSign_eq_of_homSpace {x y : ((framedBordLoop.{u}).obj m).Obj}
    (f : (((framedBordLoop.{u}).obj m).homSpace x y).Obj) :
    objMap (frameSign.app m) x = objMap (frameSign.app m) y :=
  eq_of_homSpace_const_discrete (n := 1) (objMap (homSpaceMap (frameSign.app m) x y) f)

end HigherFusion
