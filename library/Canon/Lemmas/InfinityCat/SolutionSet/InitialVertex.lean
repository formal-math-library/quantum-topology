import Canon.InfinityCat.PreservesLimits
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.PreservesLimitsOp
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows
import Canon.Lemmas.InfinityCat.SolutionSet.SmallFillersOp

/-!
# Initial objects from solution sets

Let `G : D ⟶ C` preserve small limits, where `D` has them and both have small fillers.  The opposite
of `c / G` is `Gᵒᵖ / c`, which has small colimits and small fillers.  So it has a final vertex as
soon as a small set of its vertices receives edges from all: the colimit of a small model on the
set is then weakly final.

## Main results

* `InfinityCat.hasColimitsOfShape_op`: limits of `C` are colimits of its opposite.
* `InfinityCat.exists_isStronglyInitial_of_weaklyInitial`: a small weakly initial set gives an
  initial vertex.
* `InfinityCat.exists_isStronglyInitial_of_solutionSet`: so it does out of a presentable source.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.JoyalHorn.quasicategory_op

/-- The opposite of a quasicategory with small limits has small colimits. -/
theorem hasColimitsOfShape_op {C K : SSet.{u}} [Quasicategory C] (hC : HasSmallLimits.{w} C)
    (hK : ∀ n, Small.{w} (K.obj n)) : HasColimitsOfShape K C.op := fun p => by
  obtain ⟨c, hc⟩ := hC K.op (fun n => by
    have := hK n
    exact small_map opObjEquiv) (LeftExactCone.unopMap p)
  obtain ⟨d, -, hd⟩ := LeftExactCone.exists_cocone_opMap _ c
  have e : LeftExactCone.opMap (LeftExactCone.unopMap p) = p := by
    rw [LeftExactCone.opMap, LeftExactCone.opFunctor_map_unopMap, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
  have hd' := isColimitCocone_of_sset (hd.2 hc)
  exact ⟨coconeCylinder d, coconeApex d, (ι₀_coconeCylinder d).trans e, hd'⟩

/-- A colimit of the small model on a small set of vertices that receives edges from all vertices
is weakly final, so there is a final vertex. -/
theorem exists_isStronglyFinal_of_set {E : SSet.{u}} [Quasicategory E]
    (hfill : HasSmallFillers.{w} E)
    (hcolim : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K E)
    (S : Set (E _⦋0⦌)) [Small.{w} S] (hS : ∀ x : E _⦋0⦌, ∃ y ∈ S, Nonempty (Edge x y)) :
    ∃ u : E _⦋0⦌, IsStronglyFinal u := by
  obtain ⟨J, hJ, hJ₀, -⟩ := hfill.exists_smallModel_of_vertices S
  obtain ⟨P, w, hP₀, hP⟩ := hcolim (J : SSet.{u}) hJ J.ι
  refine exists_isStronglyFinal_of_edges hfill hcolim w fun x => ?_
  obtain ⟨y, hy, ⟨a⟩⟩ := hS x
  let l := MapEdge.component P hP₀ hP.choose ⟨y, (hJ₀ y).2 hy⟩
  exact ⟨(TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk a.toTruncated ≫
    Truncated.HomotopyCategory.homMk
      (l.ofEq rfl (SSet.const_app_vertex _ _) :).toTruncated)).choose⟩

/-- For a functor that preserves small limits out of a quasicategory that has them, between
quasicategories with small fillers, a small weakly initial set of `c / G` gives a strongly initial
vertex. -/
theorem exists_isStronglyInitial_of_weaklyInitial {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (hC : HasSmallFillers.{w} C) (hfD : HasSmallFillers.{w} D)
    (hlim : HasSmallLimits.{w} D) {G : D ⟶ C}
    (hG : PreservesSmallLimits.{w} G) {c : C _⦋0⦌} (S : Set ((underObjects G c) _⦋0⦌))
    [Small.{w} S] (hS : ∀ x, ∃ y ∈ S, Nonempty (Edge y x)) :
    ∃ v : (underObjects G c) _⦋0⦌, IsStronglyInitial v := by
  refine exists_isStronglyInitial_underObjects G c ?_
  let W := overObjects (opFunctor.map G) (opObjEquiv.symm c : C.op _⦋0⦌)
  let Φ : (underObjects G c).op ⟶ W := (underObjectsOpIso G c).hom
  have hGop := (preservesSmallColimits_iff _).1 (preservesSmallColimits_opFunctor_map hG)
  have : Small.{w} (Φ.app (op ⦋0⦌) '' (opObjEquiv.symm '' S)) := small_image _ _
  refine exists_isStronglyFinal_of_set (hfD.op.overObjects hC.op _ _)
    (fun K hK => hasColimitsOfShape_of_isPullback
      (a := overObjects.base (opFunctor.map G) (opObjEquiv.symm c))
      (b := Limits.pullback.snd _ _) (IsPullback.of_hasPullback _ _)
      (hasColimitsOfShape_op hlim hK) (hGop K hK))
    (Φ.app (op ⦋0⦌) '' (opObjEquiv.symm '' S)) fun x => ?_
  obtain ⟨x, rfl⟩ : ∃ z, Φ.app _ (opObjEquiv.symm z) = x :=
    ⟨opObjEquiv ((underObjectsOpIso G c).inv.app _ x), by
      rw [Equiv.symm_apply_apply]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (underObjectsOpIso G c).inv_hom_id (op ⦋0⦌)) x⟩
  obtain ⟨y, hy, ⟨a⟩⟩ := hS x
  let a' : Edge (X := (underObjects G c).op) (opObjEquiv.symm x) (opObjEquiv.symm y) :=
    Edge.mk (opObjEquiv.symm a.edge)
      ((op_δ _ _ _).trans (congrArg opObjEquiv.symm
        ((congrArg ((underObjects G c).δ _) (Equiv.apply_symm_apply _ _)).trans a.tgt_eq)))
      ((op_δ _ _ _).trans (congrArg opObjEquiv.symm
        ((congrArg ((underObjects G c).δ _) (Equiv.apply_symm_apply _ _)).trans a.src_eq)))
  exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ⟨a'.map Φ⟩⟩

/-- For a functor that preserves small limits out of a presentable quasicategory, a small weakly
initial set of `c / G` gives a strongly initial vertex. -/
theorem exists_isStronglyInitial_of_solutionSet {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (hC : HasSmallFillers.{w} C) (hD : IsPresentable.{w} D) {G : D ⟶ C}
    (hG : PreservesSmallLimits.{w} G) {c : C _⦋0⦌} (S : Set ((underObjects G c) _⦋0⦌))
    [Small.{w} S] (hS : ∀ x, ∃ y ∈ S, Nonempty (Edge y x)) :
    ∃ v : (underObjects G c) _⦋0⦌, IsStronglyInitial v := by
  exact exists_isStronglyInitial_of_weaklyInitial hC (hasSmallFillers_of_locallySmall hD.2.1)
    hD.hasSmallLimits hG S hS

end InfinityCat
