import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.JointlyConservative

/-!
# Maps into a presentable infinity-category with a conservative family of right adjoints

A map into a presentable infinity-category is accessible and preserves small limits when its
composites with a small jointly conservative family of such maps are and do: colimits and limits
are detected by the family (compare Lurie, *Higher topos theory*, Proposition 5.1.2.2).

## Main results

* `InfinityCat.isRightMap_of_forall_comp`
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {Z A : SSet.{u}} [Quasicategory Z] [Quasicategory A]

omit [Quasicategory A] in
/-- A jointly conservative family stays one on opposites. -/
theorem isInvertibleEdge_op_of_forall {ι : Type*} {Y : ι → SSet.{u}} {U : ∀ i, A ⟶ Y i}
    (hU : ∀ {x y : A _⦋0⦌} (e : Edge x y), (∀ i, IsInvertibleEdge (e.map (U i))) →
      IsInvertibleEdge e) {x y : A.op _⦋0⦌} (e : Edge x y)
    (he : ∀ i, IsInvertibleEdge (e.map (opFunctor.map (U i)))) : IsInvertibleEdge e := by
  obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
  let e' : Edge y x := Edge.mk (opObjEquiv e.edge)
    (opObjEquiv.symm.injective ((op_δ A 0 e.edge).symm.trans e.tgt_eq))
    (opObjEquiv.symm.injective ((op_δ A 1 e.edge).symm.trans e.src_eq))
  have h : opEdge e' = e := Edge.ext (opObjEquiv.symm_apply_apply _)
  rw [← h] at he ⊢
  refine (hU e' fun i => (isInvertibleEdge_opEdge_iff _).1 ?_).opEdge
  rw [← opEdge_map]
  exact he i

variable {ι : Type v} [Small.{w} ι] {Y : ι → SSet.{u}} [∀ i, Quasicategory (Y i)]
  {U : ∀ i, A ⟶ Y i}

/-- **A map with right adjoint composites is a right map.** -/
theorem isRightMap_of_forall_comp (hA : IsPresentable.{w} A)
    (hU : ∀ {x y : A _⦋0⦌} (e : Edge x y), (∀ i, IsInvertibleEdge (e.map (U i))) →
      IsInvertibleEdge e) (hUr : ∀ i, IsRightMap.{w} (U i))
    (hUc : ∀ i, SSet.PreservesSmallColimits.{w} (U i)) {G : Z ⟶ A}
    (hG : ∀ i, IsRightMap.{w} (G ≫ U i)) : IsRightMap.{w} G := by
  choose κ hκ hK using fun i => isAccessibleFunctor_iff.1 (hG i).1
  let b := max Cardinal.aleph0 (⨆ i, κ i)
  have hb : ∀ i, κ i ≤ Order.succ b := fun i =>
    (le_ciSup Cardinal.bddAbove_of_small i).trans ((le_max_right _ _).trans (Order.le_succ b))
  refine ⟨isAccessibleFunctor_iff.2 ⟨Order.succ b, Cardinal.isRegular_succ (le_max_left _ _),
    fun K hKs hF e x hh => ?_⟩, preservesSmallLimits_iff_op.2 fun K hKs e x hh => ?_⟩
  · obtain ⟨c, a, hc₀, hc⟩ := hA.hasColimitsOfShape hKs (ι₀ ≫ e ≫ G)
    refine (IsColimitCocone.iff_forall_comp hU hc
      (fun i => (preservesSmallColimits_iff _).1 (hUc i) K hKs c a hc) hc₀.symm
      (ι₁_comp_comp_eq_const G hh.1)).2 fun i => ?_
    rw [Category.assoc]
    exact hK i K hKs (isCardinalFiltered_of_le (hb i) hF) e x hh
  · have := SSet.JoyalHorn.quasicategory_op (S := A)
    have : ∀ i, Quasicategory (Y i).op := fun i => SSet.JoyalHorn.quasicategory_op
    obtain ⟨c, a, hc₀, hc⟩ := hA.hasSmallLimits.hasColimitsOfShape_op hKs
      (ι₀ ≫ e ≫ opFunctor.map G)
    refine (IsColimitCocone.iff_forall_comp (isInvertibleEdge_op_of_forall hU) hc
      (fun i => preservesSmallLimits_iff_op.1 (hUr i).2 K hKs c a hc) hc₀.symm
      (ι₁_comp_comp_eq_const _ hh.1)).2 fun i => ?_
    have hi := preservesSmallLimits_iff_op.1 (hG i).2 K hKs e x hh
    rw [Functor.map_comp, ← Category.assoc] at hi
    exact hi

end InfinityCat
