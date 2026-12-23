import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.Comparison
import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.JoinSlice
import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.SlimEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.Links2.OrdinalSumReversal
import Canon.Lemmas.FurtherNotions.JoinCones

/-!
# Limits as terminal objects of the slice over a diagram

Let `p : K ⟶ X` be a diagram in an ∞-category `X`.  The simplices of the slice `SSet.sliceOver p`
are the maps `Δ[n] ⋆ K ⟶ X` that restrict to `p` on `K`, and its terminal objects are the limits of
`p` in the sense of Joyal and Lurie.  The library defines limits by another ∞-category of cones,
`SSet.coneSpace p`, whose objects are natural transformations to `p` from constant diagrams.  A map
on the join of a point with `K` gives such a natural transformation, and it is terminal in the slice
exactly when this is a limit cone.  The statement for colimits is known, and the opposite of the
slice over `p` is the slice under the opposite of `p`.

## Main definitions and results

* `SSet.sliceOverOpIso`: the opposite of the slice over a diagram.
* `SSet.isHomTerminal_sliceOver_iff_isLimitCone`: the comparison of limits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory Published2.OrdinalSum FurtherNotions InfinityCat
open ComparisonTheorems.ColimitSlice
open SSet.sliceUnder.JoinPos (unpos)

namespace SSet

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- The simplices of the opposite of `K` restrict as those of `K` along the map read backwards. -/
theorem augOp_symm_map (K : SSet.{u}) {b c : AugmentedSimplexCategoryᵒᵖ} (f : b ⟶ c)
    (σ : K.op.trivAugmentationPresheaf.obj b) :
    (augOp K c.unop).symm (K.op.trivAugmentationPresheaf.map f σ) =
      K.trivAugmentationPresheaf.map (revHom f.unop).op ((augOp K b.unop).symm σ) :=
  (Equiv.symm_apply_eq _).2 ((congrArg _ (Equiv.apply_symm_apply _ _).symm).trans
    (map_augOp K f.unop _))

/-- The simplices of `K` restrict as those of its opposite along the map read backwards. -/
theorem map_augOp_revHom (K : SSet.{u}) {b c : AugmentedSimplexCategoryᵒᵖ} (f : b ⟶ c)
    (σ : K.trivAugmentationPresheaf.obj b) :
    K.op.trivAugmentationPresheaf.map (revHom f.unop).op (augOp K b.unop σ) =
      augOp K c.unop (K.trivAugmentationPresheaf.map f σ) := by
  refine (map_augOp K (revHom f.unop) _).trans ?_
  rw [revHom_revHom]
  rfl

/-- Restriction in the second part of a simplex read forwards. -/
theorem map_whiskerRight_revHom (X : SSet.{u}) {a b b' : AugmentedSimplexCategory}
    (g : b' ⟶ b) (w : X.op.trivAugmentationPresheaf.obj (op (b ⊗ a))) :
    X.op.trivAugmentationPresheaf.map (revHom g ▷ a).op w =
      reverse X a b' (X.trivAugmentationPresheaf.map (a ◁ g).op ((reverse X a b).symm w)) := by
  have h := map_whiskerRight_reverse X a (revHom g) ((reverse X a b).symm w)
  rwa [Equiv.apply_symm_apply, revHom_revHom] at h

/-- **The opposite of the slice over a diagram** `p : K ⟶ X` is the slice under its opposite.  A
simplex of the slice over `p` is a map `Δ[n] ⋆ K ⟶ X` that is `p` on `K`; read backwards it is a map
`Kᵒᵖ ⋆ Δ[n] ⟶ Xᵒᵖ` that is `pᵒᵖ` on `Kᵒᵖ`. -/
noncomputable def sliceOverOpIso (p : K ⟶ X) : (sliceOver p).op ≅ sliceUnder (opFunctor.map p) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun s := ⟨{
        app b := ↾fun σ ↦ reverse X (inclusion.obj n.unop) b.unop
          ((opObjEquiv s).1.app b ((augOp K b.unop).symm σ))
        naturality b c f := by
          refine ConcreteCategory.hom_ext _ _ fun σ ↦
            Eq.trans ?_ (map_whiskerRight_reverse X _ f.unop _).symm
          refine congrArg (reverse X (inclusion.obj n.unop) c.unop) ?_
          refine Eq.trans ?_ (NatTrans.naturality_apply (opObjEquiv s).1 (revHom f.unop).op _)
          exact congrArg _ (augOp_symm_map K f σ) }, fun b σ ↦ (map_inl_reverse X _).trans
        ((congrArg (augOp X b.unop) ((opObjEquiv s).2 b _)).trans ((augOp_naturality p _).trans
          (congrArg _ (Equiv.apply_symm_apply _ _))))⟩
      invFun t := opObjEquiv.symm ⟨{
        app b := ↾fun σ ↦ (reverse X (inclusion.obj n.unop) b.unop).symm
          (t.1.app b (augOp K b.unop σ))
        naturality b c f := by
          refine ConcreteCategory.hom_ext _ _ fun σ ↦ (Equiv.symm_apply_eq _).2 ?_
          refine Eq.trans ?_ (map_whiskerRight_revHom X f.unop _)
          refine Eq.trans (congrArg (t.1.app c) ?_)
            (NatTrans.naturality_apply t.1 (revHom f.unop).op _)
          exact (map_augOp_revHom K f σ).symm }, fun b σ ↦
        (augOp X b.unop).injective ((map_inl_reverse X _).symm.trans
          ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
            ((t.2 b _).trans (augOp_naturality p _).symm)))⟩
      left_inv s := Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (Equiv.symm_apply_apply _ _).trans (congrArg _ (Equiv.symm_apply_apply _ _))))
      right_inv t := Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        (Equiv.apply_symm_apply _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))) })
    fun {_ _} θ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (NatTrans.ext (funext fun b ↦
      ConcreteCategory.hom_ext _ _ fun _ ↦
        (map_whiskerLeft_reverse X (inclusion.map θ.unop) b.unop _).symm))

/-- An object of the slice over a diagram, as an object of the slice under the opposite diagram. -/
noncomputable def sliceOverOp (v : (sliceOver p) _⦋0⦌) : (sliceUnder (opFunctor.map p)) _⦋0⦌ :=
  (sliceOverOpIso p).hom.app _ (opObjEquiv.symm v)

/-- The collapse of a cylinder onto the join with a point behind, read backwards, is the collapse
onto the join with a point in front. -/
theorem rev_collapse_comp_swap {m : SimplexCategory} (f : m ⟶ ⦋0⦌) (t : m ⟶ ⦋1⦌) :
    SimplexCategory.rev.map (collapse f t) ≫
      (WithInitial.down (swap (.of ⦋0⦌) (.of m)) : tensorObjOf m ⦋0⦌ ⟶ tensorObjOf ⦋0⦌ m) =
        JoinCones.cutOver m (SimplexCategory.rev.map t).toOrderHom := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  by_cases h : t.toOrderHom i.rev = 0
  · have h' : (SimplexCategory.rev.map t).toOrderHom i ≠ 0 := by
      change (t.toOrderHom i.rev).rev ≠ 0
      rw [h]
      decide
    refine Fin.ext (Eq.trans (b := i.val + 1) ?_ ?_)
    · change ((if t.toOrderHom i.rev = 0 then (inl' m ⦋0⦌).toOrderHom i.rev else _).rev).val = _
      rw [if_pos h, inl'_eval, Fin.val_rev]
      simp
      omega
    · change _ = ((unpos 0 m.len (if (SimplexCategory.rev.map t).toOrderHom i = 0 then _
        else Sum.inrₗ i))).val
      rw [if_neg h', ← sliceUnder.inr'_toOrderHom ⦋0⦌ m i, inr'_eval]
      simp
      omega
  · have h' : (SimplexCategory.rev.map t).toOrderHom i = 0 := by
      change (t.toOrderHom i.rev).rev = 0
      rw [Fin.eq_one_of_ne_zero _ h]
      decide
    refine Fin.ext (Eq.trans (b := 0) ?_ ?_)
    · change ((if t.toOrderHom i.rev = 0 then _ else
        (inr' m ⦋0⦌).toOrderHom (f.toOrderHom i.rev)).rev).val = _
      rw [if_neg h, inr'_eval, Fin.val_rev]
      simp
    · change _ = ((unpos 0 m.len (if (SimplexCategory.rev.map t).toOrderHom i = 0 then Sum.inlₗ 0
        else _))).val
      rw [if_pos h', ← sliceUnder.inl'_toOrderHom ⦋0⦌ m 0, inl'_eval]
      simp

/-- The cylinder of an object of the slice over a diagram, read backwards. -/
theorem cylinder_sliceOverOp (v : (sliceOver p) _⦋0⦌) :
    cylinder (sliceOverOp v) = fst K.op Δ[0] ▷ Δ[1] ≫ K.op ◁ intervalReverse ≫ opPair K Δ[1] ≫
      opFunctor.map (JoinCones.sliceOverCylinder v) := by
  ext m z
  refine Eq.trans (congrArg opObjEquiv.symm ?_) rfl
  refine (Functor.map_comp_apply X (swap (.of ⦋0⦌) (.of m.unop)).op
    (SimplexCategory.rev.map (collapse (stdSimplex.objEquiv z.1.2) (stdSimplex.objEquiv z.2))).op
      (JoinCones.overSimplex v (opObjEquiv z.1.1))).symm.trans ?_
  exact congrArg (fun φ : m.unop ⟶ tensorObjOf ⦋0⦌ m.unop ↦
    X.map φ.op (JoinCones.overSimplex v (opObjEquiv z.1.1)))
      (rev_collapse_comp_swap (stdSimplex.objEquiv z.1.2) (stdSimplex.objEquiv z.2))

/-- The two ways from an object of the slice over a diagram to a cocone under the opposite
diagram agree. -/
theorem comparison_sliceOverOp (v : (sliceOver p) _⦋0⦌) (c : (coneSpace p) _⦋0⦌)
    (hc : coneCylinder c = JoinCones.sliceOverCylinder v)
    (hx : coneApex c = JoinCones.overApex v) :
    (comparison (opFunctor.map p)).app _ (sliceOverOp v) =
      altSlice.coconeVertexOf
        (coconeCylinder ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)))
        (coconeApex ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)))
        (ι₀_coconeCylinder _) (ι₁_coconeCylinder _) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · refine (cylinder_sliceOverOp v).trans ?_
    rw [← hc]
    exact congrArg (_ ≫ ·) (coconeCylinder_coneOpIso c).symm
  · have h₁ : (sliceUnder.apexMap (opFunctor.map p)).app _ (sliceOverOp v) =
        opObjEquiv.symm (JoinCones.overApex v) :=
      congrArg opObjEquiv.symm (Functor.map_id_apply X _ (JoinCones.overApex v))
    have h₂ : coconeApex ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) =
        opObjEquiv.symm (coneApex c) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (coneOpIso_hom_snd _ p) (op ⦋0⦌))
        (opObjEquiv.symm c)
    refine yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (h₁.trans ?_))
    rw [← hx, ← h₂]
    exact (yonedaEquiv_const _).symm

/-- **Limits are the terminal objects of the slice over the diagram.**  Let `p : K ⟶ X` be a diagram
in an ∞-category and `v` an object of the slice over `p`, that is a map on the join of a point with
`K` that extends `p`.  Then `v` is terminal in the slice if and only if the cone `c` with the same
apex and with the natural transformation that `v` gives is a limit cone. -/
theorem isHomTerminal_sliceOver_iff_isLimitCone [Quasicategory X] (v : (sliceOver p) _⦋0⦌)
    (c : (coneSpace p) _⦋0⦌) (hc : coneCylinder c = JoinCones.sliceOverCylinder v)
    (hx : coneApex c = JoinCones.overApex v) :
    IsHomTerminal (sliceOver p) v ↔ IsLimitCone c := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have := quasicategory_sliceUnder (opFunctor.map p)
  have := isIso_toSlim (opFunctor.map p)
  have h : IsHomInitial (sliceOver p).op (opObjEquiv.symm v) ↔
      IsStronglyInitial (sliceOverOp v) := by
    refine ⟨fun h ↦ isStronglyInitial_of_isHomInitial
      (isHomInitial_map_of_iso (sliceOverOpIso p) h), fun h ↦ ?_⟩
    have h' := isHomInitial_map_of_iso (sliceOverOpIso p).symm h.isHomInitial
    rwa [sliceOverOp, Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'
  rw [isHomTerminal_iff_isHomInitial_op, isLimitCone_iff_isColimitCocone_coneOpIso, h,
    ← isStronglyInitial_app_iff_of_isIso (toSlim (opFunctor.map p)),
    ← isStronglyInitial_collapseMap_iff]
  refine (iff_of_eq (congrArg IsStronglyInitial ((congrArg (fun f ↦ f.app _ (sliceOverOp v))
    (toSlim_comp_collapseMap (opFunctor.map p))).trans
      (comparison_sliceOverOp v c hc hx)))).trans ?_
  rw [← isColimitCocone_iff_isStronglyInitial_coconeVertexOf]
  exact ⟨fun h ↦ h.sset, isColimitCocone_of_sset⟩

end SSet
