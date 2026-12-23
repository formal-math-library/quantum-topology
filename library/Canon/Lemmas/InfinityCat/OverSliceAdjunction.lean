import Canon.Lemmas.InfinityCat.OverSliceLifting
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The fat slice is right adjoint to the fat join

For simplicial sets `X` and `Y` the fat join `X ⋄ Y` is the cylinder on `X × Y` with its start
collapsed to `X` and its end to `Y`.  As a simplicial set under `Y` it is a functor of `X`, and the
fat slice `W // t` over a diagram `t : Y ⟶ W` is the value at `t` of its right adjoint.

## Main results

* `InfinityCat.FatJoin.fatJoin`: the fat join with `Y`, as a functor to the simplicial sets under
  `Y`.
* `InfinityCat.FatJoin.exists_adjunction_altSliceOver`: **it has a right adjoint, which sends a
  diagram to the fat slice over it.**
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat.FatJoin

/-- The two ends of the cylinder on `X × Y`. -/
noncomputable abbrev cylinderEnds (X Y : SSet.{u}) : (X ⊗ Y) ⨿ (X ⊗ Y) ⟶ (X ⊗ Y) ⊗ Δ[1] :=
  coprod.desc ι₀ ι₁

/-- The two projections of `X × Y`. -/
noncomputable abbrev productEnds (X Y : SSet.{u}) : (X ⊗ Y) ⨿ (X ⊗ Y) ⟶ X ⨿ Y :=
  coprod.map (fst X Y) (snd X Y)

/-- The map of fat joins induced by a map `X ⟶ X'`. -/
noncomputable def fatJoinMap {X X' : SSet.{u}} (g : X ⟶ X') (Y : SSet.{u}) :
    pushout (cylinderEnds X Y) (productEnds X Y) ⟶
      pushout (cylinderEnds X' Y) (productEnds X' Y) :=
  pushout.map _ _ _ _ (g ▷ Y ▷ Δ[1]) (coprod.map g (𝟙 Y)) (coprod.map (g ▷ Y) (g ▷ Y))
    (by ext : 1 <;> simp [ι₀_comp, ι₁_comp]) (by ext : 1 <;> simp)

/-- The induced map on the cylinders. -/
@[reassoc]
theorem inl_fatJoinMap {X X' : SSet.{u}} (g : X ⟶ X') (Y : SSet.{u}) :
    pushout.inl _ _ ≫ fatJoinMap g Y = g ▷ Y ▷ Δ[1] ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

/-- The induced map on the two ends. -/
@[reassoc]
theorem inr_fatJoinMap {X X' : SSet.{u}} (g : X ⟶ X') (Y : SSet.{u}) :
    pushout.inr _ _ ≫ fatJoinMap g Y = coprod.map g (𝟙 Y) ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

variable (Y : SSet.{u})

/-- The **fat join** with `Y`: the cylinder on `X × Y` with its start collapsed to `X` and its end
to `Y`, as a simplicial set under `Y`. -/
noncomputable def fatJoin : SSet.{u} ⥤ Under Y where
  obj X := Under.mk (coprod.inr ≫ pushout.inr (cylinderEnds X Y) (productEnds X Y))
  map g := Under.homMk (fatJoinMap g Y) (by
    refine (Category.assoc _ _ _).trans ((congrArg _ (inr_fatJoinMap g Y)).trans ?_)
    simp)
  map_id X := Under.UnderMorphism.ext (pushout.hom_ext (by
    refine (inl_fatJoinMap _ Y).trans ?_
    simp) (by
    refine (inr_fatJoinMap _ Y).trans ?_
    simp))
  map_comp f g := Under.UnderMorphism.ext (pushout.hom_ext
    ((inl_fatJoinMap _ Y).trans (by
      simp [inl_fatJoinMap, inl_fatJoinMap_assoc]))
    ((inr_fatJoinMap _ Y).trans (by
      simp [inr_fatJoinMap, inr_fatJoinMap_assoc])))

variable {Y}

/-- The map of fat slices induced by a map of diagrams out of `Y`. -/
noncomputable def fatSliceMap {t t' : Under Y} (f : t ⟶ t') :
    altSliceOver t.hom ⟶ altSliceOver t'.hom :=
  altSliceOver.lift (altSliceOver.eval t.hom ≫ f.right) (altSliceOver.forget t.hom ≫ f.right)
    (by rw [← Category.assoc, altSliceOver.ι₀_eval, Category.assoc])
    (by rw [← Category.assoc, altSliceOver.ι₁_eval, Category.assoc, Under.w])

/-- The induced map on the cylinders. -/
@[reassoc]
theorem fatSliceMap_eval {t t' : Under Y} (f : t ⟶ t') :
    (fatSliceMap f ▷ Y ▷ Δ[1]) ≫ altSliceOver.eval t'.hom = altSliceOver.eval t.hom ≫ f.right :=
  altSliceOver.lift_eval _ _ _ _

/-- The induced map and the projections. -/
@[reassoc]
theorem fatSliceMap_forget {t t' : Under Y} (f : t ⟶ t') :
    fatSliceMap f ≫ altSliceOver.forget t'.hom = altSliceOver.forget t.hom ≫ f.right :=
  altSliceOver.lift_forget _ _ _ _

variable (Y) in
/-- The fat slices over the diagrams out of `Y`, as a functor of the diagram. -/
noncomputable def fatSlice : Under Y ⥤ SSet.{u} where
  obj t := altSliceOver t.hom
  map f := fatSliceMap f
  map_id t := altSliceOver.hom_ext (by simp [fatSliceMap_eval]) (by simp [fatSliceMap_forget])
  map_comp f g := altSliceOver.hom_ext (by simp [fatSliceMap_eval, fatSliceMap_eval_assoc])
    (by simp [fatSliceMap_forget, fatSliceMap_forget_assoc])

/-- The start of the cylinder in the fat join is the first factor. -/
@[reassoc]
theorem ι₀_fatJoin (X Y : SSet.{u}) :
    ι₀ ≫ pushout.inl (cylinderEnds X Y) (productEnds X Y) =
      fst X Y ≫ coprod.inl ≫ pushout.inr _ _ := by
  simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc] using
    congrArg (coprod.inl ≫ ·) (pushout.condition (f := cylinderEnds X Y) (g := productEnds X Y))

/-- The end of the cylinder in the fat join is the second factor. -/
@[reassoc]
theorem ι₁_fatJoin (X Y : SSet.{u}) :
    ι₁ ≫ pushout.inl (cylinderEnds X Y) (productEnds X Y) =
      snd X Y ≫ coprod.inr ≫ pushout.inr _ _ := by
  simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc] using
    congrArg (coprod.inr ≫ ·) (pushout.condition (f := cylinderEnds X Y) (g := productEnds X Y))

/-- The map to the fat slice given by a map out of the fat join. -/
noncomputable def toFatSlice {X : SSet.{u}} {t : Under Y} (k : (fatJoin Y).obj X ⟶ t) :
    X ⟶ altSliceOver t.hom :=
  altSliceOver.lift (pushout.inl (cylinderEnds X Y) (productEnds X Y) ≫ k.right)
    (coprod.inl ≫ pushout.inr (cylinderEnds X Y) (productEnds X Y) ≫ k.right)
    (ι₀_fatJoin_assoc X Y _) ((ι₁_fatJoin_assoc X Y _).trans
      (congrArg (snd X Y ≫ ·) ((Category.assoc _ _ _).symm.trans (Under.w k))))

/-- The map out of the fat join given by a map to the fat slice. -/
noncomputable def ofFatSlice {X : SSet.{u}} {t : Under Y} (s : X ⟶ altSliceOver t.hom) :
    (fatJoin Y).obj X ⟶ t :=
  Under.homMk (pushout.desc ((s ▷ Y ▷ Δ[1]) ≫ altSliceOver.eval t.hom)
    (coprod.desc (s ≫ altSliceOver.forget t.hom) t.hom) (by
      ext : 1
      · rw [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc, ι₀_comp_assoc,
          altSliceOver.ι₀_eval, whiskerRight_fst_assoc]
      · rw [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc, ι₁_comp_assoc,
          altSliceOver.ι₁_eval, whiskerRight_snd_assoc]))
    ((Category.assoc _ _ _).trans
      ((congrArg (coprod.inr ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inr_desc _ _)))

/-- The maps out of the fat join and to the fat slice correspond naturally in `X`. -/
theorem ofFatSlice_comp {X X' : SSet.{u}} {t : Under Y} (g : X' ⟶ X) (s : X ⟶ altSliceOver t.hom) :
    ofFatSlice (g ≫ s) = (fatJoin Y).map g ≫ ofFatSlice s :=
  Under.UnderMorphism.ext (pushout.hom_ext
    ((pushout.inl_desc _ _ _).trans (((inl_fatJoinMap_assoc g Y _).trans
      (congrArg ((g ▷ Y ▷ Δ[1]) ≫ ·) (pushout.inl_desc _ _ _))).trans (by simp)).symm)
    ((pushout.inr_desc _ _ _).trans (((inr_fatJoinMap_assoc g Y _).trans
      (congrArg (coprod.map g (𝟙 Y) ≫ ·) (pushout.inr_desc _ _ _))).trans (by simp)).symm))

/-- The maps out of the fat join and to the fat slice correspond naturally in the diagram. -/
theorem toFatSlice_comp {X : SSet.{u}} {t t' : Under Y} (k : (fatJoin Y).obj X ⟶ t) (f : t ⟶ t') :
    toFatSlice (k ≫ f) = toFatSlice k ≫ fatSliceMap f := by
  refine altSliceOver.hom_ext ((altSliceOver.lift_eval _ _ _ _).trans (Eq.symm ?_))
    ((altSliceOver.lift_forget _ _ _ _).trans (Eq.symm ?_))
  · rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight, Category.assoc,
      fatSliceMap_eval, ← Category.assoc]
    exact (congrArg (· ≫ f.right) (altSliceOver.lift_eval _ _ _ _)).trans (Category.assoc _ _ _)
  · rw [Category.assoc, fatSliceMap_forget, ← Category.assoc]
    exact (congrArg (· ≫ f.right) (altSliceOver.lift_forget _ _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (coprod.inl ≫ ·) (Category.assoc _ _ _)))

/-- **The fat slice is right adjoint to the fat join.** -/
noncomputable def fatJoinAdjunction : fatJoin Y ⊣ fatSlice Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv X t :=
        { toFun := toFatSlice
          invFun := ofFatSlice
          left_inv k := Under.UnderMorphism.ext (pushout.hom_ext
            ((pushout.inl_desc _ _ _).trans (altSliceOver.lift_eval _ _ _ _))
            ((pushout.inr_desc _ _ _).trans (by
              ext : 1
              · rw [coprod.inl_desc]
                exact altSliceOver.lift_forget _ _ _ _
              · rw [coprod.inr_desc]
                exact (Under.w k).symm.trans (Category.assoc _ _ _))))
          right_inv s := altSliceOver.hom_ext
            ((altSliceOver.lift_eval _ _ _ _).trans (pushout.inl_desc _ _ _))
            ((altSliceOver.lift_forget _ _ _ _).trans
              ((congrArg (coprod.inl ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inl_desc _ _))) }
      homEquiv_naturality_left_symm := ofFatSlice_comp
      homEquiv_naturality_right := toFatSlice_comp }

/-- **The fat slice is the value of the right adjoint of the fat join**: the functor that sends `X`
to the fat join `X ⋄ Y` under `Y` has a right adjoint, and this sends a diagram `t : Y ⟶ W` to the
fat slice of `W` over `t`. -/
theorem exists_adjunction_altSliceOver (Y : SSet.{u}) :
    ∃ (R : Under Y ⥤ SSet.{u}) (_ : fatJoin Y ⊣ R),
      ∀ {W : SSet.{u}} (t : Y ⟶ W), R.obj (Under.mk t) = altSliceOver t :=
  ⟨fatSlice Y, fatJoinAdjunction, fun _ => rfl⟩

end InfinityCat.FatJoin
