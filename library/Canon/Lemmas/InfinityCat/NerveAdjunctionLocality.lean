import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Left fibrations are local along nerves of left adjoints

For an adjunction `L ⊣ G` and a map `w` out of the nerve of the target of `L`, every left
fibration over the base of `w` is local along the nerve of `L`.  The nerve of `L` factors through
the nerve of the collage of `G`: the first map is left anodyne, by the counit, and the second has
a homotopy inverse over the base, by the unit.

## Main results

* `InfinityCat.leftAnodyne_nerveMap_inl`: the collage is left anodyne under its source of arrows.
* `InfinityCat.isLocalAlong_nerveMap_of_adjunction`: locality along the nerve of a left adjoint.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The inclusion of `D` in the collage of a functor to it is left anodyne on nerves. -/
theorem leftAnodyne_nerveMap_inl (G : C ⥤ D) :
    SSet.leftAnodyne (nerveMap (Collage.inl G)) := by
  have : Mono (nerveMap (Collage.inl G)) :=
    mono_of_mono_fac (show nerveMap (Collage.inl G) ≫ nerveMap (Collage.retraction G) = 𝟙 _
      from rfl)
  refine SSet.leftAnodyne_of_deformation _ (nerveMap (Collage.retraction G))
    (nerveHomotopy (Collage.counit G)) (fst _ _) ?_ ((ι₁_nerveHomotopy _).trans rfl) ?_
  · exact (ι₀_nerveHomotopy _).trans rfl
  · rw [whiskerRight_nerveMap_comp_nerveHomotopy]
    exact ((nerveHomotopy_id (Collage.inl G)).symm.trans (congrArg nerveHomotopy (by
      ext c
      rfl))).trans rfl

/-- The unit of the collage becomes an identity after the reflection. -/
theorem whiskerRight_unit_reflection {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) :
    Functor.whiskerRight (Collage.unit adj) (Collage.reflection adj) =
      𝟙 (Collage.reflection adj) := by
  ext (d | c)
  · exact (congrArg (adj.homEquiv d (L.obj d)).symm (adj.homEquiv_id d).symm).trans
      ((adj.homEquiv d (L.obj d)).symm_apply_apply (𝟙 _))
  · rfl

/-- **Left fibrations are local along the nerves of left adjoints.** -/
theorem isLocalAlong_nerveMap_of_adjunction {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G)
    {B : SSet.{max u v}} (w : nerve C ⟶ B) {W : Over B} (hW : leftFibrations W.hom) :
    IsLocalAlong (Over.homMk (nerveMap L) rfl : Over.mk (nerveMap L ≫ w) ⟶ Over.mk w) W := by
  let ρ := nerveMap (Collage.reflection adj)
  have hiρ : nerveMap (Collage.inr G) ≫ ρ = 𝟙 _ := rfl
  have hjρ : nerveMap (Collage.inl G) ≫ ρ = nerveMap L := rfl
  let i : Over.mk w ⟶ Over.mk (ρ ≫ w) :=
    Over.homMk (nerveMap (Collage.inr G))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hiρ).trans (Category.id_comp w)))
  let r : Over.mk (ρ ≫ w) ⟶ Over.mk w := Over.homMk ρ rfl
  let j : Over.mk (nerveMap L ≫ w) ⟶ Over.mk (ρ ≫ w) :=
    Over.homMk (nerveMap (Collage.inl G))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) hjρ))
  have hi : IsLocalAlong i W := by
    refine isLocalAlong_of_homotopyInverse hW i r (fst _ _) (ι₀_fst _) ((ι₁_fst _).trans rfl) rfl
      (nerveHomotopy (Collage.unit adj)) ((ι₀_nerveHomotopy _).trans rfl)
      ((ι₁_nerveHomotopy _).trans rfl) ?_
    change nerveHomotopy (Collage.unit adj) ≫ ρ ≫ w = fst _ _ ≫ ρ ≫ w
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ w)
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).trans
        ((congrArg nerveHomotopy (whiskerRight_unit_reflection adj)).trans
          (nerveHomotopy_id _))))).trans (Category.assoc _ _ _)
  have hr : IsLocalAlong r W := by
    refine IsLocalAlong.of_comp_left hi ?_
    have : i ≫ r = 𝟙 (Over.mk w) := Over.OverMorphism.ext hiρ
    rw [this]
    exact isLocalAlong_of_isIso hW _
  have hjr : j ≫ r = (Over.homMk (nerveMap L) rfl : Over.mk (nerveMap L ≫ w) ⟶ Over.mk w) :=
    Over.OverMorphism.ext hjρ
  rw [← hjr]
  exact (isLocalAlong_of_leftAnodyne j (leftAnodyne_nerveMap_inl G) hW).comp hr

end InfinityCat
