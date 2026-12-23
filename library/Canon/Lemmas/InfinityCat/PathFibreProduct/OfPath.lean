import Canon.Lemmas.InfinityCat.PathFibreProductComparison

/-!
# Maps to a fibre product by paths

## Main definitions

* `InfinityCat.pathFibreProduct.ofPath`: the map given by two maps and a vertical path between
  their images, with `ofPath_fst`, `ofPath_snd` and `ofPath_homotopy`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {S : SSet.{u}} {X U V T : Over S} {f : X ⟶ V} {g : U ⟶ V} (x : T ⟶ X) (y : T ⟶ U)
  (G : T.left ⊗ Δ[1] ⟶ V.left) (hG : G ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ T.hom)
  (h₀ : SSet.ι₀ ≫ G = x.left ≫ f.left) (h₁ : SSet.ι₁ ≫ G = y.left ≫ g.left)

/-- The map to the fibre product by paths given by two maps and a vertical path between their
images. -/
def ofPath : T ⟶ pathFibreProduct f g :=
  Over.homMk (pullback.lift (pullback.lift x.left y.left ((Over.w x).trans (Over.w y).symm))
      (SSet.VerticalPath.curry V.hom G hG) (by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_fst,
          pullback.lift_fst_assoc, SSet.VerticalPath.ends_fst, SSet.VerticalPath.comp_source,
          SSet.VerticalPath.whiskerRight_curry_ev]
        exact h₀.symm
      · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_snd,
          pullback.lift_snd_assoc, SSet.VerticalPath.ends_snd, SSet.VerticalPath.comp_target,
          SSet.VerticalPath.whiskerRight_curry_ev]
        exact h₁.symm))
    ((pullback.lift_fst_assoc _ _ _ _).trans ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w x)))

/-- Its first projection. -/
theorem ofPath_fst : ofPath x y G hG h₀ h₁ ≫ fst f g = x :=
  Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _))

/-- Its second projection. -/
theorem ofPath_snd : ofPath x y G hG h₀ h₁ ≫ snd f g = y :=
  Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _))

/-- Its path. -/
theorem ofPath_homotopy : ((ofPath x y G hG h₀ h₁).left ▷ Δ[1]) ≫ homotopy f g = G :=
  ((comp_whiskerRight_assoc _ _ _ _).symm.trans (congrArg
    (· ▷ Δ[1] ≫ SSet.VerticalPath.ev V.hom) (pullback.lift_snd _ _ _))).trans
      (SSet.VerticalPath.whiskerRight_curry_ev _ _ _)

end InfinityCat.pathFibreProduct

end
