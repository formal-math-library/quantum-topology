import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.RestrictionWhisker

/-!
# Precomposition with an adjunction of cocontinuous functors

If `F ⊣ G` and both functors preserve small colimits, composition with `G` is left adjoint to
composition with `F` on the infinity-categories of colimit preserving functors.  For `F : Sp ⟶ C`
the point of a compact object this makes evaluation at that object a right adjoint.

## Main results

* `InfinityCat.cocontinuousPrecomp`: precomposition on colimit preserving functors.
* `InfinityCat.Adjunction.nonempty_cocontinuousPrecomp`: the adjunction.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D : SSet.QCat.{u}}

/-- The colimit preserving functors between two quasicategories, as an object of `QCat`. -/
noncomputable abbrev cocontinuousQCat (C Z : SSet.QCat.{u}) : SSet.QCat.{u} :=
  fullQCat (funQCat C.obj Z) {g | SSet.PreservesSmallColimits.{w}
    ((homVertexEquiv C.obj Z.obj).symm g)}

/-- Composition with a colimit preserving functor preserves colimit preservation. -/
theorem funQCatPre_mem (Z : SSet.QCat.{u}) {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F.hom) (g : (funQCat D.obj Z).obj _⦋0⦌)
    (hg : SSet.PreservesSmallColimits.{w} ((homVertexEquiv D.obj Z.obj).symm g)) :
    SSet.PreservesSmallColimits.{w} ((homVertexEquiv C.obj Z.obj).symm
      ((funQCatPre Z F).hom.app _ g)) := by
  obtain ⟨g', rfl⟩ := (homVertexEquiv D.obj Z.obj).surjective g
  rw [Equiv.symm_apply_apply] at hg
  rw [show (funQCatPre Z F).hom.app _ (homVertexEquiv D.obj Z.obj g') =
      homVertexEquiv C.obj Z.obj (F.hom ≫ g') from
        (TwoCells.pre_app_funSimplex F.hom (fst D.obj Δ[0] ≫ g')).trans
          (congrArg TwoCells.funSimplex (whiskerRight_fst_assoc _ _ _)),
    Equiv.symm_apply_apply]
  exact PresentableObj.preservesSmallColimits_comp hF hg

/-- Composition with a colimit preserving functor, between colimit preserving functors. -/
noncomputable abbrev cocontinuousPrecomp (Z : SSet.QCat.{u}) {F : C ⟶ D}
    (hF : SSet.PreservesSmallColimits.{w} F.hom) :
    cocontinuousQCat.{w} D Z ⟶ cocontinuousQCat.{w} C Z :=
  fullQCatMap (funQCatPre Z F) (funQCatPre_mem Z hF)

/-- Composition with `G` is left adjoint to composition with `F` on all functors into `Z`, with
the transformations that the unit and the counit induce. -/
noncomputable def Adjunction.precompFunctors {F : C ⟶ D} {G : D ⟶ C} (adj : Adjunction F G)
    (Z : SSet.QCat.{u}) : Adjunction (funQCatPre Z G) (funQCatPre Z F) where
  unit := precompTransformation Z.obj adj.unit
  counit := precompTransformation Z.obj adj.counit
  ι₀_unit := by
    refine (lift_const_precompTransformation _ _).trans ?_
    rw [show lift (𝟙 C.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ adj.unit = 𝟙 _ from
      adj.ι₀_unit, MonoidalClosed.pre_id]
    rfl
  ι₁_unit := by
    refine (lift_const_precompTransformation _ _).trans ?_
    rw [show lift (𝟙 C.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ adj.unit = F.hom ≫ G.hom
      from adj.ι₁_unit, MonoidalClosed.pre_map]
    rfl
  ι₀_counit := by
    refine (lift_const_precompTransformation _ _).trans ?_
    rw [show lift (𝟙 D.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ adj.counit = G.hom ≫ F.hom
      from adj.ι₀_counit, MonoidalClosed.pre_map]
    rfl
  ι₁_counit := by
    refine (lift_const_precompTransformation _ _).trans ?_
    rw [show lift (𝟙 D.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ adj.counit = 𝟙 _ from
      adj.ι₁_counit, MonoidalClosed.pre_id]
    rfl
  left_triangle :=
    have ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    ⟨precompTransformation Z.obj τ,
      (whiskerLeft_precompTransformation _ τ).trans
        ((congrArg _ h₂).trans (precompTransformation_comp _ _).symm),
      (whiskerLeft_precompTransformation _ τ).trans
        ((congrArg _ h₀).trans (whiskerRight_precompTransformation _ _).symm),
      (whiskerLeft_precompTransformation _ τ).trans
        ((congrArg _ h₁).trans (precompTransformation_fst_comp _))⟩
  right_triangle :=
    have ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    ⟨precompTransformation Z.obj σ,
      (whiskerLeft_precompTransformation _ σ).trans
        ((congrArg _ h₂).trans (whiskerRight_precompTransformation _ _).symm),
      (whiskerLeft_precompTransformation _ σ).trans
        ((congrArg _ h₀).trans (precompTransformation_comp _ _).symm),
      (whiskerLeft_precompTransformation _ σ).trans
        ((congrArg _ h₁).trans (precompTransformation_fst_comp _))⟩

/-- **Precomposition with adjoint cocontinuous functors is adjoint.** -/
theorem Adjunction.nonempty_cocontinuousPrecomp {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) (hF : SSet.PreservesSmallColimits.{w} F.hom)
    (hG : SSet.PreservesSmallColimits.{w} G.hom) (Z : SSet.QCat.{u}) :
    Nonempty (Adjunction (cocontinuousPrecomp Z hG) (cocontinuousPrecomp Z hF)) :=
  ⟨(adj.precompFunctors Z).restrict (funQCatPre_mem Z hG) (funQCatPre_mem Z hF)⟩

end InfinityCat
