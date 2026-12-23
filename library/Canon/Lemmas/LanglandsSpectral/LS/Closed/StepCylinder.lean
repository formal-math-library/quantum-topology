import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareComponents

/-!
# The cylinder of a map of augmented diagrams

A map `φ` of diagrams of augmented objects over a map `f` of their bases gives a map out of the
product of two intervals and the nerve of the shape: the first interval is the direction of `φ`,
the second that of the augmentations.

## Main definitions and results

* `LanglandsSpectral.stepCylinder`, with its four sides;
* `LanglandsSpectral.augmentationFamily_moduleDiagram`: for square-zero extensions it is the family
  of augmentations.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {C : Type (u + 1)} [Category.{u} C] {J : Type} [SmallCategory J]

/-- A map of diagrams, read in small categories. -/
abbrev smallHom {F G : J ⥤ C} (α : F ⟶ G) :
    (AsSmall.down : AsSmall.{u + 1} J ⥤ J) ⋙ F ⋙ (AsSmall.up : C ⥤ AsSmall.{u + 1} C) ⟶
      AsSmall.down ⋙ G ⋙ AsSmall.up :=
  Functor.whiskerLeft AsSmall.down (Functor.whiskerRight α AsSmall.up)

/-- The map of nerves of a constant transformation. -/
theorem nerveHomotopy_smallHom_const {c d : C} (f : c ⟶ d) :
    nerveHomotopy (smallHom (J := J) ((Functor.const J).map f)) ≫ nerveOfAsSmall C =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
  have e : transformationFunctor (smallHom (J := J) ((Functor.const J).map f)) ⋙ AsSmall.down =
      CategoryTheory.Prod.fst (Fin 2) (AsSmall.{u + 1} J) ⋙ ComposableArrows.mk₁ f := by
    refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, m⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact heq_of_eq (Category.id_comp _)
    · exact heq_of_eq (Category.comp_id _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact heq_of_eq (Category.id_comp _)
  ext n σ
  exact congrArg ((SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1 ⋙ ·) e

/-- The map of nerves of a transformation at an object is its component. -/
theorem vertex_nerveHomotopy_smallHom {F G : J ⥤ C} (α : F ⟶ G) (j : J) :
    lift (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj j))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        nerveHomotopy (smallHom α) ≫ nerveOfAsSmall C =
      SSet.yonedaEquiv.symm (nerve.edgeMk (α.app j)).edge := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Eq.trans ?_ (Category.comp_id (α.app j))
  exact congrArg (α.app j ≫ ·) (G.map_id j)

variable {F G : J ⥤ C} {c d : C} (φ : F ⟶ G) (f : c ⟶ d) (a : F ⟶ (Functor.const J).obj c)
  (b : G ⟶ (Functor.const J).obj d) (h : φ ≫ b = a ≫ (Functor.const J).map f)

include h in
/-- The square of the map in small categories commutes. -/
theorem smallHom_square :
    smallHom φ ≫ smallHom b = smallHom a ≫ smallHom ((Functor.const J).map f) := by
  rw [← Functor.whiskerLeft_comp, ← Functor.whiskerRight_comp, h, Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp]

/-- **The cylinder of a map of augmented diagrams.** -/
def stepCylinder :
    (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ nerve (AsSmall.{u + 1} J)) ⟶ nerve C :=
  lift (lift (snd _ _ ≫ snd _ _) (fst _ _)) (snd _ _ ≫ fst _ _) ≫
    nerveSquare (smallHom φ) (smallHom ((Functor.const J).map f)) (smallHom a) (smallHom b)
      (smallHom_square φ f a b h) ≫
    nerveOfAsSmall C

/-- At the start of the step it is the cylinder of the first augmentations. -/
theorem intervalEnd_zero_stepCylinder :
    intervalEnd 0 _ ≫ stepCylinder φ f a b h =
      (β_ _ _).hom ≫ nerveHomotopy (smallHom a) ≫ nerveOfAsSmall C := by
  rw [stepCylinder, ← zero_nerveSquare (smallHom φ) _ (smallHom a) (smallHom b)
    (smallHom_square φ f a b h)]
  ext n x; rfl

/-- At the end of the step it is the cylinder of the second augmentations. -/
theorem intervalEnd_one_stepCylinder :
    intervalEnd 1 _ ≫ stepCylinder φ f a b h =
      (β_ _ _).hom ≫ nerveHomotopy (smallHom b) ≫ nerveOfAsSmall C := by
  rw [stepCylinder, ← one_nerveSquare (smallHom φ) _ (smallHom a) (smallHom b)
    (smallHom_square φ f a b h)]
  ext n x; rfl

/-- Before the augmentations it is the cylinder of the map. -/
theorem whiskerLeft_zero_stepCylinder :
    (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 0 _ ≫ stepCylinder φ f a b h =
      (β_ _ _).hom ≫ nerveHomotopy (smallHom φ) ≫ nerveOfAsSmall C := by
  rw [stepCylinder, ← ι₀_nerveSquare (smallHom φ) (smallHom ((Functor.const J).map f))
    (smallHom a) (smallHom b) (smallHom_square φ f a b h)]
  ext n x; rfl

/-- After the augmentations it is the map of the bases. -/
theorem whiskerLeft_one_stepCylinder :
    (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 _ ≫ stepCylinder φ f a b h =
      fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
  refine Eq.trans ?_ ((congrArg ((β_ _ _).hom ≫ ·) (nerveHomotopy_smallHom_const f)).trans ?_)
  · rw [stepCylinder, ← ι₁_nerveSquare (smallHom φ) (smallHom ((Functor.const J).map f))
      (smallHom a) (smallHom b) (smallHom_square φ f a b h)]
    ext n x; rfl
  · ext n x; rfl

/-- Before the augmentations, at an object, it is the component of the map. -/
theorem vertex_stepCylinder (j : J) :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj j)))) ≫ stepCylinder φ f a b h =
      SSet.yonedaEquiv.symm (nerve.edgeMk (φ.app j)).edge := by
  rw [← vertex_nerveHomotopy_smallHom φ j]
  refine Eq.trans ?_ (congrArg
    (lift (𝟙 (Δ[1] : SSet.{u + 1}))
      (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj j))) ≫ ·)
    (whiskerLeft_zero_stepCylinder φ f a b h)) |>.trans ?_
  · ext n x; rfl
  · ext n x; rfl

section Augmentations

variable {k : Type u} [CommRing k] {T : CommAlgCat.{u} k}
  (S : J ⥤ SimplicialObject (ModuleCat.{u} T))

/-- The augmentations of a diagram of square-zero extensions. -/
abbrev diagramAugmentation :
    S ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule T) ⟶
      (Functor.const J).obj (constantSimplicialAlgebra T) :=
  Functor.whiskerLeft S (simplicialAugmentation T)

/-- **Their cylinder is the family of augmentations.** -/
theorem augmentationFamily_moduleDiagram :
    augmentationFamily (moduleDiagram S) =
      ((β_ _ _).hom ≫ nerveHomotopy (smallHom (diagramAugmentation S)) ≫
          nerveOfAsSmall (SimplicialObject (CommAlgCat.{u} k))) ≫
        animatedAlgebras.ofSimplicialAlgebraFunctor k := by
  have e : transformationFunctor (smallHom (diagramAugmentation S)) ⋙ AsSmall.down =
      (𝟭 (Fin 2)).prod ((AsSmall.down : AsSmall.{u + 1} J ⥤ J) ⋙ S ⋙
          (AsSmall.up : _ ⥤ AsSmall.{u + 1} _) ⋙ AsSmall.down) ⋙
        transformationFunctor (simplicialAugmentation T) := by
    refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, m⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact HEq.rfl
    · exact HEq.rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact HEq.rfl
  rw [augmentationFamily, MonoidalClosed.uncurry_natural_left, augmentations,
    MonoidalClosed.uncurry_curry]
  ext n x
  refine congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app n) ?_
  exact (congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv x.1)).toFunctor.prod' x.2 ⋙ ·) e).symm

end Augmentations

end LanglandsSpectral

end
