import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.GluedMap

/-!
# Evaluation of local systems at a rational point

A rational point of a scheme gives a section of its de Rham prestack, along which a family of
local systems is evaluated.  A trivial local system is evaluated to the identity, and a family that
is trivial on a chart through the point, such as the glued map, to its parameter.

## Main definitions

* `InfinityCat.mappingFibration.evalSection σ`
* `LanglandsStatement.pointSection p`

## Main results

* `LanglandsStatement.comp_evalSection_of_trivial`
* `LanglandsStatement.areNaturallyEquivalentOver_evalSection_of_chart`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Simplicial
open DerivedGeometry InfinityCat Opposite

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N N' W T : Over S}

/-- Evaluation of a mapping object along a section of its source. -/
def evalSection (σ : Over.mk (𝟙 S) ⟶ N) (W : Over S) : mappingFibration N W ⟶ W :=
  Over.homMk (U := mappingFibration N W)
    (V := Over.mk (pullback.snd (mappingFibration N W).hom N.hom ≫ N.hom))
    (pullback.lift (𝟙 _) ((mappingFibration N W).hom ≫ σ.left) (by
      rw [Category.id_comp, Category.assoc, Over.w σ]
      exact (Category.comp_id _).symm))
    (by
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      rw [Category.assoc, Over.w σ]
      exact Category.comp_id _) ≫ eval N W

/-- A family evaluated along a section is its adjunct restricted along the section. -/
theorem comp_evalSection_left (σ : Over.mk (𝟙 S) ⟶ N) (f : T ⟶ mappingFibration N W) :
    (f ≫ evalSection σ W).left =
      pullback.lift (𝟙 _) (T.hom ≫ σ.left) (by
          rw [Category.id_comp, Category.assoc, Over.w σ]
          exact (Category.comp_id _).symm) ≫ (uncurry f).left := by
  simp only [evalSection, uncurry, Over.comp_left, Over.homMk_left]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (eval N W).left) ?_).trans
    (Category.assoc _ _ _))
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
      Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, Over.w f]

/-- Evaluation along a section that factors through `j` is evaluation after restriction. -/
theorem comp_evalSection_precomp (j : N' ⟶ N) (σ : Over.mk (𝟙 S) ⟶ N')
    (f : T ⟶ mappingFibration N W) :
    (f ≫ evalSection (σ ≫ j) W).left = ((f ≫ precomp j W) ≫ evalSection σ W).left := by
  rw [comp_evalSection_left, comp_evalSection_left, uncurry_precomp_left]
  refine (congrArg (· ≫ (uncurry f).left) ?_).trans (Category.assoc _ _ _)
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc]
    erw [pullback.lift_fst]
    rw [pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc]
    erw [pullback.lift_snd]
    rw [pullback.lift_snd_assoc, Over.comp_left, Category.assoc]

end InfinityCat.mappingFibration

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X U₁ : Over (Spec (CommRingCat.of k))}

/-- The point over every algebra of a rational point. -/
def pointElements (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    CommAlgCat.{u} k ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements where
  obj R := ⟨R, Over.mkIdTerminal.from _ ≫ p⟩
  map {R S} f := CategoryOfElements.homMk ⟨R, _⟩ ⟨S, _⟩ f
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (Over.mkIdTerminal.hom_ext _ _)))
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The section of the de Rham prestack at a rational point. -/
def pointSection (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ (schemeDeRham X).obj :=
  Over.homMk
    (SSet.Subcomplex.lift
      (CartesianMonoidalCategory.lift
        (animatedAlgebras.reducedPiZero k ≫ nerveMap (pointElements p)) (𝟙 _))
      (by
        rintro n _ ⟨a, rfl⟩
        rfl))
    (by
      ext n a
      rfl)

/-- Functors into elements are equal when they agree on objects and over the base. -/
theorem elements_functor_ext {C : Type*} [Category C] {D : Type*} [Category D] {F : D ⥤ Type u}
    {G G' : C ⥤ F.Elements} (h : ∀ x, G.obj x = G'.obj x)
    (h' : G ⋙ CategoryOfElements.π F = G' ⋙ CategoryOfElements.π F) : G = G' :=
  CategoryTheory.Functor.ext h fun x y f ↦ (CategoryOfElements.π F).map_injective <| by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom h' f

/-- Maps to a de Rham prestack agree when their points do. -/
theorem hom_deRham_ext {Y : ClassicalPrestack k} {T : Over (animatedAlgebras k : SSet.{u + 1})}
    {σ τ : T ⟶ Y.deRham.obj}
    (h : σ.left ≫ (fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
      τ.left ≫ (fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
        fst _ _) : σ = τ :=
  Over.OverMorphism.ext ((cancel_mono (fibreProduct Y.pointsProjection
    (animatedAlgebras.reducedPiZero k)).ι).1 (CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans (((Over.w σ).trans (Over.w τ).symm).trans
        (Category.assoc _ _ _).symm))))

/-- The points of the image of a point of a de Rham prestack. -/
theorem deRhamMap_left_fst {Y Y' : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory) :
    (ClassicalPrestack.deRhamMap F).hom.left ≫
        (fibreProduct Y'.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
      (fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫
        ClassicalPrestack.pointsMap F :=
  rfl

/-- The points of the section of a rational point. -/
theorem pointSection_left_fst (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    (pointSection p).left ≫ (fibreProduct (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)).pointsProjection
          (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ =
      animatedAlgebras.reducedPiZero k ≫ nerveMap (pointElements p) :=
  rfl

/-- The elements of a rational point lie over their algebras. -/
theorem pointElements_comp_π (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    pointElements p ⋙ CategoryOfElements.π _ = 𝟭 _ :=
  rfl

/-- The section of a point of a chart is the section of its image. -/
theorem pointSection_comp (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U₁) (c : U₁ ⟶ X) :
    pointSection p ≫ chartDeRhamMap c = pointSection (p ≫ c) := by
  let α := (Scheme.schemePoints (CommRingCat.of k)).map c
  have key : pointElements p ⋙ CategoryOfElements.map α = pointElements (p ≫ c) :=
    elements_functor_ext (fun R ↦ congrArg (Sigma.mk R)
      (Category.assoc (Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op R))) p c))
      ((pointElements_comp_π p).trans (pointElements_comp_π (p ≫ c)).symm)
  refine hom_deRham_ext ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (deRhamMap_left_fst _)).trans (Eq.trans ?_ (pointSection_left_fst _).symm)))
  exact (congrArg (· ≫ ClassicalPrestack.pointsMap (ClassicalPrestack.ofFunctorMap α))
    (pointSection_left_fst p)).trans
      (congrArg (fun G ↦ animatedAlgebras.reducedPiZero k ≫ nerveMap G) key)

variable (Z : Prestack k)

/-- **A trivial local system is evaluated to the identity.** -/
theorem comp_evalSection_of_trivial (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
      (schemeDeRham X).obj) {τ : Z.obj ⟶ (localSystems X Z).obj}
    (hτ : (mappingFibration.uncurry τ).left = pullback.fst Z.obj.hom (schemeDeRham X).obj.hom) :
    τ ≫ mappingFibration.evalSection σ Z.obj = 𝟙 Z.obj := by
  refine Over.OverMorphism.ext ((mappingFibration.comp_evalSection_left σ τ).trans ?_)
  rw [hτ]
  exact pullback.lift_fst _ _ _

/-- **A family that is trivial on a chart is evaluated at a point of the chart to its
parameter.** -/
theorem areNaturallyEquivalentOver_evalSection_of_chart (c : U₁ ⟶ X)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U₁)
    {τ : Z.obj ⟶ (localSystems X Z).obj}
    (hτ : (mappingFibration.uncurry τ).left = pullback.fst Z.obj.hom (schemeDeRham X).obj.hom)
    {T : Over (animatedAlgebras k : SSet.{u + 1})} (q : T ⟶ Z.obj) (g : T ⟶ (localSystems X Z).obj)
    (h : AreNaturallyEquivalentOver (localSystems U₁ Z).obj.hom
      (g ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj).left
      (q ≫ τ ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj).left) :
    AreNaturallyEquivalentOver Z.obj.hom
      (g ≫ mappingFibration.evalSection (pointSection (p ≫ c)) Z.obj).left q.left := by
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left
    (pullback.lift (𝟙 _) (T.hom ≫ (pointSection p).left) (by
      rw [Category.id_comp, Category.assoc, Over.w (pointSection p)]
      exact (Category.comp_id _).symm))
    (areNaturallyEquivalentOver_uncurry_of_trivial c Z hτ q
      (g ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj) h)
  have e := (mappingFibration.comp_evalSection_precomp (chartDeRhamMap c) (pointSection p) g).trans
    (mappingFibration.comp_evalSection_left (pointSection p)
      (g ≫ mappingFibration.precomp (chartDeRhamMap c) Z.obj))
  have congr₂ : ∀ {F F' G G' : T.left ⟶ Z.obj.left}, F = F' → G = G' →
      AreNaturallyEquivalentOver Z.obj.hom F G → AreNaturallyEquivalentOver Z.obj.hom F' G' := by
    rintro F F' G G' rfl rfl h₀
    exact h₀
  rw [← pointSection_comp]
  exact congr₂ e.symm ((pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)) h'

end LanglandsStatement
