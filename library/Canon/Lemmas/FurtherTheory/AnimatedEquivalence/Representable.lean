import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.RepresentableStage
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.UniversalComposite
import Canon.Lemmas.InfinityCat.CocontinuousPrecomposition
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Representable functors to spaces corepresent evaluation

The Yoneda lemma for functors from a category to the infinity-category of spaces that a strict
functor to Kan complexes represents.  Restriction to the category is a right adjoint on functors
out of the category with a further object below `a`, and the extension of the strict functor by the
point is initial over its value there.

## Main results

* `AnimatedEquivalence.isUniversalArrow_valueAt`: the Yoneda lemma.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat InfinityCat.SectionKan
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

/-- The value at `k` of the transformation that a homotopy `h` induces, at the vertex of `g`. -/
theorem lift_const_precompTransformation_evalAt {X Y Z W : SSet.{u}} (h : X ⊗ W ⟶ Y) (g : Y ⟶ Z)
    (k : X _⦋0⦌) :
    lift (SSet.const (SSet.diagramVertex g)) (𝟙 W) ≫ precompTransformation Z h ≫ SSet.evalAt Z k =
      lift (SSet.const k) (𝟙 W) ≫ h ≫ g := by
  have hg : lift (𝟙 Y) (SSet.const (SSet.diagramVertex g)) ≫ (ihom.ev Y).app Z = g := by
    have e := SSet.homOfVertex_app (𝟙 ((ihom Y).obj Z)) (SSet.diagramVertex g)
    rw [MonoidalClosed.uncurry_id_eq_ev] at e
    exact e.symm.trans (SSet.homOfVertex_diagramVertex_eq g)
  rw [precompTransformation, SSet.curry_comp_evalAt]
  conv_rhs => rw [← hg]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev Y).app Z) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [shuffle]
  · simp [shuffle]

variable {J : Type (u + 1)} [SmallCategory J] (a : J)

/-- The category `J` is reflective in the one with a further object below `a`. -/
def belowAdjunction : Adjunction
    (nerveQCatMap (Stage.proj (fun b : J => b = a) (identityArrows J)))
    (nerveQCatMap (Stage.top (fun b : J => b = a) (identityArrows J))) where
  unit := HigherCat.nerveHomotopyMap (Stage.toTop _ _)
  counit := fst _ _
  ι₀_unit := HigherCat.nerveHomotopyMap_ι₀ _
  ι₁_unit := HigherCat.nerveHomotopyMap_ι₁ _
  ι₀_counit := rfl
  ι₁_counit := rfl
  left_triangle := ⟨fst _ _ ≫ nerveMap (Stage.proj _ _),
    (Stage.toTop_comp_proj _ _).symm, rfl, rfl⟩
  right_triangle := ⟨fst _ _ ≫ nerveMap (Stage.top _ _), (Stage.top_toTop _ _).symm, rfl, rfl⟩

/-- The unit at the further object. -/
theorem yonedaEquiv_lift_toTop :
    SSet.yonedaEquiv (lift (SSet.const (further a)) (𝟙 Δ[1]) ≫
      HigherCat.nerveHomotopyMap (Stage.toTop (fun b : J => b = a) (identityArrows J))) =
      ComposableArrows.mk₁ ((Stage.toTop (fun b : J => b = a) (identityArrows J)).app
        ⟨a, 0, fun _ => rfl⟩) := by
  let s : BelowObject a := ⟨a, 0, fun _ => rfl⟩
  let α := Stage.toTop (fun b : J => b = a) (identityArrows J)
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (HigherCat.natTransCylinder α).map (X := ((0 : Fin 2), s)) (Y := ((1 : Fin 2), s))
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 s) = 𝟙 _ ≫ α.app s ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  simp [HigherCat.natTransCylinder]

variable {a} (G : J ⥤ KanComplexes.{u}) {pt : KanComplexes.{u}} (x : pt ⟶ G.obj a)
  [∀ b, Nonempty (a ⟶ b)] [∀ c, Unique (pt.obj.obj c)]
  [SSet.Quasicategory (SimplicialNerve KanComplexes.{u})]

open CoherentNerve (nerveToCoherent vertexOf ofNerve)

/-- Evaluation of functors to spaces at an object. -/
abbrev valueAt (a : J) :
    (ihom (nerve J)).obj (SimplicialNerve KanComplexes.{u}) ⟶ SimplicialNerve KanComplexes.{u} :=
  SSet.evalAt (SimplicialNerve KanComplexes.{u}) (ComposableArrows.mk₀ a)

/-- **The Yoneda lemma for strict functors to spaces.**  A functor with a point that gives every
simplex of its values exactly once corepresents evaluation. -/
theorem isUniversalArrow_valueAt
    (hx : ∀ b c, Function.Bijective fun f : a ⟶ b => (x ≫ G.map f).hom.app c default)
    (e : SSet.Edge (vertexOf pt) ((valueAt a).app _ (SSet.diagramVertex (nerveToCoherent G))))
    (he : e.edge = (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ x)) :
    IsUniversalArrow (valueAt a) e := by
  let Z : SSet.QCat.{u + 1} := ⟨SimplicialNerve KanComplexes.{u}, inferInstance⟩
  let m : ((ihom (nerve (BelowObject a))).obj (SimplicialNerve KanComplexes.{u})) _⦋0⦌ :=
    SSet.diagramVertex (nerveToCoherent (belowFunctor G x))
  obtain ⟨-, -, hu⟩ := ((belowAdjunction a).precompFunctors Z).isUnitTransformation
  obtain ⟨η, hη, hηu⟩ := hu m
  have key : ∀ {D M S : SSet.{u + 1}} [SSet.Quasicategory D] [SSet.Quasicategory M]
      [SSet.Quasicategory S] {P : D ⟶ M} {q : M ⟶ S} {U : D ⟶ S} (_ : P ≫ q = U) {m : M _⦋0⦌}
      (_ : IsInitialOver q m) {d d' : D _⦋0⦌} {η : SSet.Edge m (P.app _ d)}
      (_ : IsUniversalArrow P η) {c : S _⦋0⦌} (_ : q.app _ m = c) (_ : d = d')
      (e : SSet.Edge c (U.app _ d')) (_ : e.edge = q.app _ η.edge), IsUniversalArrow U e := by
    rintro D M S _ _ _ P q _ rfl m hm d _ η hη _ rfl rfl e he
    exact hη.map_of_isInitialOver hm e he
  refine key (SSet.pre_app_comp_evalAt _ _ _) (isInitialOver_belowFunctor G x hx) hηu ?_ ?_ e ?_
  · exact (SSet.evalAt_app_diagramVertex _ _).trans (CoherentNerve.eq_vertexOf_obj _)
  · exact SSet.pre_app_diagramVertex _ _
  · refine he.trans (Eq.trans ?_ (congrArg ((SSet.evalAt _ (further a)).app (op ⦋1⦌)) hη).symm)
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (lift_const_precompTransformation_evalAt _ _ _))).symm
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
    refine Eq.trans ?_ (congrArg ((nerveToCoherent (belowFunctor G x)).app (op ⦋1⦌))
      (yonedaEquiv_lift_toTop a)).symm
    refine congrArg CoherentNerve.ofOrderFunctor (congrArg (CoherentNerve.down.{u} 1 ⋙ ·) ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change x = x ≫ G.map (𝟙 a ≫ 𝟙 a)
    rw [Category.comp_id, G.map_id, Category.comp_id]

end FurtherTheory.AnimatedEquivalence
