import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ArrowWords
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.OneWayDiagram
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.OneWayExtension

/-!
# The free 1-morphism on a central multifusion category

The words of a central multifusion category `C : B₁ ↛ B₂` form a 1-morphism of the Morita
4-category, and `C` is equivalent to the category of its endomorphisms.

## Main definitions

* `FurtherNotions.MugerFibre.CentralMultifusion.freeArrow`: this 1-morphism.
* `FurtherNotions.MugerFibre.CentralMultifusion.toFreeArrow`: the equivalence with its endomorphisms.
-/

universe w u

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion HigherFusion.LinearTwoCat TensorCat
open ShortProofs.HigherFusion.WittVertices

noncomputable section

namespace FurtherNotions.MugerFibre

/-! ### Actions by words of one letter -/

/-- A monoidal functor to the Drinfeld centre is strict if the functor to the category is. -/
theorem isStrictFunctor_of_forget {D C : Type*} [Category D] [MonoidalCategory D] [Category C]
    [MonoidalCategory C] {K : D ⥤ DrinfeldCenter C} [K.Monoidal]
    (hK : IsStrictFunctor (K ⋙ DrinfeldCenter.forget C)) : IsStrictFunctor K := by
  obtain ⟨⟨p, hp⟩, hK⟩ := hK
  refine ⟨DrinfeldCenter.exists_eq_eqToHom _ p ((Category.id_comp _).symm.trans hp), fun a b => ?_⟩
  obtain ⟨q, hq⟩ := hK a b
  exact DrinfeldCenter.exists_eq_eqToHom _ q ((Category.id_comp _).symm.trans hq)

section

variable {k : Type w} [Field k] {B : Type u} [Category.{u} B] [MonoidalCategory B]
  [RightRigidCategory B] {E E' : LinearTwoCat.{w, u} k} {x : E} {z : E'}
  {J : B ⥤ DrinfeldCenter (x ⟶ x)} [J.Monoidal] {f : PositiveWord B ⥤ (z ⟶ z)} [f.Monoidal]
  {K : (z ⟶ z) ⥤ DrinfeldCenter (x ⟶ x)} [K.Monoidal]
  (h : f ⋙ K = (positive B).ι ⋙ centralWord J)

/-- If words act by their values, then the words of one letter act as the letters. -/
def singleActionIso : J ≅ (single B ⋙ f) ⋙ K :=
  (singleIso (F := toLoop J) (P := toLoop (f ⋙ K)) h).symm ≪≫ (Functor.associator _ _ _).symm

omit [f.Monoidal] [K.Monoidal] in
theorem singleActionIso_app (b : B) : ∃ p, (singleActionIso h).hom.app b = eqToHom p := by
  obtain ⟨p, hp⟩ := singleIso_inv_app (F := toLoop J) (P := toLoop (f ⋙ K)) h b
  exact ⟨p, (Category.comp_id _).trans hp⟩

variable (hf : IsStrictFunctor f) (hK : IsStrictFunctor (K ⋙ DrinfeldCenter.forget (x ⟶ x)))

include hf hK in
theorem isMonoidal_singleActionIso : NatTrans.IsMonoidal (singleActionIso h).hom := by
  have hP : IsStrictFunctor (f ⋙ K) := hf.comp (isStrictFunctor_of_forget hK)
  have := isMonoidal_singleIso (F := toLoop J) (P := toLoop (f ⋙ K)) h hP
  let θ : J ≅ single B ⋙ f ⋙ K := (singleIso (F := toLoop J) (P := toLoop (f ⋙ K)) h).symm
  have : NatTrans.IsMonoidal θ.hom := inferInstanceAs (NatTrans.IsMonoidal
    (singleIso (F := toLoop J) (P := toLoop (f ⋙ K)) h).inv)
  exact inferInstanceAs (NatTrans.IsMonoidal (θ.hom ≫ (Functor.associator _ _ _).inv))

/-- A functor to the centre is identified with the action by words of one letter. -/
def singleCentralIso : CentralIso J K (single B ⋙ f) (𝟭 (x ⟶ x)) :=
  have := isMonoidal_singleActionIso h hf hK
  CentralIso.ofNatIso (singleActionIso h)

theorem singleCentralIso_app (b : B) :
    ∃ p, (singleCentralIso h hf hK).iso.hom.app b = eqToHom p := by
  have := isMonoidal_singleActionIso h hf hK
  obtain ⟨p, hp⟩ := singleActionIso_app h b
  refine ⟨congrArg (DrinfeldCenter.forget (x ⟶ x)).obj p,
    (CentralIso.ofNatIso_app (singleActionIso h) b).trans ?_⟩
  rw [hp, eqToHom_map]

end

/-! ### The free 1-morphism -/

/-- The only object of the 2-category of words. -/
def wordPoint (k : Type w) [Field k] (C : Type u) [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C] : positiveTwoCat C k :=
  (⟨⟩ : PositiveDeloop C)

namespace CentralMultifusion

variable {k : Type 1} [Field k] (A : CentralMultifusion k)

/-- The 1-morphism whose endomorphisms are the words of `C`. -/
def point : A.words.hom 0 1 := A.arrow

/-- The free 1-morphism of the Morita 4-category on a central multifusion category. -/
def freeArrow : PointedArrow k where
  toGrayCat := A.words
  isMoritaDiagram := isMoritaDiagram_oneWay _ _ _ _
  point := A.point

/-! ### The braided categories -/

/-- The words of `B₁` as endomorphisms of the unit of the target. -/
def sourceWords : PositiveWord A.source.carrier ⥤ A.words.EndUnit 1 :=
  positiveToEnd (wordPoint k A.source.carrier)

instance : A.sourceWords.Monoidal :=
  (inferInstance : (positiveToEnd (wordPoint k A.source.carrier)).Monoidal)

theorem isStrictFunctor_sourceWords : IsStrictFunctor A.sourceWords :=
  isStrictFunctor_positiveToEnd (wordPoint k A.source.carrier)

instance : A.sourceWords.Braided where
  braided u v := by
    refine ((Category.id_comp _).trans ?_).trans (Category.comp_id _).symm
    exact (eq_of_heq ((A.words.grayMonoid 1).endUnitBraiding_inv (A.sourceWords.obj v)
      (A.sourceWords.obj u))).symm

instance : A.sourceWords.IsEquivalence :=
  (inferInstance : (𝟭 (PositiveWord A.source.carrier)).IsEquivalence)

instance : A.sourceWords.Additive :=
  (inferInstance : (𝟭 (PositiveWord A.source.carrier)).Additive)

instance : A.sourceWords.Linear k :=
  (inferInstance : (𝟭 (PositiveWord A.source.carrier)).Linear k)

/-- The words of `B₂` as endomorphisms of the unit of the source. -/
def targetWords : PositiveWord A.target.carrier ⥤ A.words.EndUnit 0 :=
  positiveToEnd (wordPoint k A.target.carrier)

instance : A.targetWords.Monoidal :=
  (inferInstance : (positiveToEnd (wordPoint k A.target.carrier)).Monoidal)

theorem isStrictFunctor_targetWords : IsStrictFunctor A.targetWords :=
  isStrictFunctor_positiveToEnd (wordPoint k A.target.carrier)

instance : A.targetWords.Braided where
  braided u v := by
    refine ((Category.id_comp _).trans ?_).trans (Category.comp_id _).symm
    exact (eq_of_heq ((A.words.grayMonoid 0).endUnitBraiding_inv (A.targetWords.obj v)
      (A.targetWords.obj u))).symm

instance : A.targetWords.IsEquivalence :=
  (inferInstance : (𝟭 (PositiveWord A.target.carrier)).IsEquivalence)

instance : A.targetWords.Additive :=
  (inferInstance : (𝟭 (PositiveWord A.target.carrier)).Additive)

instance : A.targetWords.Linear k :=
  (inferInstance : (𝟭 (PositiveWord A.target.carrier)).Linear k)

/-- The braided category `B₁` maps to the endomorphisms of a unit by words of one letter. -/
def toSource : A.source ⟶ ((endArrow k).obj A.freeArrow).source where
  functor := single A.source.carrier ⋙ A.sourceWords
  braided := (inferInstance : (single A.source.carrier ⋙ A.sourceWords).Braided)
  additive := (inferInstance : (single A.source.carrier ⋙ A.sourceWords).Additive)
  linear := (inferInstance : (single A.source.carrier ⋙ A.sourceWords).Linear k)
  isEquivalence := (inferInstance : (single A.source.carrier ⋙ A.sourceWords).IsEquivalence)

/-- The braided category `B₂` maps to the endomorphisms of a unit by words of one letter. -/
def toTarget : A.target ⟶ ((endArrow k).obj A.freeArrow).target where
  functor := single A.target.carrier ⋙ A.targetWords
  braided := (inferInstance : (single A.target.carrier ⋙ A.targetWords).Braided)
  additive := (inferInstance : (single A.target.carrier ⋙ A.targetWords).Additive)
  linear := (inferInstance : (single A.target.carrier ⋙ A.targetWords).Linear k)
  isEquivalence := (inferInstance : (single A.target.carrier ⋙ A.targetWords).IsEquivalence)

/-! ### The multifusion category -/

/-- The words of `C` as endomorphisms of the 1-morphism. -/
def pointWords : (A.arrow ⟶ A.arrow) ⥤ (A.point ⟶ A.point) :=
  𝟭 (A.arrow ⟶ A.arrow)

instance : A.pointWords.Monoidal := (inferInstance : (𝟭 (A.arrow ⟶ A.arrow)).Monoidal)

theorem isStrictFunctor_pointWords : IsStrictFunctor A.pointWords :=
  ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

instance : A.pointWords.Additive := (inferInstance : (𝟭 (A.arrow ⟶ A.arrow)).Additive)

instance : A.pointWords.Linear k := (inferInstance : (𝟭 (A.arrow ⟶ A.arrow)).Linear k)

instance : A.pointWords.IsEquivalence := (inferInstance : (𝟭 (A.arrow ⟶ A.arrow)).IsEquivalence)

/-- The action of `B₁` on the free 1-morphism, as a functor to the centre of the words. -/
def centralSource : A.words.EndUnit 1 ⥤ DrinfeldCenter (A.arrow ⟶ A.arrow) :=
  A.words.centralLeft A.point

instance : A.centralSource.Monoidal :=
  (inferInstance : (A.words.centralLeft A.point).Monoidal)

/-- The action of `B₂` on the free 1-morphism, as a functor to the centre of the words. -/
def centralTarget : A.words.EndUnit 0 ⥤ DrinfeldCenter (A.arrow ⟶ A.arrow) :=
  A.words.centralRight A.point

instance : A.centralTarget.Monoidal :=
  (inferInstance : (A.words.centralRight A.point).Monoidal)

/-- The action of `B₁` on the free 1-morphism. -/
def sourceIso : CentralIso A.ofSourceWord (A.words.centralLeft A.point)
    (single A.source.carrier ⋙ A.sourceWords) A.pointWords :=
  singleCentralIso (K := A.centralSource) rfl A.isStrictFunctor_sourceWords
    (isStrictFunctor_centralLeft (D := A.words) (y := A.point))

theorem sourceIso_app (b : A.source.carrier) : ∃ p, A.sourceIso.iso.hom.app b = eqToHom p :=
  singleCentralIso_app (K := A.centralSource) rfl A.isStrictFunctor_sourceWords
    (isStrictFunctor_centralLeft (D := A.words) (y := A.point)) b

/-- The objects of `B₂` as endomorphisms of the unit of the source. -/
def toTargetWords : RevBraided A.target.carrier ⥤ A.words.EndUnit 0 :=
  single A.target.carrier ⋙ A.targetWords

instance : A.toTargetWords.Monoidal :=
  (inferInstance : (single A.target.carrier ⋙ A.targetWords).Monoidal)

/-- The action of `B₂` on the free 1-morphism. -/
def targetIso : CentralIso A.ofTargetWord (A.words.centralRight A.point) A.toTargetWords
    A.pointWords :=
  singleCentralIso (J := A.fromTarget) (K := A.centralTarget) rfl A.isStrictFunctor_targetWords
    (isStrictFunctor_centralRight (D := A.words) (y := A.point))

theorem targetIso_app (b : A.target.carrier) : ∃ p, A.targetIso.iso.hom.app b = eqToHom p :=
  singleCentralIso_app (J := A.fromTarget) (K := A.centralTarget) rfl
    A.isStrictFunctor_targetWords (isStrictFunctor_centralRight (D := A.words) (y := A.point)) b

/-- A central multifusion category maps to the endomorphisms of its free 1-morphism by words of one
letter. -/
def toFreeArrow : A ⟶ (endArrow k).obj A.freeArrow where
  source := A.toSource
  target := A.toTarget
  functor := A.endEquivalence.functor ⋙ A.pointWords
  monoidal := (inferInstance : (A.endEquivalence.functor ⋙ A.pointWords).Monoidal)
  additive := (inferInstance : (A.endEquivalence.functor ⋙ A.pointWords).Additive)
  linear := (inferInstance : (A.endEquivalence.functor ⋙ A.pointWords).Linear k)
  isEquivalence := (inferInstance : (A.endEquivalence.functor ⋙ A.pointWords).IsEquivalence)
  ofSource := (A.ofSourceIso.comp A.sourceIso :)
  ofTarget := (A.ofTargetIso.comp A.targetIso :)

end CentralMultifusion

end FurtherNotions.MugerFibre
