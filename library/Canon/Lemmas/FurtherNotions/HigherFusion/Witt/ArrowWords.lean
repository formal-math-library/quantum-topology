import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralAlong
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Letters
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.OneWay

/-!
# The words of a central multifusion category

The linear Gray category on the words of a central multifusion category `C : B₁ ↛ B₂`. Among the
letters of the words of `C` are the objects of `B₁` and `B₂`, so an object of `B₁` or `B₂` acts by
the word of one letter, and a strict functor can send this word to any object isomorphic to its
value.

## Main definition

* `FurtherNotions.MugerFibre.CentralMultifusion.words`: this linear Gray category.
-/

universe w u

open CategoryTheory MonoidalCategory TensorCat HigherFusion
open ShortProofs.HigherFusion.WittVertices Functor.LaxMonoidal

noncomputable section

namespace FurtherNotions.MugerFibre

section Loop

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C] (x : positiveTwoCat C k)

/-- The positive words as endomorphisms of the only object. -/
def positiveToEnd : PositiveWord C ⥤ (x ⟶ x) := 𝟭 (PositiveWord C)

instance : (positiveToEnd x).Monoidal :=
  CategoryTheory.Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun u v w => by
        exact (by simp : 𝟙 (u ⊗ v) ▷ w ≫ 𝟙 ((u ⊗ v) ⊗ w) ≫ (α_ u v w).hom =
          (α_ u v w).hom ≫ u ◁ 𝟙 (v ⊗ w) ≫ 𝟙 (u ⊗ (v ⊗ w)))
      left_unitality := fun u => by
        exact (by simp : (λ_ u).hom = 𝟙 (𝟙_ _) ▷ u ≫ 𝟙 (𝟙_ _ ⊗ u) ≫ (λ_ u).hom)
      right_unitality := fun u => by
        exact (by simp : (ρ_ u).hom = u ◁ 𝟙 (𝟙_ _) ≫ 𝟙 (u ⊗ 𝟙_ _) ≫ (ρ_ u).hom) }

instance : (positiveToEnd x).IsEquivalence := inferInstanceAs (𝟭 (PositiveWord C)).IsEquivalence

instance : (positiveToEnd x).Additive := inferInstanceAs (𝟭 (PositiveWord C)).Additive

instance : (positiveToEnd x).Linear k := inferInstanceAs ((𝟭 (PositiveWord C)).Linear k)

/-- The inclusion of the positive words is strict. -/
theorem isStrictFunctor_positiveToEnd : IsStrictFunctor (positiveToEnd x) :=
  ⟨⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

end Loop

namespace CentralMultifusion

variable {k : Type 1} [Field k] (X : CentralMultifusion k)

/-- The objects of `C` that the objects of `B₁` and `B₂` stand for. -/
def value : X.source.carrier ⊕ X.target.carrier → X.carrier :=
  Sum.elim (X.ofSource ⋙ DrinfeldCenter.forget X.carrier).obj
    (X.ofTarget ⋙ DrinfeldCenter.forget X.carrier).obj

/-- The category `C` with the objects of `B₁` and `B₂` as further objects. -/
abbrev Letters : Type 1 := MugerFibre.Letters X.value

instance : RightRigidCategory X.Letters :=
  (IsMultitensor.rigid (k := k) (C := X.Letters)).some.toRightRigidCategory

/-- The only 1-morphism. -/
def arrow : positiveTwoCat X.Letters k := (⟨⟩ : PositiveDeloop X.Letters)

/-- The objects of `C` as words of one letter. -/
def toEnd : X.carrier ⥤ (X.arrow ⟶ X.arrow) :=
  (letters X.value).functor ⋙ single X.Letters ⋙ positiveToEnd X.arrow

instance : X.toEnd.IsEquivalence := by
  unfold toEnd
  infer_instance

instance : X.toEnd.Monoidal := by
  unfold toEnd
  infer_instance

instance : X.toEnd.Additive := by
  unfold toEnd
  infer_instance

instance : X.toEnd.Linear k := by
  unfold toEnd
  infer_instance

/-- The objects of `C` as words of one letter, an equivalence. -/
abbrev endEquivalence : X.carrier ≌ (X.arrow ⟶ X.arrow) := X.toEnd.asEquivalence

instance : X.endEquivalence.functor.Monoidal := inferInstanceAs X.toEnd.Monoidal

instance : X.endEquivalence.functor.Additive := inferInstanceAs X.toEnd.Additive

instance : X.endEquivalence.functor.Linear k := inferInstanceAs (X.toEnd.Linear k)

/-- The word of one letter. -/
def letter (c : X.Letters) : X.arrow ⟶ X.arrow :=
  (single X.Letters ⋙ positiveToEnd X.arrow).obj c

/-- The action of `B₁` on words, an object acting by the word of one letter. -/
def ofSourceWord : X.source.carrier ⥤ DrinfeldCenter (X.arrow ⟶ X.arrow) :=
  centralAlong X.ofSource X.endEquivalence (obj := fun b => X.letter (Sum.inr (Sum.inl b)))
    fun b => (single X.Letters ⋙ positiveToEnd X.arrow).mapIso (letterIso X.value (Sum.inl b))

/-- The action of `B₂` on words, an object acting by the word of one letter. -/
def ofTargetWord : RevBraided X.target.carrier ⥤ DrinfeldCenter (X.arrow ⟶ X.arrow) :=
  centralAlong X.ofTarget X.endEquivalence (obj := fun b => X.letter (Sum.inr (Sum.inr b)))
    fun b => (single X.Letters ⋙ positiveToEnd X.arrow).mapIso (letterIso X.value (Sum.inr b))

instance : X.ofSourceWord.Braided := centralAlongBraided _ _ _

instance : X.ofTargetWord.Braided := centralAlongBraided _ _ _

/-- The action of `B₁` on words is linear. -/
theorem linear_ofSourceWord : (X.ofSourceWord ⋙ DrinfeldCenter.forget _).Additive ∧
    (X.ofSourceWord ⋙ DrinfeldCenter.forget _).Linear k :=
  have := X.linear_ofSource.1
  have := X.linear_ofSource.2
  linear_centralAlong X.ofSource X.endEquivalence _

/-- The action of `B₂` on words is linear. -/
theorem linear_ofTargetWord : (X.ofTargetWord ⋙ DrinfeldCenter.forget _).Additive ∧
    (X.ofTargetWord ⋙ DrinfeldCenter.forget _).Linear k :=
  have := X.linear_ofTarget.1
  have := X.linear_ofTarget.2
  linear_centralAlong X.ofTarget X.endEquivalence _

/-- The action of `B₁` on words is its action on `C`. -/
def ofSourceIso : CentralIso X.ofSource X.ofSourceWord (𝟭 _) X.endEquivalence.functor :=
  centralAlongCentralIso _ _ _

/-- The action of `B₂` on words is its action on `C`. -/
def ofTargetIso : CentralIso X.ofTarget X.ofTargetWord (𝟭 _) X.endEquivalence.functor :=
  centralAlongCentralIso _ _ _

/-- The action of `B₂` on words, from `B₂` itself. -/
def fromTarget : X.target.carrier ⥤ DrinfeldCenter (X.arrow ⟶ X.arrow) := X.ofTargetWord

instance : X.fromTarget.Monoidal := inferInstanceAs X.ofTargetWord.Monoidal

instance : (X.ofSourceWord ⋙ DrinfeldCenter.forget _).Additive := X.linear_ofSourceWord.1

instance : (X.ofSourceWord ⋙ DrinfeldCenter.forget _).Linear k := X.linear_ofSourceWord.2

instance : (X.fromTarget ⋙ DrinfeldCenter.forget _).Additive := X.linear_ofTargetWord.1

instance : (X.fromTarget ⋙ DrinfeldCenter.forget _).Linear k := X.linear_ofTargetWord.2

/-- The action of `B₂` on words reverses the braiding. -/
theorem μ_fromTarget (a b : X.target.carrier) :
    μ X.fromTarget a b ≫ X.fromTarget.map (β_ b a).inv =
      (β_ (X.fromTarget.obj a) (X.fromTarget.obj b)).hom ≫ μ X.fromTarget b a :=
  Functor.LaxBraided.braided (F := X.ofTargetWord) a b

/-- The images of `B₁` and `B₂` centralise each other. -/
theorem centralize_words (a : X.source.carrier) (b : X.target.carrier) :
    Centralize (X.ofSourceWord.obj a) (X.fromTarget.obj b) :=
  centralize_centralAlong _ _ _ _ (X.centralize a b)

/-- The linear Gray category whose 2-morphisms are the words of `C` and of the objects of `B₁` and
`B₂`. -/
def words : LinearGrayCat.{1, 1} k (Fin 2) :=
  oneWay X.fromTarget X.ofSourceWord X.μ_fromTarget X.centralize_words

end CentralMultifusion

end FurtherNotions.MugerFibre
