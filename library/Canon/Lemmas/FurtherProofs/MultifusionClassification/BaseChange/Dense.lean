/-
Dense embeddings of linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Along
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Composite
import Canon.Lemmas.CategoryTheory.Idempotents.EssImage

/-!
# Dense embeddings of linear Gray categories

A strict functor is a dense embedding if it is bijective on 2-morphisms and all 1-morphisms between
values and all objects are retracts of values.  An example is the embedding into a completion.  A
base change followed by a dense embedding is a base change, and a dense embedding is a weak
equivalence if the idempotents of the source split.

## Main definitions

* `FurtherProofs.MultifusionClassification.IsDenseEmbedding`: dense embeddings.

## Main results

* `FurtherProofs.MultifusionClassification.IsDenseEmbedding.isWeakEquivalence`: a dense embedding
  of a linear Gray category in which idempotents split is a weak equivalence.
* `FurtherProofs.MultifusionClassification.IsBaseChange.comp_isDenseEmbedding`: a base change
  followed by a dense embedding is a base change.
* `FurtherProofs.MultifusionClassification.IsBaseChange.isDenseEmbedding`: a base change along an
  equivalence is a dense embedding if all objects are retracts of values.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion Bicategory

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type}

/-- A strict functor is a *dense embedding* if it is bijective on 2-morphisms and all 1-morphisms
between values and all objects are retracts of values. -/
structure IsDenseEmbedding {D D' : LinearGrayCat.{w, u} k ι} (Φ : LinearGrayCat.Functor D D') :
    Prop where
  /-- It is injective on 2-morphisms. -/
  faithful {i j : ι} (x y : D.hom i j) : ((Φ.fn i j).map x y).Faithful
  /-- It is surjective on 2-morphisms. -/
  full {i j : ι} (x y : D.hom i j) : ((Φ.fn i j).map x y).Full
  /-- The 1-morphisms between values are retracts of values. -/
  exists_retract {i j : ι} {x y : D.hom i j} (h : Φ.obj i j x ⟶ Φ.obj i j y) :
    ∃ f : x ⟶ y, Nonempty (Retract h (((Φ.fn i j).map x y).obj f))
  /-- The objects are retracts of values. -/
  exists_retract_id {i j : ι} (y : D'.hom i j) : ∃ (x : D.hom i j) (l : y ⟶ Φ.obj i j x)
    (r : (Φ.obj i j x : D'.hom i j) ⟶ y), Nonempty (Retract (𝟙 y) (l ≫ r))

namespace IsDenseEmbedding

variable {D D' : LinearGrayCat.{w, u} k ι} {Φ : LinearGrayCat.Functor D D'}
  (hΦ : IsDenseEmbedding Φ)

include hΦ

/-- The values generate. -/
theorem generates (i j : ι) : (D'.hom i j).Generates (Φ.obj i j) := fun y => by
  obtain ⟨x, l, r, ⟨h⟩⟩ := hΦ.exists_retract_id y
  exact ⟨1, fun _ => x, fun _ => l, fun _ => r, fun _ => h.i, fun _ => h.r,
    (Fin.sum_univ_one _).trans h.retract⟩

/-- **A dense embedding of a linear Gray category in which idempotents split is a weak
equivalence.** -/
theorem isWeakEquivalence (hD : ∀ (i j : ι) (x y : D.hom i j), IsIdempotentComplete (x ⟶ y)) :
    LinearGrayCat.Functor.IsWeakEquivalence Φ where
  isEquivalence i j x y :=
    have := hD i j x y
    have := hΦ.faithful x y
    have := hΦ.full x y
    { essSurj := ⟨fun h => by
        obtain ⟨f, ⟨r⟩⟩ := hΦ.exists_retract h
        exact ((Φ.fn i j).map x y).essImage_of_retract r⟩ }
  generates := hΦ.generates

/-- Dense embeddings compose. -/
theorem comp {D'' : LinearGrayCat.{w, u} k ι} {Ψ : LinearGrayCat.Functor D' D''}
    (hΨ : IsDenseEmbedding Ψ) : IsDenseEmbedding (Φ.comp Ψ) where
  faithful {i j} x y :=
    have := hΦ.faithful x y
    have := hΨ.faithful (Φ.obj i j x) (Φ.obj i j y)
    inferInstanceAs ((Φ.fn i j).map x y ⋙ (Ψ.fn i j).map _ _).Faithful
  full {i j} x y :=
    have := hΦ.full x y
    have := hΨ.full (Φ.obj i j x) (Φ.obj i j y)
    inferInstanceAs ((Φ.fn i j).map x y ⋙ (Ψ.fn i j).map _ _).Full
  exists_retract {i j _ _} h := by
    obtain ⟨g, ⟨r⟩⟩ := hΨ.exists_retract h
    obtain ⟨f, ⟨r'⟩⟩ := hΦ.exists_retract g
    exact ⟨f, ⟨r.trans (r'.map ((Ψ.fn i j).map _ _))⟩⟩
  exists_retract_id {i j} z := by
    obtain ⟨y, l, r, ⟨h⟩⟩ := hΨ.exists_retract_id z
    obtain ⟨x, l', r', ⟨h'⟩⟩ := hΦ.exists_retract_id y
    have e := (h'.map ((Ψ.fn i j).map y y)).map (precomp _ l ⋙ postcomp _ r)
    refine ⟨x, l ≫ ((Ψ.fn i j).map _ _).obj l', ((Ψ.fn i j).map _ _).obj r' ≫ r,
      ⟨h.trans ((Retract.ofIso ?_).trans (e.trans (Retract.ofIso ?_)))⟩⟩
    · exact whiskerRightIso ((ρ_ l).symm ≪≫
        whiskerLeftIso l (eqToIso ((Ψ.fn i j).map_id y).symm)) r
    · exact whiskerRightIso (whiskerLeftIso l (eqToIso ((Ψ.fn i j).map_comp l' r')) ≪≫
        (α_ _ _ _).symm) r ≪≫ α_ _ _ _

end IsDenseEmbedding

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] [Linear k E']
  [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear k]
  {X : CentralCat.{w, u} k ι E} {Y Z : CentralCat.{w, u} k ι E'}

/-- **A base change followed by a dense embedding is a base change.** -/
theorem IsBaseChange.comp_isDenseEmbedding {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ)
    {Ψ : Y ⟶ Z} (hΨ : IsDenseEmbedding Ψ.functor) :
    IsBaseChange (t := t) (Y := Z) (Φ ≫ restrictHom t Ψ) where
  bijective {i j x y} f g {a s} ε hε := by
    have := hΨ.faithful (Φ.functor.obj i j x) (Φ.functor.obj i j y)
    have := hΨ.full (Φ.functor.obj i j x) (Φ.functor.obj i j y)
    refine (funext (coefficientMap_comp Φ Ψ ε) : _ = _) ▸ ?_
    exact (multipleIso Ψ (((Φ.functor.fn i j).map x y).obj g) s).homToEquiv.bijective.comp
      (((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        ((Ψ.functor.fn i j).map _ _)).map_bijective _ _).comp (hΦ.bijective f g ε hε))
  exists_retract {i j x y} h := by
    obtain ⟨g, ⟨r⟩⟩ := hΨ.exists_retract h
    obtain ⟨f, s, ⟨r'⟩⟩ := hΦ.exists_retract g
    exact ⟨f, s, ⟨(r.trans (r'.map ((Ψ.functor.fn i j).map _ _))).trans
      (Retract.ofIso (multipleIso Ψ _ s))⟩⟩
  generates i j := (hΨ.generates i j).trans fun z => (hΦ.generates i j z).map (Ψ.functor.fn i j)

/-- A base change along an equivalence is a dense embedding if all objects are retracts of
values. -/
theorem IsBaseChange.isDenseEmbedding [t.IsEquivalence] {Φ : X ⟶ restricted t Y}
    (hΦ : IsBaseChange Φ) (h : ∀ {i j} (y : Y.toGrayCat.hom i j), ∃ (x : X.toGrayCat.hom i j)
      (l : y ⟶ Φ.functor.obj i j x) (r : (Φ.functor.obj i j x : Y.toGrayCat.hom i j) ⟶ y),
        Nonempty (Retract (𝟙 y) (l ≫ r))) :
    IsDenseEmbedding Φ.functor where
  faithful _ _ := ⟨fun {f g} _ _ h => (hΦ.map_bijective f g).injective h⟩
  full _ _ := ⟨fun {f g} => (hΦ.map_bijective f g).surjective⟩
  exists_retract := hΦ.exists_retract_value
  exists_retract_id := h

end FurtherProofs.MultifusionClassification
