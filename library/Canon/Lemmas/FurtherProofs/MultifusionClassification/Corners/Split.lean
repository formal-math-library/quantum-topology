/-
Multifusion 2-categories with the projections to the simple summands of their units.
-/
import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Corner

/-!
# Multifusion 2-categories with split units

## Main definitions

* `FurtherProofs.MultifusionClassification.Framed.IsDecomposed`: linear Gray monoids with the
  projections to the simple summands of their units.
* `FurtherProofs.MultifusionClassification.Framed.IsSplit`: multifusion 2-categories with their
  centre and the projections to the simple summands of their units.
* `FurtherProofs.MultifusionClassification.IsPremultifusion`: linear Gray monoids with duals and
  adjoints that are finite semisimple up to direct sums and condensations.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} [Fintype ι] {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The endomorphisms of the identity of the unit are the projections to its simple summands. -/
structure Framed.IsDecomposed (X : Framed.{w, u} k ι E) : Prop where
  /-- The endomorphisms are idempotent. -/
  idempotent (i : ι) : X.frame i ≫ X.frame i = X.frame i
  /-- They are orthogonal. -/
  orthogonal {i j : ι} (h : i ≠ j) : X.frame i ≫ X.frame j = 0
  /-- Their sum is the identity. -/
  sum_eq : ∑ i, X.frame i = 𝟙 _
  /-- They are minimal. -/
  minimal (i : ι) (a : 𝟙 (X.toCentralCat.toGrayCat.unit 0) ⟶ 𝟙 _) :
    ∃ c : k, X.frame i ≫ a = c • X.frame i
  /-- They are not zero. -/
  ne_zero (i : ι) : X.frame i ≠ 0

/-- A multifusion 2-category with its centre and the projections to the simple summands of its
unit. -/
structure Framed.IsSplit (X : Framed.{w, u} k ι E) : Prop extends X.IsDecomposed where
  /-- It is multifusion. -/
  isMultifusion : X.toCentralCat.toGrayCat.IsMultifusion
  /-- The functor to the central endomorphisms is an equivalence. -/
  isEquivalence_lift : X.toCentralCat.central.lift.IsEquivalence

/-- A linear Gray monoid is *premultifusion* if it has duals and adjoints, its categories of
2-morphisms are finite semisimple and finitely many objects generate it. -/
structure IsPremultifusion (D : LinearGrayCat.{w, u} k (Fin 1)) : Prop where
  /-- The categories of 2-morphisms are finite semisimple. -/
  isFiniteSemisimple (x y : D.hom 0 0) : Linear.IsFiniteSemisimple k (x ⟶ y)
  /-- Every 1-morphism has adjoints. -/
  hasAdjoints {x y : D.hom 0 0} (f : x ⟶ y) : HasAdjoints f
  /-- Every object has duals. -/
  hasDuals : D.HasDuals
  /-- Finitely many objects generate. -/
  exists_generates : ∃ (n : ℕ) (a : Fin n → D.hom 0 0), (D.hom 0 0).Generates a

end FurtherProofs.MultifusionClassification
