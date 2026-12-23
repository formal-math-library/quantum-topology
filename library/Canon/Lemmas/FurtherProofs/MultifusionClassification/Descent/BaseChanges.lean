import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cone

/-!
# Linear Gray monoids with base changes along all super fibre functors

## Main definitions

* `FurtherProofs.MultifusionClassification.HasBaseChanges X`: a linear Gray monoid over `E` has
  base changes to multifusion 2-categories with centre `sVect`.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E]

/-- A linear Gray monoid over `E` has a base change along every super fibre functor, and it is a
multifusion 2-category with centre `sVect`. -/
def HasBaseChanges (X : CentralCat.{u, u} k (Fin 1) E) : Prop :=
  ∀ t : SuperFiberFunctor k E, ∃ (Y : SuperMultifusion k)
    (Φ : X ⟶ restricted t.functor Y.toCentralCat),
    IsBaseChange (t := t.functor) (Y := Y.toCentralCat) Φ

end FurtherProofs.MultifusionClassification
