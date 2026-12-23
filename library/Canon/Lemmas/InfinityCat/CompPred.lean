import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra

/-!
# Composite monotone predicates on boxes

The predicates on the morphisms from the corolla to an object `I` of `Δⁿ`, the boxes of `I`,
that are monotone for the inclusion of boxes and composite: such a predicate holds at a box only
if it holds at a cell of the middle object of some factorisation of the box into an active and a
cellular morphism.  These are the predicates of the composite algebras of shape `I` in the truth
values with `n` compatible tensor products, all of them the disjunction.

## Main definitions

* `PropFam.CompPred`: the partially ordered set of composite monotone predicates on the boxes
  of `I`, ordered by implication.
-/

universe u

open CategoryTheory Simplicial

namespace InfinityCat

namespace PropFam

/-- The composite monotone predicates on the boxes of `I`: the predicates on the morphisms from
the corolla to `I` that are monotone for the inclusion of boxes and hold at a box only if they
hold at a cell of the middle object of some factorisation of the box into an active and a
cellular morphism. -/
def CompPred (n : ℕ) (I : Fin n → SimplexCategory) : Type :=
  {P : (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop //
    (∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ → P ξ') ∧
      ∀ ξ, P ξ → ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
        P (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell)}

namespace CompPred

variable {n : ℕ} {I : Fin n → SimplexCategory}

/-- Composite monotone predicates are ordered by implication. -/
instance partialOrder : PartialOrder (CompPred.{u} n I) :=
  Subtype.partialOrder _

theorem le_def {P Q : CompPred.{u} n I} : P ≤ Q ↔ ∀ ξ, P.1 ξ → Q.1 ξ := Iff.rfl

@[ext]
theorem ext {P Q : CompPred.{u} n I} (h : ∀ ξ, P.1 ξ ↔ Q.1 ξ) : P = Q :=
  Subtype.ext (funext fun ξ => propext (h ξ))

/-- A composite monotone predicate is monotone for the inclusion of boxes. -/
theorem mono (P : CompPred.{u} n I) {ξ ξ' : DeltaN.corolla.{u} n ⟶ DeltaN.of I}
    (h : DeltaN.BoxLE ξ ξ') (hξ : P.1 ξ) : P.1 ξ' :=
  P.2.1 ξ ξ' h hξ

/-- A composite monotone predicate that holds at a box holds at a cell of the middle object of
some factorisation of the box into an active and a cellular morphism. -/
theorem exists_actCell (P : CompPred.{u} n I) {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I}
    (hξ : P.1 ξ) : ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
      P.1 (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell) :=
  P.2.2 ξ hξ

end CompPred

end PropFam

end InfinityCat
