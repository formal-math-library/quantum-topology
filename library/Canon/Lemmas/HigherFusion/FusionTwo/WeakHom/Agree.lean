import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Composite
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Homotopy

/-!
# Isomorphisms that correspond along a homotopy

A homotopy between strict functors of linear Gray monoids compares their values at an endomorphism
of the unit.  Isomorphisms from both values to the same endomorphism correspond to each other when they
are the two sides of a 2-morphism of squares.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion

open LinearGrayCat

variable {k : Type w} [Field k]

namespace LinearGrayCat

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {C D : LinearGrayCat.{w, u} k (Fin 1)}

/-- Isomorphisms from the two values of an endomorphism to the same endomorphism correspond to each
other along a monoidal transformation of strict functors. -/
def _root_.FurtherNotions.PathGray.Homotopy.Agree {Φ Ψ : C ⟶ D} (η : Homotopy Φ Ψ) {z : C.EndUnit 0}
    {z' : D.EndUnit 0} (a : (Functor.endMap Φ 0).obj z ≅ z')
    (b : (Functor.endMap Ψ 0).obj z ≅ z') : Prop :=
  ∃ ζ : η.unit 0 ≫ η.hom z ⟶ constHom z' ≫ η.unit 0,
    cell ζ.1.1 = cell a.hom ∧ cell ζ.1.2 = cell b.hom

end LinearGrayCat

end HigherFusion
