/-
The functor from a braided category to the central endomorphisms is braided and linear.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.MonoidalLift

/-!
# Central functors are braided and linear

A central functor from a braided category to a linear Gray category is a functor to the central
endomorphisms, which is braided and linear since its components are.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

namespace CentralFunctor

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} (J : D.CentralFunctor E)

/-- The functor to central endomorphisms is braided. -/
instance liftBraided : J.lift.Braided where
  braided e e' := CentralEnd.hom_ext fun i => Functor.LaxBraided.braided (F := J.fn i) e e'

/-- The functor to central endomorphisms is additive. -/
instance additive_lift : J.lift.Additive where
  map_add := CentralEnd.hom_ext fun i => (J.linear i).1.map_add

/-- The functor to central endomorphisms is linear. -/
instance linear_lift : J.lift.Linear k where
  map_smul f a := CentralEnd.hom_ext fun i => (J.linear i).2.map_smul f a

end CentralFunctor

end FurtherProofs.MultifusionClassification
