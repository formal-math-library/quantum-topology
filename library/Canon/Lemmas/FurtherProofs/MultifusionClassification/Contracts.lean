import Mathlib.CategoryTheory.IsConnected

/-!
# Categories that are contractible by natural transformations

## Main definitions

* `FurtherProofs.MultifusionClassification.Contracts`: categories that are contractible by natural
  transformations.
-/

open CategoryTheory

namespace FurtherProofs.MultifusionClassification

/-- A category is contractible by natural transformations if a zigzag of natural transformations
connects its identity functor with a constant functor. -/
def Contracts (R : Type*) [Category R] : Prop :=
  ∃ r : R, Zigzag (𝟭 R) ((Functor.const R).obj r)

end FurtherProofs.MultifusionClassification
