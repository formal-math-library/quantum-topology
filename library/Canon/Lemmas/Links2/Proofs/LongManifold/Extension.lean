import Canon.Lemmas.CobordismProgram.LongManifold.Extension
import Canon.Published2.LongManifold.Extension

/-!
# The long manifold of a morphism of the cobordism category

The proofs extend a morphism of the cobordism category by half-infinite cylinders at its two ends.
This is the official long manifold of the morphism, which has the two ends as its cuts.

## Main result

* `Published2.Links.LongManifold.graph_ofHom`
-/

open Bundle CategoryTheory CobordismProgram

namespace Published2.Links.LongManifold

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l : ℕ} {A B : CobObj F E d l}

/-- **Long manifolds of morphisms.**  For every morphism of the cobordism category, the extension by
cylinders in the proofs is the official long manifold of the morphism. -/
theorem graph_ofHom (f : A ⟶ B) :
    (LongManifold.ofHom f).graph = CobordismProgram.LongManifold.longGraph f := by
  cases f with
  | id => exact (CobordismProgram.LongManifold.longGraph_id A).symm
  | bordism => rfl

end Published2.Links.LongManifold
