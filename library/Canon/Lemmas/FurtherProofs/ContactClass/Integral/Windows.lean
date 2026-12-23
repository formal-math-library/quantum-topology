/-
The generators of a vertex with points in given sets, as a family.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Relation

/-!
# The family of windows

Sets in a based manifold single out generators at every vertex: those with a point in each of the
sets.  Fewer sets single out more generators.

## Main definitions

* `FurtherProofs.ContactClass.windows W n`: the generators at `n`, for all subfamilies of `W`.
-/

open FloerAnalysis HeegaardFloer OrderDual

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {κ : Type*}

/-- The generators of the structure at the vertex `n` with a point in each of the sets `W j`, for
the `j` in a given set. -/
def windows (W : κ → Set X.carrier) (n : FloerVertex X f s) (J : (Set κ)ᵒᵈ) :
    Set (n.diagram.spinGenerators s) :=
  {x | x.1 ∈ meeting n.diagram fun j : (ofDual J : Set κ) => W j}

theorem monotone_windows (W : κ → Set X.carrier) (n : FloerVertex X f s) : Monotone (windows W n) :=
  fun _ _ h _ hx j => hx ⟨j, h j.2⟩

end FurtherProofs.ContactClass
