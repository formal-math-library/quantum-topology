/-
Families of surfaces with open and closed boundaries as morphisms in the category of chains.
-/
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedChains

/-!
# Families of surfaces as morphisms

## Main definitions

* `FurtherNotions.OpenClosedModuli.OpenClosedChains.surface`: the chain of a family, as a morphism.
-/

open CategoryTheory StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenClosedChains

variable {L K : Type u} [Field K] [CharZero K] {d e : ℤ} {n : ℕ} {X Y : OpenClosedChains K d L}

/-- A family of surfaces over a simplex with a section of the determinant lines, as a morphism. -/
def surface (x : TwistedSimplex (det K d X.boundary Y.boundary) n e) : X ⟶ Y :=
  surfaceChain (E := det K d X.boundary Y.boundary) x

end FurtherNotions.OpenClosedModuli.OpenClosedChains

end
