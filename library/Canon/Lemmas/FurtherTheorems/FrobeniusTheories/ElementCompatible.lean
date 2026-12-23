/-
The 1-morphism of the bicategory of separable symmetric Frobenius algebras given by a compatible
Morita context.
-/
import Canon.Morita.Frob

/-!
# Compatible Morita contexts as 1-morphisms

* `FurtherTheorems.FrobeniusTheories.homOfContext`: the 1-morphism of `Morita.Frob` given by a context
  that is compatible with the two symmetric Frobenius algebras.
-/

universe u

open CategoryTheory Morita FurtherTheorems.SeparableFrobenius

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k]

/-- The 1-morphism of `Morita.Frob` given by a Morita context that is compatible with the two
symmetric Frobenius algebras. -/
def homOfContext {X Y : Morita.Frob k} (f : Context X.A Y.A)
    (h : IsFrobeniusCompatible f X.e X.form Y.e Y.form) : X ⟶ Y :=
  Morita.Frob.Hom.mk f h

@[simp] theorem homOfContext_f {X Y : Morita.Frob k} (f : Context X.A Y.A)
    (h : IsFrobeniusCompatible f X.e X.form Y.e Y.form) : (homOfContext f h).f = f :=
  rfl

end FurtherTheorems.FrobeniusTheories
