/-
The diagram of genus zero of the three-sphere with analytic data.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Basic

/-!
# The zero-fold symmetric product

* `HeegaardFloer.SphereDiagram.subsingleton_symmetricProduct`: the zero-fold symmetric product has
  one point.
-/

open Set

noncomputable section

namespace HeegaardFloer

namespace SphereDiagram

/-- The zero-fold symmetric product has one point. -/
theorem subsingleton_symmetricProduct (S : Type*) [TopologicalSpace S] :
    Subsingleton (SymmetricProductSpace S 0) :=
  inferInstanceAs (Subsingleton (Sym S 0))

end SphereDiagram

end HeegaardFloer
