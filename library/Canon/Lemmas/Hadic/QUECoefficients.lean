/-
The coefficients of the structure maps of a quantized universal enveloping algebra.
-/
import Canon.Lemmas.Hadic.Coordinates

/-!
# Quantized universal enveloping algebras and their coefficients

A quantized universal enveloping algebra is a topological Hopf algebra `A` over `k⟦X⟧`, `h = X`.
Identify it as a module with `U(g)⟦h⟧`.  Then its structure maps are series of linear maps.

* `QUEAlgebra.IsCoefficients`: a `QUEAlgebra` consists of the coefficients of the structure maps
  of `A`.
-/

open PowerSeries FormalHom FormalHom.Series Hadic
open scoped TensorProduct

/-- The QUE algebra `Q` consists of the coefficients, in the coordinates `e : U(g)⟦h⟧ ≃ A`, of the
multiplication and the unit of the algebra `A`, of its coproduct `Δ`, of its counit `ε` and of its
antipode `S`. -/
structure QUEAlgebra.IsCoefficients {k : Type*} [CommRing k] {g : Type*} [LieRing g]
    [LieAlgebra k g] (Q : QUEAlgebra k g) {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (e : Coordinates k (UniversalEnvelopingAlgebra k g) A)
    (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (S : A →ₗ[k⟦X⟧] A) : Prop where
  /-- The product of two elements. -/
  mul (x y : Series (UniversalEnvelopingAlgebra k g)) :
    e x * e y = e (ofHom Q.mul (FormalHom.Series.tmul k x y))
  /-- The unit. -/
  unit : 1 = e (ofHom Q.unit (oneSeries k))
  /-- The coproduct. -/
  comul (x : Series (UniversalEnvelopingAlgebra k g)) :
    Δ (e x) = tensorEquiv e e (ofHom Q.comul x)
  /-- The counit. -/
  counit (x : Series (UniversalEnvelopingAlgebra k g)) :
    ε (e x) = scalarCoordinates k (ofHom Q.counit x)
  /-- The antipode. -/
  antipode (x : Series (UniversalEnvelopingAlgebra k g)) : S (e x) = e (ofHom Q.antipode x)
