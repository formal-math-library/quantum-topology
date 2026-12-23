/-
The affine quotient by a coaction and invariant maps to schemes.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Invariant maps

Let `B` be a comodule algebra over a commutative Hopf algebra `H`, as for a right action of the
group `Spec H` on `Spec B`.

## Main definitions

* `RightComodule.IsAlgebraCoaction.toQuotient`: the map to the spectrum of the invariants.
* `RightComodule.IsAlgebraCoaction.IsInvariantMap`: invariant maps from open parts of `Spec B`.
-/

noncomputable section

open TensorProduct AlgebraicGeometry CategoryTheory

universe u

namespace RightComodule.IsAlgebraCoaction

variable {k H B : Type u} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing B] [Algebra k B]
  {P : RightComodule k H B} (hP : P.IsAlgebraCoaction)

/-- The map from the spectrum of a comodule algebra to that of its invariants. -/
def toQuotient : Spec (.of B) ⟶ Spec (.of hP.invariantSubalgebra) :=
  Spec.map (CommRingCat.ofHom (algebraMap hP.invariantSubalgebra B))

/-- A map from an open part of the spectrum is invariant if it has the same value at `x` and at
`x g`, for all points `x` of that part and `g` of the group for which `x g` lies in it, with values
in any scheme. -/
def IsInvariantMap (U : (Spec (.of B)).Opens) {Z : Scheme.{u}} (f : U.toScheme ⟶ Z) : Prop :=
  ∀ ⦃W : Scheme.{u}⦄ (v v' : W ⟶ U.toScheme) (w : W ⟶ Spec (.of (B ⊗[k] H))),
    v ≫ U.ι = w ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H).toRingHom) →
    v' ≫ U.ι = w ≫ Spec.map (CommRingCat.ofHom hP.algHom.toRingHom) → v ≫ f = v' ≫ f

end RightComodule.IsAlgebraCoaction
