/-
Orbit maps of coactions and closures of orbits.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra

/-!
# Closures of orbits

Let `H` be a commutative Hopf algebra over a field `k`, as for an affine group `G`, and let `B` be a
comodule algebra over it, as for a right action of `G` on `Spec B`.  A point `x` of `Spec B` with
values in an extension `K` of `k` has the orbit map `g ↦ x g` from `G_K` to the spectrum of `K ⊗ B`.

## Main definitions

* `RightComodule.IsAlgebraCoaction.orbitMap`: the orbit map of a point.
* `RightComodule.IsAlgebraCoaction.IsOrbitLimit`: a point lies in the closure of an orbit.
-/

noncomputable section

open TensorProduct

namespace RightComodule.IsAlgebraCoaction

variable {k H B K : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing B] [Algebra k B]
  [CommRing K] [Algebra k K] {P : RightComodule k H B} (hP : P.IsAlgebraCoaction)

/-- The orbit map of a point `x` with values in `K`, on functions. -/
def orbitMap (x : B →ₐ[k] K) : K ⊗[k] B →ₐ[K] K ⊗[k] H :=
  Algebra.TensorProduct.lift (Algebra.ofId K (K ⊗[k] H))
    ((Algebra.TensorProduct.map x (AlgHom.id k H)).comp hP.algHom) fun _ _ ↦ Commute.all _ _

/-- The value of the orbit map on a pure tensor. -/
@[simp]
theorem orbitMap_tmul (x : B →ₐ[k] K) (c : K) (b : B) :
    hP.orbitMap x (c ⊗ₜ b) =
      (c ⊗ₜ[k] (1 : H)) * Algebra.TensorProduct.map x (AlgHom.id k H) (P.coact b) :=
  Algebra.TensorProduct.lift_tmul ..

/-- The point `z` lies in the closure of the orbit of `x`: functions that vanish on the orbit vanish
at `z`. -/
def IsOrbitLimit (x z : B →ₐ[k] K) : Prop :=
  ∀ b : K ⊗[k] B, hP.orbitMap x b = 0 →
    Algebra.TensorProduct.lift (AlgHom.id K K) z (fun _ _ ↦ Commute.all _ _) b = 0

end RightComodule.IsAlgebraCoaction
