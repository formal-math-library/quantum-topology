import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Skein.Muller.SkeinAlgebra

/-!
# Muller's skein algebra of a triangulated marked surface

Let `M` be a marked surface with an ideal triangulation and with its marked points on the boundary,
let `R` be a commutative ring and `v` a unit of `R`, read as `q^(1/2)`. The proofs on cluster
algebras use the algebra `Canon.MarkedSurface.MullerAlgebra` with the diagrams of links as
generators and the relations `Canon.MarkedSurface.mullerRelation`: homotopy, superposition as
product, and the skein relations. The official skein algebra `Skein.mullerSkeinAlgebra` consists of
the classes of framed tangles in the thickened surface. Sending a diagram to the tangle that lies
over it, with the power of `v` that belongs to the order of its ends, is an isomorphism of the two
algebras. So the relations are exactly the identities between diagrams that hold in the official
algebra.

## Main definitions and statements

* `Published2.Links.MullerSkein.mullerEquiv`: the isomorphism.
* `Published2.Links.MullerSkein.mkAlgHom_eq_iff`: the relations.
-/

open scoped Manifold ContDiff

open Canon.MarkedSurface

noncomputable section

namespace Published2.Links.MullerSkein

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M) (hM : M.BoundaryMarked)
  {R : Type*} [CommRing R] (v : Rˣ)

/-- The algebra of link diagrams of a triangulated marked surface with marked points on the
boundary is isomorphic to the official skein algebra. -/
def mullerEquiv : MullerAlgebra M R v ≃ₐ[R]
    Skein.mullerSkeinAlgebra (Manifold.Orientation.ofOther M.orientation)
      (M.marked : Set M.carrier) R (v ^ 2) :=
  AlgEquiv.ofBijective (T.exists_bijective_algHom_liftValue hM v).choose
    (T.exists_bijective_algHom_liftValue hM v).choose_spec.1

/-- The isomorphism sends a diagram to the class of the tangles over it. -/
theorem mullerEquiv_mk (L : Link M) : mullerEquiv T hM v (MullerAlgebra.mk R v L) =
    liftValue hM (Manifold.Orientation.ofOther M.orientation) v L :=
  (T.exists_bijective_algHom_liftValue hM v).choose_spec.2 L

include T in
/-- **The relations between link diagrams.** Two combinations of products of diagrams are equal
modulo the relations of the proofs exactly when their values in the official skein algebra are
equal, a diagram having the class of the tangles over it as its value. -/
theorem mkAlgHom_eq_iff (a b : FreeAlgebra R (Link M)) :
    RingQuot.mkAlgHom R (mullerRelation M R v) a = RingQuot.mkAlgHom R (mullerRelation M R v) b ↔
      FreeAlgebra.lift R (liftValue hM (Manifold.Orientation.ofOther M.orientation) v) a =
        FreeAlgebra.lift R (liftValue hM (Manifold.Orientation.ofOther M.orientation) v) b := by
  obtain ⟨ψ, hψ, h⟩ := T.exists_bijective_algHom_liftValue hM v
  have e : ψ.comp (RingQuot.mkAlgHom R (mullerRelation M R v)) =
      FreeAlgebra.lift R (liftValue hM (Manifold.Orientation.ofOther M.orientation) v) :=
    FreeAlgebra.hom_ext (funext fun L => (h L).trans (FreeAlgebra.lift_ι_apply _ L).symm)
  rw [← e]
  exact hψ.injective.eq_iff.symm

end Published2.Links.MullerSkein
