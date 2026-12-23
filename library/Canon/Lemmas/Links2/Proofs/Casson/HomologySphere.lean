/-
Oriented integral homology spheres in the proofs and in the official library.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereBundled

/-!
# Oriented homology spheres

The proofs on Casson's invariant bundle an oriented integral homology 3-sphere in one structure.
Officially it is a closed oriented 3-manifold that is an integral homology 3-sphere.  The two types
are in bijection, the underlying manifold being kept, and the reversal of the orientation is the
same operation.

## Main definition

* `Published2.Links.CassonSphere.equiv`: the bijection.

## Main result

* `Published2.Links.CassonSphere.coe_equiv_reverse`: it commutes with the reversal.
-/

open scoped Manifold

noncomputable section

namespace Published2.Links.CassonSphere

open BordismB

/-- The oriented homology spheres of the proofs are the official closed oriented 3-manifolds that
are integral homology spheres: a homology sphere goes to its underlying manifold with the same
orientation. -/
def equiv : Canon.OrientedHomologySphere ≃
    {M : ClosedOrientedManifold 3 // Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier} where
  toFun M := ⟨.ofOther M.toClosedOrientedManifold, M.isIntegralHomologySphere_ofOther⟩
  invFun M := .ofBundled M.1 M.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- The manifold of the official library with the orientation of the homology sphere, read back,
is the one that was given. -/
@[simp]
theorem toOther_equiv (M : Canon.OrientedHomologySphere) :
    (equiv M).1.toOther = M.toClosedOrientedManifold :=
  rfl

/-- The homology sphere with the opposite orientation is the official reverse of the manifold. -/
@[simp]
theorem coe_equiv_reverse (M : Canon.OrientedHomologySphere) :
    (equiv M.reverse : ClosedOrientedManifold 3) = (equiv M : ClosedOrientedManifold 3).reverse :=
  rfl

end Published2.Links.CassonSphere
