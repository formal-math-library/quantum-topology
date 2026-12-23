import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.HomologySphere.HomeoClass
import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration

/-!
# The set of integral homology spheres

`HomologySphere.HomeoClass` and `Canon.HomologySphereClass` are both the set of oriented integral
homology spheres up to orientation-preserving homeomorphism.  They are in bijection, the class of a
manifold going to the class of the same manifold.

## Main results

* `Published3.Links.homeoClassEquiv`: the bijection.
* `Published3.Links.homeoClassEquiv_mk`: it carries the class of `M` to the class of `M`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

/-- The oriented integral homology spheres are the same in both senses. -/
def homologySphereEquiv :
    {M : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier} ≃ Canon.OrientedHomologySphere where
  toFun M := Canon.OrientedHomologySphere.ofBundled M.1 M.2
  invFun P := ⟨BordismB.ClosedOrientedManifold.ofOther P.toClosedOrientedManifold,
    Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther P⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sets of oriented integral homology spheres up to orientation-preserving homeomorphism are
in bijection. -/
def homeoClassEquiv : HomologySphere.HomeoClass ≃ Canon.HomologySphereClass :=
  Quot.congr homologySphereEquiv fun M N => exists_congr fun f =>
    (M.1.orientation.homeomorphPreserves_toOther_iff N.1.orientation f).symm

/-- **The sets of oriented integral homology spheres agree.**  The bijection carries the class of an
oriented integral homology sphere to the class of the same manifold. -/
theorem homeoClassEquiv_mk (M : BordismB.ClosedOrientedManifold 3)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) :
    homeoClassEquiv (HomologySphere.HomeoClass.mk M h) =
      (Canon.OrientedHomologySphere.ofBundled M h).toClass :=
  rfl

end Published3.Links

end
