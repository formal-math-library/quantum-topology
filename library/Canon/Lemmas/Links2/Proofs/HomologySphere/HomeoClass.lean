/-
The classes of integral homology spheres: the form of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.Classes
import Canon.Published2.IntegralHomologySphere.HomeoClass

/-!
# The class of an integral homology sphere in the two forms

An invariant of integral homology 3-spheres is a function on their classes up to orientation
preserving homeomorphism.  The proofs and the official notions each have a set of these classes and
a quotient map onto it, over their own forms of an oriented homology sphere.

## Main definitions

* `Published2.Links.HomologySphere.homeoClassEquiv`: the bijection of the two sets of classes.

## Main results

* `Published2.Links.HomologySphere.homeoClassEquiv_toHomeoClass`: the quotient maps agree.
-/

open scoped Manifold

noncomputable section

namespace Published2.Links.HomologySphere

/-- The official classes of integral homology 3-spheres up to orientation preserving homeomorphism
are in bijection with those of the proofs: a class goes to the class of the same manifold. -/
def homeoClassEquiv : _root_.HomologySphere.HomeoClass ≃ Canon.HomologySphereClass where
  toFun := Quot.lift (fun M => (Canon.OrientedHomologySphere.ofBundled M.1 M.2).toClass)
    fun _ _ ⟨f, hf⟩ =>
      Quot.sound ⟨f, (Manifold.Orientation.homeomorphPreserves_toOther_iff _ _ f).2 hf⟩
  invFun := Quot.lift (fun M => _root_.HomologySphere.HomeoClass.mk
      (BordismB.ClosedOrientedManifold.ofOther M.toClosedOrientedManifold)
      (Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther M))
    fun _ _ ⟨f, hf⟩ =>
      Quot.sound ⟨f, (Manifold.Orientation.homeomorphPreserves_toOther_iff _ _ f).1 hf⟩
  left_inv c := by induction c using Quot.ind with | _ M => rfl
  right_inv c := by induction c using Quot.ind with | _ M => rfl

/-- **The quotient maps agree**: the official class of an oriented integral homology 3-sphere
corresponds to its class `Canon.OrientedHomologySphere.toClass` in the proofs. -/
theorem homeoClassEquiv_toHomeoClass (M : {M : BordismB.ClosedOrientedManifold 3 //
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}) :
    homeoClassEquiv (IntegralHomologySphere.toHomeoClass M) =
      (Canon.OrientedHomologySphere.ofBundled M.1 M.2).toClass :=
  rfl

/-- The class in the proofs of an oriented integral homology 3-sphere in the form of the proofs is
the official class of the same manifold. -/
theorem toClass_eq (M : Canon.OrientedHomologySphere) :
    M.toClass = homeoClassEquiv (IntegralHomologySphere.toHomeoClass
      ⟨BordismB.ClosedOrientedManifold.ofOther M.toClosedOrientedManifold,
        M.isIntegralHomologySphere_ofOther⟩) :=
  rfl

end Published2.Links.HomologySphere
