/-
Orbifolds with bundles which belong to a link with an arc in the 3-sphere.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Quotient
import Canon.Lemmas.FurtherProofs.Orbifold.Lift
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere

/-!
# The bundle of a link with an arc

A link in the 3-sphere with an arc determines an orbifold and a bundle over it, up to isomorphism:
the 3-sphere with cone angle `π` along the link, and the bundle of the singular connections.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Presents F Γ`: the bundle `F` is that of the link with
  an arc `Γ`.
-/

open scoped Manifold Quaternion
open Set SingularInstanton

namespace FurtherProofs.Orbifold

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {n : ℕ}

/-- The orbifold with the bundle `F` is the 3-sphere with cone angle `π` along the link of `Γ`.
Over the complement of the link and the arc the bundle is the trivial one with a model connection. -/
def QuaternionBundle.Presents (F : QuaternionBundle T)
    (Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (ζ : SimpleFunction) (j : OpenPartialHomeomorph X (ConeSphere ζ)) (G : Gram) (A₀ : Form)
    (R : Gram), IsDefiningFunction Γ ζ.toFun ∧ j.source = univ ∧ j.target = univ ∧
      (∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e) ∧ IsSingularModel Γ A₀ ∧
        IsSphere Γ.complement G A₀ R F fun x => (j x).1

end FurtherProofs.Orbifold
