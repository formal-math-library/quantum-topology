/-
Twisted framed four-manifolds with torus ends, as one type.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Twisted spaces

The numbers of solutions of the equation of anti-self-duality are compared for many manifolds.  So
a four-manifold with ends `T³ × (0, ∞)`, given by the covering on which its bundle is trivial, is
here one object.

## Main definitions

* `FurtherProofs.PropertyP.TwistedSpace`: the manifolds.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A framed four-manifold whose ends are half cylinders over flat three-tori, with the covering
of two characters modulo two, twisted by the quaternions, and a complex structure on its forms. -/
structure TwistedSpace where
  /-- The total space of the covering. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 4)) carrier]
  [isManifold : IsManifold (𝓡 4) ∞ carrier]
  [mulAction : MulAction (Fin 2 → ℤˣ) carrier]
  /-- The frame. -/
  frame : Fin 4 → (x : carrier) → TangentSpace (𝓡 4) x
  isLocalFrameOn : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ frame univ
  isTwist : IsTwist frame pairTwist
  /-- The time on the ends. -/
  time : carrier → ℝ
  /-- The number of the ends. -/
  card : ℕ
  /-- The ends. -/
  ends : Fin card → TorusEnd frame (Fin 2 → ℤˣ)
  isEndSystem : IsEndSystem time ends
  /-- The complex structure. -/
  complexField : carrier → ℍ[ℝ]
  isComplexField : IsComplexField isLocalFrameOn (Fin 2 → ℤˣ) complexField

namespace TwistedSpace

instance : CoeSort TwistedSpace Type := ⟨carrier⟩

variable (X : TwistedSpace)

instance : TopologicalSpace X := X.topologicalSpace
instance : T2Space X := X.t2Space
instance : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X := X.chartedSpace
instance : IsManifold (𝓡 4) ∞ X := X.isManifold
instance : MulAction (Fin 2 → ℤˣ) X := X.mulAction
instance : MeasurableSpace X := borel X
instance : BorelSpace X := ⟨rfl⟩

instance : SigmaCompactSpace X :=
  ⟨⟨fun n => {x | X.time x ≤ n}, fun n => X.isEndSystem.isCompact_le n, by
    ext x
    simpa using exists_nat_ge (X.time x)⟩⟩

end TwistedSpace

end FurtherProofs.PropertyP
