/-
Coordinates on a bordism of 3-spheres that make it a product with the unit interval.
-/
import Canon.Bordism.Gluing
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Product coordinates on a bordism

## Main definitions

* `FurtherTheorems.LinksInSpheres.IsSlabChart W f g Θ`: product coordinates on a bordism.
* `FurtherTheorems.LinksInSpheres.IsCollaredChart W f g Θ`: near both ends they are the collars.
* `FurtherTheorems.LinksInSpheres.IsSlabInverse Θ Φ`: a smooth inverse of such coordinates.
* `FurtherTheorems.LinksInSpheres.gluedChart Φ Φ'`: two product coordinates one above the other.
-/

open BordismB Set Manifold
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M N : ClosedOrientedManifold 3}

/-- The map `Θ` makes the bordism `W` the product of the 3-sphere and the unit interval: on that
product it is a diffeomorphism onto `W`, and it gives the parametrisations `f` and `g` of the two
ends. -/
structure IsSlabChart (W : BordismB M N) (f : S₃ → M.carrier) (g : S₃ → N.carrier)
    (Θ : S₃ × ℝ → W.carrier) : Prop where
  /-- It is smooth. -/
  contMDiffOn : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1)
  /-- It is one to one. -/
  injOn : InjOn Θ (univ ×ˢ Icc 0 1)
  /-- It is onto. -/
  surjOn : SurjOn Θ (univ ×ˢ Icc 0 1) univ
  /-- Its differentials are invertible. -/
  bijective : ∀ q ∈ (univ ×ˢ Icc 0 1 : Set (S₃ × ℝ)),
    Function.Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ (univ ×ˢ Icc 0 1) q)
  /-- The bottom is the incoming end. -/
  bottom : ∀ p, Θ (p, 0) = W.inCollar (halfLineMk 0, f p)
  /-- The top is the outgoing end. -/
  top : ∀ p, Θ (p, 1) = W.outCollar (halfLineMk 0, g p)

/-- Near both ends the coordinates are the collars of the bordism. -/
def IsCollaredChart (W : BordismB M N) (f : S₃ → M.carrier) (g : S₃ → N.carrier)
    (Θ : S₃ × ℝ → W.carrier) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ p, ∀ t ∈ Ico 0 ε, Θ (p, t) = W.inCollar (halfLineMk t, f p) ∧
    Θ (p, 1 - t) = W.outCollar (halfLineMk t, g p)

/-- The map `Φ` is a smooth inverse of `Θ` on the product of the 3-sphere and the unit interval. -/
structure IsSlabInverse {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
    (Θ : S₃ × ℝ → Z) (Φ : Z → S₃ × ℝ) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ Φ
  /-- It is an inverse. -/
  leftInvOn : LeftInvOn Φ Θ (univ ×ˢ Icc 0 1)

/-- The first coordinates below the height one half and the second above it, each at double
speed. -/
def gluedChart {A Z : Type*} (Φ Φ' : A × ℝ → Z) (q : A × ℝ) : Z :=
  if q.2 ≤ 1 / 2 then Φ (q.1, 2 * q.2) else Φ' (q.1, 2 * q.2 - 1)

end FurtherTheorems.LinksInSpheres

end
