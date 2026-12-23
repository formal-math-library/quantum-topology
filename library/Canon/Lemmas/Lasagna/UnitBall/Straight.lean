/-
Straight collars of lasagna diagrams and isotopies of the closed unit ball.
-/
import Canon.Lasagna.Theory
import Canon.Lasagna.Transport

/-!
# Straight collars

A lasagna diagram is straight outside the radius `a` if there its surface is the product of its
output link with `[a, 1]`, framed by the scaled field of the link, as in a radial diagram.  An
isotopy of the closed ball is a smooth family of maps of `ℝ⁴` which starts at the identity, fixes
the unit sphere and restricts to diffeomorphisms of the closed unit ball.

## Main definitions

* `Lasagna.SphereLink.cone`, `Lasagna.SphereLink.coneFraming`, `Lasagna.SphereLink.coneFrames`:
  the points, the framing and the positive bases of the product `L × [a, 1]`.
* `Lasagna.Diagram.IsStraight D a`: the diagram is this product outside the radius `a`.
* `Lasagna.IsBallIsotopy f`: isotopies of the closed ball relative to its boundary.
-/

open scoped Manifold ContDiff
open Metric Function

noncomputable section

namespace Lasagna

/-- The product of a link with `[a, 1]`, the segments `t • p` over its points `p`. -/
def SphereLink.cone (L : SphereLink) (a : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ p ∈ L.carrier, ∃ t ∈ Set.Icc a 1, x = t • (p : EuclideanSpace ℝ (Fin 4))}

/-- The vector of `ℝ⁴` of a tangent vector of the unit sphere. -/
def sphereVec (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    EuclideanSpace ℝ (Fin 4) :=
  (tangentMap (𝓡 3) (𝓡 4)
    (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) v).2

/-- The framing of the product: the field of the link scaled along the segments. -/
def SphereLink.coneFraming (L : SphereLink) (a : ℝ) :
    Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {x | ∃ v ∈ L.framing, ∃ t ∈ Set.Icc a 1,
    x = ⟨t • (v.proj : EuclideanSpace ℝ (Fin 4)), t • sphereVec v⟩}

/-- The positive bases of the product: the radial vector followed by the direction of the link is
positive. -/
def SphereLink.coneFrames (L : SphereLink) (a : ℝ) :
    Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {w | ∃ v ∈ L.tangents, ∃ t ∈ Set.Icc a 1, ∃ α β γ δ : ℝ, 0 < α * δ - β * γ ∧
    w = (⟨t • (v.proj : EuclideanSpace ℝ (Fin 4)),
        α • (v.proj : EuclideanSpace ℝ (Fin 4)) + β • sphereVec v⟩,
      ⟨t • (v.proj : EuclideanSpace ℝ (Fin 4)),
        γ • (v.proj : EuclideanSpace ℝ (Fin 4)) + δ • sphereVec v⟩)}

/-- Outside the radius `a` the surface of the diagram is the framed product of the output link
with `[a, 1]`, and the inner balls lie within this radius. -/
structure Diagram.IsStraight {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Diagram L T) (a : ℝ) : Prop where
  pos : 0 < a
  lt_one : a < 1
  carrier_inter : D.surface.carrier ∩ {x | a ≤ ‖x‖} = T.cone a
  normal_inter : D.surface.normal ∩ {v | a ≤ ‖v.proj‖} = T.coneFraming a
  image_subset : ∀ i, (D.ball i).image ⊆ closedBall 0 a

/-- A smooth family of maps of `ℝ⁴` which starts at the identity, fixes the unit sphere and
restricts at each time to a diffeomorphism of the closed unit ball. -/
structure IsBallIsotopy (f : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) :
    Prop where
  contDiff : ContDiff ℝ ∞ (uncurry f)
  map_zero : ∀ x, f 0 x = x
  fix_sphere : ∀ t, ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, f t x = x
  bijOn : ∀ t, Set.BijOn (f t) (closedBall 0 1) (closedBall 0 1)
  bijective_fderiv : ∀ t, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Bijective (fderiv ℝ (f t) x)

end Lasagna

end
