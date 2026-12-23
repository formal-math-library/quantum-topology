/-
The pieces of a surface that is cut twice.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutMarks

/-!
# The pieces of a surface that is cut twice

A surface that is cut along circles and then along the rims of the lower hemispheres is the cut
surface and a number of round spheres.

## Main definitions

* `FurtherTheory.FRSGluing.IsSpheres sphere U U'`: the round spheres with their marked points.
* `FurtherTheory.FRSGluing.IsTwicePieces K sphere K₁ K₂`: the pieces of the two cuts match.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

variable {C : Type u} {E S H S' : DecoratedSurface C} {ι : Type}
  {f : ι → S2 → E.surface.carrier} {ε : ℝ}

/-- The surface `H` is a round sphere for each `i`, through `sphere i`, with the points `(U' i, -)`
at the north and `(U i, -)` at the south poles, framed by `(0, 1, 0)`. -/
structure IsSpheres (sphere : ι → S2 → H.surface.carrier) (U U' : ι → C) : Prop where
  oriented : ∀ i u,
    IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := H.surface) (sphere i) u
  injective : ∀ i j u v, sphere i u = sphere j v → i = j ∧ u = v
  surjective : ∀ y, ∃ i u, sphere i u = y
  marks : ∀ i b, HasMark H (sphere i (ofSpace (pole b))) true
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (sphere i ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (if b then U' i else U i)
  marks_only : ∀ m ∈ H.marks, ∃ i b, m.pt = sphere i (ofSpace (pole b))

/-- The pieces `K₁` of `S'`, which is `E` cut along circles, and `K₂` of `S ⊔ H`, which is `S'` cut
along the rims of the lower hemispheres, match the pieces `K` of `S` and the spheres of `H`. -/
structure IsTwicePieces [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (K : CutPieces (M := E.surface) f ε S.surface)
    (sphere : ι → S2 → H.surface.carrier) (K₁ : CutPieces (M := E.surface) f ε S'.surface)
    (K₂ : CutPieces (M := S'.surface) (fun i u => K₁.cap i false (halfTurn u)) ε
      (S.sum H).surface) : Prop where
  rest : ∀ x ∉ equators f, K₂.rest (K₁.rest x) = Sum.inl (K.rest x)
  upper : ∀ i, ∀ u ∈ polarCap ε true, K₂.rest (K₁.cap i true u) = Sum.inl (K.cap i true u)
  lower : ∀ i, ∀ u ∈ polarCap ε false, K₂.cap i true (halfTurn u) = Sum.inl (K.cap i false u)
  south : ∀ i u, height u < 0 → K₂.rest (K₁.cap i false u) = Sum.inr (sphere i u)
  north : ∀ i u, -ε < height u → K₂.cap i false (halfTurn u) = Sum.inr (sphere i u)

end FurtherTheory.FRSGluing

end
