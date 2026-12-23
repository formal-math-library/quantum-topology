/-
Products of a disc with holes and an interval round a banded graph are handlebodies.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedHandlebody
import Canon.FurtherTheorems.GraphLikeBasis
import Canon.FurtherTheorems.GraphLikeBasis.PlanarProduct

/-!
# Products round planar graphs

## Main results

* `FurtherTheorems.GraphLikeBasis.IsPlanarProduct.isPlanarHandlebody`: the two presentations of a
  handlebody as a product round a graph agree.
* `FurtherTheorems.GraphLikeBasis.IsPlanarProduct.nonempty_homeomorph_handlebody`: a product over a
  disc with `g` holes is a handlebody of genus `g`.
-/

open scoped Manifold ContDiff
open BordismB WRT

namespace FurtherTheorems.GraphLikeBasis.IsPlanarProduct

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {nV nE g : ℕ}
  {G : Skein.StripGraph F nV nE} {S E : ExtendedSurface} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {point : Fin nV → ℕ}

/-- A product round a graph presents a planar handlebody. -/
theorem isPlanarHandlebody (h : IsPlanarProduct g G o point P H κ) :
    IsPlanarHandlebody G o point P H κ where
  contMDiff := h.contMDiff
  injective := h.injective
  preserves := h.preserves
  range_eq :=
    let ⟨ρ, hρ, hr, _, _, hc, h0⟩ := h.range_eq
    ⟨ρ, hρ, hr, hc, h0⟩
  inside := h.inside
  ends := h.ends
  points := h.points
  level := h.level
  directed := h.directed
  isEmpty := h.isEmpty
  holes := ⟨g, h.graph.1⟩
  retract := h.graph.2.1

/-- A product over a disc with `g` holes is a handlebody of genus `g`. -/
theorem nonempty_homeomorph_handlebody [T2Space F] (h : IsPlanarProduct g G o point P H κ) :
    Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g) := by
  obtain ⟨e⟩ := h.graph.1
  obtain ⟨ρ, hρ, hr, -, -, hc, h0⟩ := h.range_eq
  exact nonempty_homeomorph_roundedHandlebody o
    ((Checks.Handlebody.isOfType_interior_discWithHoles g).of_homeomorph e.symm) hρ hc h0
    h.contMDiff.continuous h.injective hr

end FurtherTheorems.GraphLikeBasis.IsPlanarProduct
