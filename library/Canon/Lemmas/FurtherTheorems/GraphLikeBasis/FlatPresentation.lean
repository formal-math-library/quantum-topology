/-
Rounded products over a surface with a banded graph and banded points at level zero.
-/
import Canon.FurtherTheorems.GraphLikeBasis

/-!
# Flat presentations

A planar handlebody is a rounded product over a surface that retracts onto a banded graph.  When the
graph is changed next to the banded points, or before it has a loop round a new hole, the surface
need not retract onto it.  The lemmas on flat vectors do not ask for this.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation G o point P H κ`: the manifold `H` is a rounded
  product with the banded graph `G` and the banded points `P` at level zero.
* `FurtherTheorems.GraphLikeBasis.IsFlatGraphVector G loop H κ σ v`: the vector `v` is the combination
  of flat vectors that a graph-like vector is.

## Main results

* `FurtherTheorems.GraphLikeBasis.isPlanarHandlebody_iff`: the planar handlebodies among them.
* `FurtherTheorems.GraphLikeBasis.isGraphLikeVector_iff`: the graph-like vectors.
-/

open scoped Manifold ContDiff
open BordismB WRT Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} (G : Skein.StripGraph F nV nE)
  {S E : ExtendedSurface}

/-- The map `κ` presents the manifold `H` as a rounded product over a surface, for any surface, with
the banded graph `G` at level zero and its ends at the banded points `P`. -/
structure IsFlatPresentation (o : Manifold.Orientation (𝓡 2) F) (point : Fin nV → ℕ)
    (P : BandedPoints S) (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ
  /-- The map is injective. -/
  injective : Function.Injective κ
  /-- The map is an immersion and preserves the orientations. -/
  preserves : H.toBordismB.orientation.Preserves (Skein.thickenedOrientation o) κ
  /-- The image is the rounded product over the surface `ρ ≥ 0`, of which `F` is a collared
  neighbourhood. -/
  range_eq : ∃ ρ : F → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ ∧ range κ = {q | q.2 ^ 2 ≤ ρ q.1} ∧
    (∀ c, IsCompact {x | c ≤ ρ x}) ∧ ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0
  /-- The graph meets the boundary in the banded points only. -/
  inside : ∀ x ∈ G.pointSurface, ∃ y, κ y = (x, 0) ∧
    (y ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier → ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1,
      H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t) = y)
  /-- A banded point is an end of the graph. -/
  ends : ∀ i, ∃ h ∈ G.pointEnds, point (G.ends h.1 h.2) = P.colour i ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t)) =
        (G.strip h.1 (if h.2 then 1 else 0, ε * t), 0)
  /-- An end of the graph is a banded point. -/
  points : ∀ h ∈ G.pointEnds, ∃ i,
    κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if h.2 then 1 else 0, 0), 0)
  /-- Next to the banded points the collar runs at level zero. -/
  level : ∃ δ > 0, ∀ i, ∀ r ∈ Ico (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
    (κ (H.toBordismB.outCollar (Manifold.halfLineMk r, P.interval i t))).2 = 0
  /-- A flat band joins any two banded points. -/
  directed : ∀ i j, i ≠ j → ∃ L, κ '' L ⊆ univ ×ˢ {0} ∧
    Skein.IsDirectedRelLink (𝓡∂ (2 + 1)) univ ![fun t => H.toBordismB.outCollar
      (Manifold.halfLineMk 0, P.interval i t), fun t => H.toBordismB.outCollar
      (Manifold.halfLineMk 0, P.interval j t)] L

variable {G} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {p : ℕ} {A : ℂˣ}

/-- **The planar handlebodies** are the presentations over a disc with holes which retracts by
deformation onto the graph, for manifolds without other boundary. -/
theorem isPlanarHandlebody_iff :
    IsPlanarHandlebody G o point P H κ ↔ IsFlatPresentation G o point P H κ ∧
      IsEmpty E.surface.carrier ∧ (∃ g, Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g))) ∧
        Topology.IsDeformationRetract G.support :=
  ⟨fun h => ⟨{ h with }, h.isEmpty, h.holes, h.retract⟩,
    fun ⟨h, h₁, h₂, h₃⟩ => { h with isEmpty := h₁, holes := h₂, retract := h₃ }⟩

/-- A planar handlebody is a flat presentation. -/
theorem IsPlanarHandlebody.isFlatPresentation (h : IsPlanarHandlebody G o point P H κ) :
    IsFlatPresentation G o point P H κ :=
  (isPlanarHandlebody_iff.1 h).1

variable (G) (loop : Fin g → Fin nE) [IsEmpty E.surface.carrier]

/-- The vector `v` is the combination of flat vectors in the formula of the graph-like vector of the
colouring `σ`, for any map `κ`. -/
def IsFlatGraphVector (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ)
    (σ : Fin nE → ℕ) (v : PointStateSpace p A P) : Prop :=
  ∃ w, (∀ D s, IsFlatVector G loop H κ (halfStickColouring G loop σ) D s (w D s)) ∧
    v = graphLikeSum G loop A σ w

variable {G loop}

/-- **The graph-like vectors** are these combinations for the small colourings of lollipop trees in
planar handlebodies. -/
theorem isGraphLikeVector_iff {σ : Fin nE → ℕ} {v : PointStateSpace p A P} :
    IsGraphLikeVector G loop o point H κ σ v ↔
      (IsLollipopTree G loop ∨ g = 0 ∧ IsUnitrivalentGraph G g) ∧
        IsPlanarHandlebody G o point P H κ ∧ σ ∈ lollipopColourings G loop p point ∧
          IsFlatGraphVector G loop H κ σ v :=
  ⟨fun h => ⟨h.tree, h.handlebody, h.small, h.eq_sum⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩⟩

end FurtherTheorems.GraphLikeBasis
