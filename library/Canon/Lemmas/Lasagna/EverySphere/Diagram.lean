/-
Lasagna diagrams in arbitrary 4-balls, with links in arbitrary 3-spheres.
-/
import Canon.Lasagna.Theory
import Canon.Lasagna.Transport
import Canon.Manifold.OrientedBoundary
import Canon.FurtherTheorems.LinksInSpheres.Cobordism

/-!
# Lasagna diagrams in arbitrary 4-balls

A lasagna diagram consists of a 4-ball with disjoint 4-balls removed from its interior and of a
framed oriented surface properly embedded in what remains.  Its boundary spheres are oriented
3-spheres with links in them.  No 4-ball and no 3-sphere has to be the standard one, and none has a
parametrisation.

## Main definitions

* `Lasagna.FourBall`: oriented 4-balls.
* `Lasagna.BallDiagram B X Y`: lasagna diagrams in the 4-ball `B` with input links `X i` and output
  link `Y`.
* `Lasagna.BallDiagram.IsIsotopicRel`, `Lasagna.BallDiagram.IsCarriedTo`,
  `Lasagna.BallDiagram.IsRadial`, `Lasagna.BallDiagram.IsGluing`: isotopy relative to the boundary,
  diffeomorphisms of diagrams, radial diagrams and the gluing of one diagram into another.
* `Lasagna.BallDiagram.IsReading`: a diagram read in the unit ball of `ℝ⁴`.
-/

open scoped Manifold ContDiff
open Metric Set FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

/-- An oriented 4-ball: an oriented smooth 4-manifold with boundary that is diffeomorphic to the
closed unit ball of `ℝ⁴`, the orientations agreeing.  No diffeomorphism is chosen.

See more: mww-invariants-4-manifolds p.25 -/
structure FourBall where
  /-- The points of the ball. -/
  carrier : Type
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- It is Hausdorff. -/
  [t2Space : T2Space carrier]
  /-- Its charts. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 4) carrier]
  /-- It is a smooth manifold with boundary. -/
  [isManifold : IsManifold (𝓡∂ 4) ∞ carrier]
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 4) carrier
  /-- It is diffeomorphic to the closed unit ball. -/
  exists_isUnitBall' : ∃ j, IsUnitBall orientation j

namespace FourBall

instance (B : FourBall) : TopologicalSpace B.carrier := B.topologicalSpace

instance (B : FourBall) : T2Space B.carrier := B.t2Space

instance (B : FourBall) : ChartedSpace (EuclideanHalfSpace 4) B.carrier := B.chartedSpace

instance (B : FourBall) : IsManifold (𝓡∂ 4) ∞ B.carrier := B.isManifold

end FourBall

variable {ι ι' ι₁ ι₂ : Type}

/-- A lasagna diagram in the 4-ball `B`, with input links `X i` and output link `Y` in oriented
3-spheres.

* `removed i` are disjoint closed 4-balls in the interior of `B`, and `surface` is a framed oriented
  surface properly embedded in what remains of `B`: together they are a skein in `B`, a filling
  without labels.
* `outer` makes the 3-sphere of `Y` the boundary of `B`, and `inner i` makes that of `X i` the
  boundary of the `i`-th removed ball.
* The surface meets these spheres in the links `Y` and `X i`.

See more: mww-invariants-4-manifolds p.25
Convention: the boundary spheres are given by maps into the ball, as a boundary is a set; the surface is oriented and framed, its boundary is the output link minus the input links. -/
structure BallDiagram [Finite ι] (B : FourBall) (X : ι → LinkInSphere) (Y : LinkInSphere) where
  /-- The removed balls. -/
  removed : ι → Set B.carrier
  /-- The surface. -/
  surface : Surface (𝓡∂ 4) B.carrier
  /-- The inclusion of the outer boundary sphere. -/
  outer : Y.sphere.carrier → B.carrier
  /-- The inclusions of the inner boundary spheres. -/
  inner : ∀ i, (X i).sphere.carrier → B.carrier
  /-- The outer sphere is the oriented boundary of `B`. -/
  isBoundary' : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ outer ∧ Y.sphere.orientation.IsBoundary outer B.orientation
  /-- The removed balls and the surface form a skein, and it meets the boundary spheres in the
  links. -/
  exists_filling' : ∃ (bd : OrientedFramedLink (𝓡∂ 4) B.carrier) (L : ι → SphereLink)
    (F : Filling B.orientation bd L), F.surface = surface ∧ Y.link.IsMappedTo outer bd ∧
    ∀ i, (F.ball i).image = removed i ∧
      ∃ g : (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (X i).sphere.orientation.Preserves (Manifold.sphereOrientation 3) g ∧
        (X i).link.IsMappedTo g (L i) ∧ ∀ x, inner i x = (F.ball i).sphereMap (g x)

namespace BallDiagram

section

variable [Finite ι] [Finite ι'] {B B' : FourBall} {X : ι → LinkInSphere} {X' : ι' → LinkInSphere}
  {Y Y' : LinkInSphere}

/-- The diagrams `D` and `D'`, with the same removed balls and the same boundary spheres, are
isotopic rel boundary: a smooth isotopy of the ball that starts at the identity, keeps the removed
balls and fixes the boundary spheres pointwise ends carrying the surface of `D` to that of `D'` with
its orientation, and the framing that it carries along is homotopic to that of `D'` through fields
nowhere tangent to the surface, fixed on its boundary. -/
def IsIsotopicRel (D D' : BallDiagram B X Y) : Prop :=
  D.removed = D'.removed ∧ D.outer = D'.outer ∧ D.inner = D'.inner ∧
  ∃ (F : ℝ → B.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B.carrier)
    (H : ℝ → ∀ x : B.carrier, TangentSpace (𝓡∂ 4) x),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun x : ℝ × B.carrier => F x.1 x.2) ∧
    (∀ x, F 0 x = x) ∧
    (∀ t, (∀ x, F t (D.outer x) = D.outer x) ∧
      ∀ i, F t '' D.removed i = D.removed i ∧ ∀ x, F t (D.inner i x) = D.inner i x) ∧
    F 1 '' D.surface.carrier = D'.surface.carrier ∧
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (F 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (F 1)) ''
      D.surface.frames = D'.surface.frames ∧
    ContinuousOn (fun x : ℝ × B.carrier => (⟨x.2, H x.1 x.2⟩ : TangentBundle (𝓡∂ 4) B.carrier))
      (Icc 0 1 ×ˢ D'.surface.carrier) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D'.surface.frames,
      (show EuclideanSpace ℝ (Fin 4) from H t p.1.proj) ∉
        Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4)))) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D'.surface.boundary, H t x = H 0 x) ∧
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (F 1) '' D.surface.normal =
      (fun x => (⟨x, H 0 x⟩ : TangentBundle (𝓡∂ 4) B.carrier)) '' D'.surface.carrier ∧
    D'.surface.normal =
      (fun x => (⟨x, H 1 x⟩ : TangentBundle (𝓡∂ 4) B.carrier)) '' D'.surface.carrier

/-- The map `f` of 4-balls carries the diagram `D` to the diagram `D'`: the removed balls to the
removed balls, renumbered by `e`, the surface to the surface, with orientation and framing, and the
boundary spheres to the boundary spheres, by the maps `g i` and `g₀`. -/
def IsCarriedTo (f : B.carrier → B'.carrier) (e : ι ≃ ι')
    (g : ∀ i, (X i).sphere.carrier → (X' (e i)).sphere.carrier)
    (g₀ : Y.sphere.carrier → Y'.sphere.carrier) (D : BallDiagram B X Y)
    (D' : BallDiagram B' X' Y') : Prop :=
  (∀ i, f '' D.removed i = D'.removed (e i)) ∧
  f '' D.surface.carrier = D'.surface.carrier ∧
  Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) f) (tangentMap (𝓡∂ 4) (𝓡∂ 4) f) '' D.surface.frames =
    D'.surface.frames ∧
  tangentMap (𝓡∂ 4) (𝓡∂ 4) f '' D.surface.normal = D'.surface.normal ∧
  (∀ i x, f (D.inner i x) = D'.inner (e i) (g i x)) ∧
  ∀ x, f (D.outer x) = D'.outer (g₀ x)

/-- The diagram `D₀` of the unit ball of `ℝ⁴` is the diagram `D` **read** in coordinates: `j` makes
the ball the unit ball, `g i` and `g₀` make the boundary spheres the unit sphere, with orientations,
and `D₀` has the balls, the surface and the links of `D`, seen in these coordinates. -/
structure IsReading (D : BallDiagram B X Y) (j : B.carrier → EuclideanSpace ℝ (Fin 4))
    (g : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (g₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {L : ι → SphereLink} {T : SphereLink} (D₀ : Diagram L T) : Prop where
  /-- The ball is read by `j`. -/
  isUnitBall : IsUnitBall B.orientation j
  /-- The inner spheres are read with their orientation and their links. -/
  inner : ∀ i, (X i).sphere.orientation.Preserves (Manifold.sphereOrientation 3) (g i) ∧
    (X i).link.IsMappedTo (g i) (L i) ∧ ∀ x, j (D.inner i x) = (D₀.ball i).sphereMap (g i x)
  /-- The outer sphere is read with its orientation and its link. -/
  outer : Y.sphere.orientation.Preserves (Manifold.sphereOrientation 3) g₀ ∧
    Y.link.IsMappedTo g₀ T ∧ ∀ x, j (D.outer x) = g₀ x
  /-- The removed balls are those of `D₀`. -/
  removed : ∀ i, j '' D.removed i = (D₀.ball i).image
  /-- The surface is that of `D₀`, with orientation and framing. -/
  surface : j '' D.surface.carrier = D₀.surface.carrier ∧
    Prod.map (tangentMap (𝓡∂ 4) (𝓡 4) j) (tangentMap (𝓡∂ 4) (𝓡 4) j) '' D.surface.frames =
      D₀.surface.frames ∧
    tangentMap (𝓡∂ 4) (𝓡 4) j '' D.surface.normal = D₀.surface.normal

end

/-- The diagram `D` is radial over the link `X`.  In some coordinates of the ball the removed ball
is that of radius `r < 1` about the origin, the rays join the points of the two boundary spheres
that belong together, and the surface consists of the segments of the rays over the link, framed by
the field of the link scaled along them.  So the 3-sphere times an interval remains of the ball, and
the surface is the link times the interval. -/
def IsRadial {B : FourBall} {X : LinkInSphere} (D : BallDiagram B (fun _ : Unit => X) X) : Prop :=
  ∃ (j : B.carrier → EuclideanSpace ℝ (Fin 4)) (r : ℝ), IsUnitBall B.orientation j ∧ 0 < r ∧ r < 1 ∧
    j '' D.removed () = closedBall 0 r ∧ (∀ x, j (D.inner () x) = r • j (D.outer x)) ∧
    j '' D.surface.carrier =
      {y | ∃ x ∈ X.link.carrier, ∃ t ∈ Icc r 1, y = t • j (D.outer x)} ∧
    tangentMap (𝓡∂ 4) (𝓡 4) j '' D.surface.normal = {w | ∃ v ∈ X.link.framing, ∃ t ∈ Icc r 1,
      w = tangentMap (𝓡 3) (𝓡 4) (fun x => t • j (D.outer x)) v}

/-- The diagram `D` is the result of gluing the diagram `D₁` into the removed ball `none` of the
diagram `D₂`: an orientation-preserving embedding `φ` maps the ball of `D₁` onto this removed ball,
compatibly with the boundary spheres; `D` has the other removed balls of `D₂` and the images of
those of `D₁`, and its surface is the union of the two surfaces. -/
def IsGluing [Finite ι₁] [Finite ι₂] {B₁ B : FourBall} {X₁ : ι₁ → LinkInSphere}
    {X₂ : ι₂ → LinkInSphere} {Z Y : LinkInSphere} (D₁ : BallDiagram B₁ X₁ Z)
    (D₂ : BallDiagram B (fun i : Option ι₂ => i.elim Z X₂) Y)
    (D : BallDiagram B (Sum.elim X₁ X₂) Y) : Prop :=
  ∃ φ : B₁.carrier → B.carrier, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ φ ∧ Function.Injective φ ∧
    B₁.orientation.Preserves B.orientation φ ∧
    range φ = D₂.removed none ∧ (∀ x, φ (D₁.outer x) = D₂.inner none x) ∧ D.outer = D₂.outer ∧
    (∀ i, D.removed (.inl i) = φ '' D₁.removed i ∧ ∀ x, D.inner (.inl i) x = φ (D₁.inner i x)) ∧
    (∀ i, D.removed (.inr i) = D₂.removed (some i) ∧
      ∀ x, D.inner (.inr i) x = D₂.inner (some i) x) ∧
    D.surface.carrier = D₂.surface.carrier ∪ φ '' D₁.surface.carrier ∧
    D.surface.frames = D₂.surface.frames ∪
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' D₁.surface.frames ∧
    D.surface.normal = D₂.surface.normal ∪
      tangentMap (𝓡∂ 4) (𝓡∂ 4) φ '' D₁.surface.normal

end BallDiagram

end Lasagna

end
