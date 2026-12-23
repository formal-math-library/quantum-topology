/-
The standard cobordism of an excision along tori followed by the one back.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism

/-!
# The standard cobordism of an excision followed by the one back

The standard cobordism of an excision along two tori and the one of the excision back make one
manifold over the line.  It is the line times `Y`, slit over the two tori at the times from `-1`
to `1`, together with a ring, the torus times the punctured plane; the ring covers the plane of
times and heights twice, branched over the times `-1` and `1`.

## Main definitions

* `FarTopology.Excision.TorusExcision.doublePlane`: the branched covering.
* `FarTopology.Excision.TorusExcision.DoubleSpace`: the manifold.
* `FarTopology.Excision.TorusExcision.Double`: the manifold, with the parts that are the two
  cobordisms.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FarTopology.Excision.TorusExcision

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- The double covering `u ↦ (u + u⁻¹) / 2` of the plane of times and heights, branched over the
times `-1` and `1`. -/
def doublePlane (u : ℂ) : ℂ := (u + u⁻¹) / 2

/-- The line times `Y` without the slits over the tori at the times from `-1` to `1`. -/
def unslit (D : TorusExcision X X') : Set (ℝ × X.Y) := {p | p.2 ∈ D.tori → 1 < |p.1|}

/-- The manifold of the composite: the line times `Y`, slit and joined along the slits. -/
structure DoubleSpace (D : TorusExcision X X') where
  /-- The manifold. -/
  V : Type
  [topologicalSpace : TopologicalSpace V]
  [t2Space : T2Space V]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 4)) V]
  [isManifold : IsManifold (𝓡 4) ∞ V]
  /-- The line times `Y` without the slits. -/
  body : ℝ × X.Y → V
  /-- The torus times the punctured plane. -/
  ring : (Circle × Circle) × ℂ → V
  /-- The time. -/
  time : V → ℝ
  injOn_body : InjOn body D.unslit
  isLocalDiffeomorphOn_body :
    IsLocalDiffeomorphOn (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) ∞ body D.unslit
  injOn_ring : InjOn ring {p | p.2 ≠ 0}
  isLocalDiffeomorphOn_ring :
    IsLocalDiffeomorphOn (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ ring {p | p.2 ≠ 0}
  cover : body '' D.unslit ∪ ring '' {p | p.2 ≠ 0} = univ
  /-- Outside the unit circle the ring lies in the first collar, inside in the second. -/
  ring_eq : ∀ θ u, u ≠ 0 → ‖u‖ ≠ 1 →
    ring (θ, u) = body ((doublePlane u).re,
      D.collar (if 1 < ‖u‖ then 0 else 1) (θ, (doublePlane u).im))
  ring_notMem : ∀ θ u, ‖u‖ = 1 → ring (θ, u) ∉ body '' D.unslit
  contMDiff_time : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ time
  time_body : ∀ p ∈ D.unslit, time (body p) = p.1
  time_ring : ∀ θ u, u ≠ 0 → time (ring (θ, u)) = (doublePlane u).re
  isCompact_time : ∀ a b, IsCompact (time ⁻¹' Icc a b)

instance (P : D.DoubleSpace) : TopologicalSpace P.V := P.topologicalSpace

instance (P : D.DoubleSpace) : T2Space P.V := P.t2Space

instance (P : D.DoubleSpace) : ChartedSpace (EuclideanSpace ℝ (Fin 4)) P.V := P.chartedSpace

instance (P : D.DoubleSpace) : IsManifold (𝓡 4) ∞ P.V := P.isManifold

namespace DoubleSpace

variable (P : D.DoubleSpace)

/-- The surface, the line times the link. -/
def surface : Set P.V := P.body '' (univ ×ˢ X.link)

/-- The surface dual to `w₂`: the line times `ω` off the slits, and a punctured plane over each
of the points of the torus where `ω` crosses. -/
def curve : Set P.V :=
  P.body '' (D.unslit ∩ univ ×ˢ X.curve) ∪ P.ring '' ((D.feet : Set (Circle × Circle)) ×ˢ {0}ᶜ)

end DoubleSpace

/-- The composite of the standard cobordisms `S` and `S'`. -/
structure Double (S : D.StandardCobordism) (S' : D.symm.StandardCobordism) extends
    DoubleSpace D where
  /-- The first cobordism is the part with negative time. -/
  early : S.W → V
  /-- The second one is the part with positive time. -/
  late : S'.W → V
  /-- The change of time. -/
  clock : ℝ → ℝ
  strictMono_clock : StrictMono clock
  clock_of_nonpos : ∀ s ≤ 0, clock s = s - 1
  clock_of_one_le : ∀ s, 1 ≤ s → clock s = -(1 + s)⁻¹
  isLocalDiffeomorph_early : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ early
  injective_early : Function.Injective early
  range_early : range early = {v | time v < 0}
  early_body : ∀ s, ∀ y ∉ D.tori, early (S.body (s, y)) = body (clock s, y)
  early_neck : ∀ θ z, ∃ u ≠ 0, early (S.neck (θ, z)) = ring (θ, u)
  isLocalDiffeomorph_late : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ late
  injective_late : Function.Injective late
  range_late : range late = {v | 0 < time v}
  late_body : ∀ s, ∀ y ∉ D.symm.tori,
    late (S'.body (s, y)) = body (-clock (-s), D.uncut y)
  late_neck : ∀ θ z, ∃ u ≠ 0, late (S'.neck (θ, z)) = ring (θ, u)

end FarTopology.Excision.TorusExcision
