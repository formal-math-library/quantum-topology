/-
Surface bundles over the pair of pants with given monodromies.
-/
import Canon.Lemmas.PlanarDomain.Orientation
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Surface bundles over the pair of pants

The pair of pants is the closed disc of radius `3` in the complex plane without the open discs of
radius `1 / 2` about `-1` and `1`.  A bundle over it with fibre a closed oriented surface `F` is
given, up to isomorphism, by its two monodromies, the homeomorphisms of the fibre over the origin
obtained by moving it once counterclockwise round each of the two holes.

## Main definitions

* `FurtherNotions.PantsBundle.pants`: the pair of pants.
* `FurtherNotions.PantsBundle.IsMonodromy e c f`: the monodromy round the hole at `c`.
* `FurtherNotions.PantsBundle.IsOrientedTrivialization oF oE e`: the trivialisation is compatible with
  the smooth structures and the orientations.
* `FurtherNotions.PantsBundle.IsPantsBundle oF oE p f h`: the oriented 4-manifold is the bundle over
  the pair of pants with fibre the oriented surface and monodromies `f` and `h`.
-/

open scoped Manifold ContDiff
open Set Bundle
open PlanarDomain (planeOrientation)

noncomputable section

namespace FurtherNotions.PantsBundle

/-- The **pair of pants**: the closed disc of radius `3` about the origin of the complex plane
without the open discs of radius `1 / 2` about `-1` and `1`. -/
def pants : Set ℂ := {z | ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖}

/-- The origin, a point of the pair of pants. -/
def origin : pants := ⟨0, by norm_num [pants]⟩

variable {F : Type} [TopologicalSpace F] {E : Type} [TopologicalSpace E] {p : E → pants}

/-- The map `f` of the fibre is the **monodromy round the hole at `c`**, for `c = -1` or `c = 1`:
the fibre over the origin, with the coordinate of the trivialisation `e`, is moved by embeddings
into the fibres over the circle about `c` through the origin, once counterclockwise, and comes back
to itself by `f`. -/
def IsMonodromy (e : Trivialization F p) (c : ℂ) (f : F → F) : Prop :=
  ∃ L : C(unitInterval × F, E),
    (∀ t y, (p (L (t, y)) : ℂ) = c * (1 - Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I))) ∧
      (∀ t, Function.Injective fun y => L (t, y)) ∧
      (∀ y, (e (L (0, y))).2 = y) ∧ ∀ y, (e (L (1, y))).2 = f y

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) 1 F]
  [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) 1 E]

/-- The trivialisation `e` is **smooth and preserves the orientation**, that of the base followed by
that of the fibre: this is so for the map to the product of the plane with the fibre, whose first
component is the projection and whose second one is the coordinate of `e`. -/
def IsOrientedTrivialization (oF : Manifold.Orientation (𝓡 2) F)
    (oE : Manifold.Orientation (𝓡∂ 4) E) (e : Trivialization F p) : Prop :=
  ∀ x, p x ∈ e.baseSet →
    ContMDiffAt (𝓡∂ 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (fun y => ((p y : ℂ), (e y).2)) x ∧
      oE.PreservesAt (planeOrientation.prod oF) (fun y => ((p y : ℂ), (e y).2)) x

/-- The oriented 4-manifold `E` is, by the projection `p`, a **surface bundle over the pair of
pants with monodromies `f` and `h`** round the holes at `-1` and `1` and with fibre the oriented
surface `F`: the projection is locally trivial with fibre `F`, and for the coordinate of a
trivialisation over a neighbourhood of the origin the orientation of `E` along the fibre over the
origin is that of the base followed by that of the fibre. -/
structure IsPantsBundle (oF : Manifold.Orientation (𝓡 2) F) (oE : Manifold.Orientation (𝓡∂ 4) E)
    (p : E → pants) (f h : F → F) : Prop where
  /-- The projection is locally trivial. -/
  exists_trivialization : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet
  /-- The orientation and the monodromies. -/
  exists_isMonodromy : ∃ e : Trivialization F p, origin ∈ e.baseSet ∧
    (∀ x, p x = origin →
      oE.PreservesAt (planeOrientation.prod oF) (fun y => ((p y : ℂ), (e y).2)) x) ∧
    IsMonodromy e (-1) f ∧ IsMonodromy e 1 h

end FurtherNotions.PantsBundle
