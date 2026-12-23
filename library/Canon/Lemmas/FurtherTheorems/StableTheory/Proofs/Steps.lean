/-
Closed four-manifolds over a space and the elementary steps between them.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Bridge.Proofs.SimplyConnectedFour.Conversion

/-!
# Elementary steps between closed four-manifolds over a space

A closed four-manifold over a space `K` comes with a map to `K`.  Two of them differ by a step if
the second one arises from the first one by a surgery on two points or on a circle, the maps to `K`
being homotopic off the places where the manifold changes.  These are the changes of the levels of a
Morse function on a bordism over `K` at critical points of index `1` and `2`; those of index `3` and
`4` are their inverses.

## Main definitions

* `FurtherTheorems.StableTheory.IsTubeExchange`: the exchange of a tube about a `p`-sphere and a tube
  about a `q`-sphere.
* `FurtherTheorems.StableTheory.FourOver`: a closed four-manifold over a space.
* `FurtherTheorems.StableTheory.FourOver.Equiv`: positive diffeomorphisms over the space.
* `FurtherTheorems.StableTheory.IsTubeStep`, `FurtherTheorems.StableTheory.IsPointStep`,
  `FurtherTheorems.StableTheory.IsCircleStep`: the steps.
-/

open Set Function Metric
open HandleCalculus.Wall (ClosedFour CircleModel SphereModel IsExchange circleCore)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The model of a tube about a sphere of dimension `p` with normal planes of dimension
`q + 1`. -/
abbrev TubeModel (p q : ℕ) :=
  sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × EuclideanSpace ℝ (Fin (q + 1))

/-- The core of a tube. -/
def core {p q : ℕ} {Z : ClosedFour} (T : TubeModel p q → Z.carrier) : Set Z.carrier :=
  T '' {x | x.2 = 0}

/-- The tubes `T` about a `p`-sphere in `Z` and `F` about a `q`-sphere in `M` are exchanged by `h`:
off the cores it is a positive diffeomorphism of `Z` onto `M` which sends the point at distance `r`
from `u` in direction `v` to the point at distance `r` from `v` in direction `u`. -/
structure IsTubeExchange (p q : ℕ) (Z M : ClosedFour) (T : TubeModel p q → Z.carrier)
    (F : TubeModel q p → M.carrier) (h : Z.carrier → M.carrier) : Prop where
  isLocalDiffeomorph_source : IsLocalDiffeomorph ((𝓡 p).prod (𝓡 (q + 1))) (𝓡∂ 4) ∞ T
  injective_source : Injective T
  isLocalDiffeomorph_target : IsLocalDiffeomorph ((𝓡 q).prod (𝓡 (p + 1))) (𝓡∂ 4) ∞ F
  injective_target : Injective F
  isLocalDiffeomorphAt : ∀ z ∉ core T, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h z
  preservesAt : ∀ z ∉ core T, Z.orientation.PreservesAt M.orientation h z
  injOn : InjOn h (core T)ᶜ
  image_eq : h '' (core T)ᶜ = (core F)ᶜ
  map_tube : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) (r : ℝ), 0 < r →
      h (T (u, r • (v : EuclideanSpace ℝ (Fin (q + 1))))) =
        F (v, r • (u : EuclideanSpace ℝ (Fin (p + 1))))

/-- A closed oriented four-manifold with a map to the space `K`. -/
structure FourOver (K : Type*) [TopologicalSpace K] where
  /-- The manifold. -/
  space : ClosedFour
  /-- The map to `K`. -/
  map : C(space.carrier, K)

variable {K : Type*} [TopologicalSpace K]

/-- A closed oriented four-manifold charted over `ℝ⁴` with a map to `K`. -/
def FourOver.ofClosed (M : BordismB.ClosedOrientedManifold 4) (f : C(M.carrier, K)) : FourOver K :=
  ⟨SimplyConnectedFour.ofEuclidean M.carrier M.orientation, f⟩

/-- Off the set `S` the map of `A` is homotopic to that of `B` after `h`. -/
def AgreeOff (A B : FourOver K) (h : A.space.carrier → B.space.carrier)
    (S : Set A.space.carrier) : Prop :=
  ∃ H : unitInterval × A.space.carrier → K, ContinuousOn H {p | p.2 ∉ S} ∧
    (∀ z ∉ S, H (0, z) = A.map z) ∧ ∀ z ∉ S, H (1, z) = B.map (h z)

/-- The same four-manifold over `K`: a positive diffeomorphism which carries the map to the map, up
to homotopy. -/
def FourOver.Equiv (A B : FourOver K) : Prop :=
  ∃ φ : A.space.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B.space.carrier,
    A.space.orientation.Preserves B.space.orientation φ ∧ AgreeOff A B φ ∅

/-- The second four-manifold over `K` arises from the first one by an exchange of a tube about a
`p`-sphere for a tube about a `q`-sphere. -/
def IsTubeStep (p q : ℕ) (A B : FourOver K) : Prop :=
  ∃ (T : TubeModel p q → A.space.carrier) (F : TubeModel q p → B.space.carrier)
    (h : A.space.carrier → B.space.carrier),
    IsTubeExchange p q A.space B.space T F h ∧ AgreeOff A B h (core T)

/-- The second four-manifold over `K` is the first one surgered on two points. -/
def IsPointStep (A B : FourOver K) : Prop :=
  IsTubeStep 0 3 A B

/-- The second four-manifold over `K` is the first one surgered on a circle. -/
def IsCircleStep (A B : FourOver K) : Prop :=
  ∃ (T : CircleModel → A.space.carrier) (F : SphereModel → B.space.carrier)
    (h : A.space.carrier → B.space.carrier),
    IsExchange A.space B.space T F h ∧ AgreeOff A B h (circleCore T)

end FurtherTheorems.StableTheory

end
