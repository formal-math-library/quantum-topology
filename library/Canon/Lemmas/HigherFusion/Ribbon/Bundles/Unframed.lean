import Canon.Lemmas.HigherFusion.Ribbon.Bundles.PullBack

/-!
# Constructible bundles of manifolds with walls

A manifold with walls is a stratified space whose strata are the walls and their complement.  A
constructible bundle over the `n`-simplex with such fibres is given by the unzips of the closures of
its strata, families of manifolds with walls over cubes, and by the link maps.  Over each stratum
the bundle is a fibre bundle.  The link maps are proper, and they are submersions onto the strata.

## Main definitions

* `HigherFusion.WalledFamily Q`: the families of manifolds with walls.
* `HigherFusion.WalledFamily.tangent`: the tangent spaces of the strata of their members.
* `HigherFusion.WalledBundle P n`: the families of constructible bundles over the `n`-simplex.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (face lower)

variable {P Q Q' R R' : ParameterSpace} {n : ℕ}

/-- A family over the parameters `Q` of manifolds with walls in a space `ℝ^N`. -/
@[ext]
structure WalledFamily (Q : ParameterSpace) where
  /-- The dimension of the space that contains the manifolds. -/
  dim : ℕ
  /-- The points of the manifolds. -/
  space : Set (Q.Points dim)
  /-- The points of the walls. -/
  wall : Set (Q.Points dim)

namespace WalledFamily

/-- The family with a linear map to `ℝ³` at every point. -/
abbrev withFrame (W : WalledFamily Q) (A : Q.Points W.dim → Matrix (Fin 3) (Fin W.dim) ℝ) :
    FramedFamily Q where
  dim := W.dim
  space := W.space
  wall := W.wall
  frame := A

/-- The family consists of manifolds with walls, smoothly over the set `B` of parameters. -/
structure IsManifold (W : WalledFamily Q) (B : Set Q.Point) : Prop where
  exists_isChartAt : ∀ w ∈ W.space, ∃ m φ κ, (W.withFrame 0).IsChartAt B w m φ κ
  subset : W.wall ⊆ W.space

/-- The points in the stratum of the point `w` of a member of the family: the walls or their
complement. -/
def stratum (W : WalledFamily Q) (w : Q.Points W.dim) : Set (Fin W.dim → ℝ) :=
  {y | (y, w.2) ∈ W.space ∧ ((y, w.2) ∈ W.wall ↔ w ∈ W.wall)}

/-- The tangent space at a point of its stratum. -/
def tangent (W : WalledFamily Q) (w : Q.Points W.dim) : Set (Fin W.dim → ℝ) :=
  tangentConeAt ℝ (W.stratum w) w.1

/-- The conditions on a map `f` from the part of the family `W` over the parameters in `C` to the
family `W'`, over the map `ρ` of the parameters: it is smooth and takes walls to walls. -/
structure IsSmoothMap (W : WalledFamily Q) (W' : WalledFamily Q') (ρ : Q.Point → Q'.Point)
    (C : Set Q.Point) (f : Q.Points W.dim → Fin W'.dim → ℝ) : Prop where
  eq_zero : ∀ w, ¬(w ∈ W.space ∧ w.2 ∈ C) → f w = 0
  mapsTo : ∀ w ∈ W.space, w.2 ∈ C → (f w, ρ w.2) ∈ W'.space
  mapsTo_wall : ∀ w ∈ W.wall, w.2 ∈ C → (f w, ρ w.2) ∈ W'.wall
  contDiffOn : ContDiffOn ℝ ∞ (fun v => f (Q.ofVec v)) (Q.ofVec ⁻¹' {w ∈ W.space | w.2 ∈ C})

/-- The conditions on a link map: it is smooth and proper, takes walls to walls, and its derivative
takes the tangent space of a stratum onto that of the stratum of the image. -/
structure IsLinkMap (W : WalledFamily Q) (W' : WalledFamily Q') (ρ : Q.Point → Q'.Point)
    (C : Set Q.Point) (f : Q.Points W.dim → Fin W'.dim → ℝ) : Prop
    extends IsSmoothMap W W' ρ C f where
  submersion : ∀ w ∈ W.space, w.2 ∈ C → ∃ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ),
    HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1 ∧
      W'.tangent (f w, ρ w.2) ⊆ L '' W.tangent w
  proper : ∀ K ⊆ {z : Q.Points W'.dim | (z.1, ρ z.2) ∈ W'.space ∧ z.2 ∈ C}, IsCompact K →
    IsCompact {w ∈ W.space | w.2 ∈ C ∧ (f w, w.2) ∈ K}

end WalledFamily

/-- The manifolds with walls of a family of framed ones. -/
abbrev FramedFamily.shape (W : FramedFamily Q) : WalledFamily Q where
  dim := W.dim
  space := W.space
  wall := W.wall

/-- A family over `P` of constructible bundles over the `n`-simplex, of manifolds with walls.  The
unzip of the closure of the stratum `j` is a family of manifolds with walls over the cube; over the
stratum it is a fibre bundle.  Over the face towards a lower stratum `i` the link map leads to the
unzip of its closure. -/
@[ext]
structure WalledBundle (P : ParameterSpace) (n : ℕ) where
  /-- The unzips of the closures of the strata. -/
  unzip : ∀ j : Fin (n + 1), WalledFamily (P.prod (cube j))
  /-- The link maps, for `i ≤ j`. -/
  link : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (unzip j).dim →
    Fin (unzip i).dim → ℝ
  isManifold : ∀ j, (unzip j).IsManifold (overCube P j)
  isFibreBundle : ∀ j, ((unzip j).withFrame 0).IsFibreBundle (overStratum P j)
  isLinkMap : ∀ (i j : Fin (n + 1)) (h : i ≤ j), (unzip j).IsLinkMap (unzip i)
    (Prod.map id (lower h)) {b | b.2 ∈ face i j} (link i j h)
  refl : ∀ j, ∀ w ∈ (unzip j).space, link j j le_rfl w = w.1
  trans : ∀ (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k), ∀ w ∈ (unzip k).space,
    w.2.2 ∈ face i k → w.2.2 ∈ face j k →
      link i j h (link j k h' w, w.2.1, lower h' w.2.2) = link i k (h.trans h') w

namespace WalledBundle

/-- A chain of `q` isomorphisms of families of constructible bundles over the `n`-simplex: the maps
of the unzips, between any two bundles of the chain. -/
@[ext]
structure Chain (P : ParameterSpace) (q n : ℕ) where
  /-- The bundles. -/
  bundle : Fin (q + 1) → WalledBundle P n
  /-- The isomorphisms of the unzips. -/
  iso : ∀ (a b : Fin (q + 1)) (j : Fin (n + 1)), (P.prod (cube j)).Points ((bundle a).unzip j).dim →
    Fin ((bundle b).unzip j).dim → ℝ
  isSmoothMap : ∀ a b j, ((bundle a).unzip j).IsSmoothMap ((bundle b).unzip j) id (overCube P j)
    (iso a b j)
  refl : ∀ a j, ∀ w ∈ ((bundle a).unzip j).space, iso a a j w = w.1
  trans : ∀ a b c j, ∀ w ∈ ((bundle a).unzip j).space, iso b c j (iso a b j w, w.2) = iso a c j w
  link : ∀ a b (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ ((bundle a).unzip j).space, w.2.2 ∈ face i j →
    (bundle b).link i j h (iso a b j w, w.2) =
      iso a b i ((bundle a).link i j h w, w.2.1, lower h w.2.2)

end WalledBundle

end HigherFusion

end
