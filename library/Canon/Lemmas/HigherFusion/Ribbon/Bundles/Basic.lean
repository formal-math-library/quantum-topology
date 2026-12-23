import Canon.Lemmas.HigherFusion.Ribbon.Strata.Basic

/-!
# Constructible bundles of solidly framed manifolds with walls

Let `W` be a family of manifolds with walls, in `ℝ^N`, over a part of a space of parameters.  The
manifolds have dimension three and their walls dimension two; a manifold may also be a wall alone.
A solid framing of `W` takes every tangent space injectively to `ℝ³`, and a framed map has a
homotopy of frames from its derivative to the identity.

A constructible bundle over the `n`-simplex is given by the unzips of the closures of its strata,
which are such families over cubes.  Over each stratum the bundle is a fibre bundle.  The link maps
are proper, off the walls they are local diffeomorphisms, and onto the walls they are submersions.

## Main definitions

* `HigherFusion.FramedFamily Q`: the families of framed manifolds with walls.
* `HigherFusion.ConstructibleBundle P n`: the families of constructible bundles over the
  `n`-simplex.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

namespace ParameterSpace

/-- The points of `ℝ^N` with a parameter. -/
abbrev Points (Q : ParameterSpace) (N : ℕ) : Type := (Fin N → ℝ) × Q.Point

/-- The coordinates of a point with a parameter. -/
def toVec (Q : ParameterSpace) {N : ℕ} (x : Q.Points N) : (Fin N → ℝ) × Q.Vec := (x.1, Q.vec x.2)

/-- The point under a vector. -/
def ofVec (Q : ParameterSpace) {N : ℕ} (v : (Fin N → ℝ) × Q.Vec) : Q.Points N :=
  (v.1, Q.retract v.2)

/-- A function on a set of points with parameters is smooth if it extends near every point to a
smooth function of an open set. -/
def IsSmoothOn (Q : ParameterSpace) {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Q.Points N → F) (S : Set (Q.Points N)) : Prop :=
  ∀ x ∈ S, ∃ g : (Fin N → ℝ) × Q.Vec → F, (∀ᶠ v in 𝓝 (Q.toVec x), ContDiffAt ℝ ∞ g v) ∧
    ∀ᶠ y in 𝓝[S] x, f y = g (Q.toVec y)

end ParameterSpace

variable {P Q Q' : ParameterSpace} {n : ℕ}

/-- The heights in the standard manifolds with a wall, and in their walls: there is no wall, there
is a wall inside, the wall is the lower or the upper end, or it is all of the manifold. -/
def wallModels : Set (Set ℝ × Set ℝ) :=
  {(univ, ∅), (univ, {0}), (Ici 0, {0}), (Iic 0, {0}), ({0}, {0})}

/-- A family over the parameters `Q` of manifolds with walls in a space `ℝ^N`, with a linear map to
`ℝ³` at every point. -/
@[ext]
structure FramedFamily (Q : ParameterSpace) where
  /-- The dimension of the space that contains the manifolds. -/
  dim : ℕ
  /-- The points of the manifolds. -/
  space : Set (Q.Points dim)
  /-- The points of the walls. -/
  wall : Set (Q.Points dim)
  /-- The solid framing: a linear map to `ℝ³` at every point. -/
  frame : Q.Points dim → Matrix (Fin 3) (Fin dim) ℝ

namespace FramedFamily

/-- Near the point `w` the family is, over the set `B` of parameters, the image of a standard
manifold with a wall under the parametrisation `κ`, which has the left inverse `φ`. -/
structure IsChartAt (W : FramedFamily Q) (B : Set Q.Point) (w : Q.Points W.dim) (m : Set ℝ × Set ℝ)
    (φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ) (κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ) :
    Prop where
  mem_wallModels : m ∈ wallModels
  contDiffAt : ∀ᶠ v in 𝓝 (Q.toVec w), ContDiffAt ℝ ∞ φ v
  contDiffAt_symm : ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), ContDiffAt ℝ ∞ κ y
  left_inv : ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), φ (κ y, y.2) = y.1
  mem_space : ∀ᶠ z in 𝓝 w, z ∈ W.space ↔
    z.2 ∈ B ∧ φ (Q.toVec z) 2 ∈ m.1 ∧ κ (φ (Q.toVec z), Q.vec z.2) = z.1
  mem_wall : ∀ᶠ z in 𝓝 w, z ∈ W.wall ↔ z ∈ W.space ∧ φ (Q.toVec z) 2 ∈ m.2

/-- The tangent space at a point of the manifold that contains it. -/
def tangent (W : FramedFamily Q) (w : Q.Points W.dim) : Set (Fin W.dim → ℝ) :=
  tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1

/-- The image in `ℝ³` of the tangent plane of the wall at a point. -/
def wallPlane (W : FramedFamily Q) (w : Q.Points W.dim) : Set (Fin 3 → ℝ) :=
  (W.frame w *ᵥ ·) '' tangentConeAt ℝ {y | (y, w.2) ∈ W.wall} w.1

/-- The family consists of manifolds with walls, smoothly over the set `B` of parameters, and the
solid framing is continuous and takes the tangent spaces injectively to `ℝ³`. -/
structure IsManifold (W : FramedFamily Q) (B : Set Q.Point) : Prop where
  exists_isChartAt : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt B w m φ κ
  subset : W.wall ⊆ W.space
  continuousOn : ContinuousOn W.frame W.space
  injOn : ∀ w ∈ W.space, InjOn (W.frame w *ᵥ ·) (W.tangent w)
  eq_zero : ∀ w ∉ W.space, W.frame w = 0

/-- A family of manifolds lies over its parameters. -/
theorem IsManifold.mem_base {W : FramedFamily Q} {B : Set Q.Point} (hW : W.IsManifold B)
    {w : Q.Points W.dim} (hw : w ∈ W.space) : w.2 ∈ B :=
  have ⟨_, _, _, h⟩ := hW.exists_isChartAt w hw
  (h.mem_space.self_of_nhds.1 hw).1

/-- The family is a fibre bundle over the set `B` of parameters: near every parameter it is the
product with the fibre. -/
def IsFibreBundle (W : FramedFamily Q) (B : Set Q.Point) : Prop :=
  ∀ b ∈ B, ∃ O ∈ 𝓝 b, ∃ τ σ : Q.Points W.dim → Fin W.dim → ℝ,
    Q.IsSmoothOn τ {w ∈ W.space | w.2 ∈ O ∩ B} ∧
      Q.IsSmoothOn σ {w | (w.1, b) ∈ W.space ∧ w.2 ∈ O ∩ B} ∧
        (∀ w ∈ W.space, w.2 ∈ O ∩ B → (τ w, b) ∈ W.space ∧ σ (τ w, w.2) = w.1 ∧
          ((τ w, b) ∈ W.wall ↔ w ∈ W.wall)) ∧
            ∀ w, (w.1, b) ∈ W.space → w.2 ∈ O ∩ B → (σ w, w.2) ∈ W.space ∧ τ (σ w, w.2) = w.1

/-- The conditions on a map `f` from the part of the family `W` over the parameters in `C` to the
family `W'`, over the map `ρ` of the parameters, and on its homotopy of frames `F`.  The homotopy
leads from the derivative of `f`, in terms of the frames, to the identity, with positive determinant
after time zero.  Where the derivative is singular its image is the tangent plane of a wall, and
walls lie over walls, which they meet transversally.  The map is proper. -/
structure IsFramedMap (W : FramedFamily Q) (W' : FramedFamily Q') (ρ : Q.Point → Q'.Point)
    (C : Set Q.Point) (f : Q.Points W.dim → Fin W'.dim → ℝ)
    (F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  eq_zero : ∀ w, ¬(w ∈ W.space ∧ w.2 ∈ C) → f w = 0 ∧ F w = 0
  mapsTo : ∀ w ∈ W.space, w.2 ∈ C → (f w, ρ w.2) ∈ W'.space
  contDiffOn : ContDiffOn ℝ ∞ (fun v => f (Q.ofVec v)) (Q.ofVec ⁻¹' {w ∈ W.space | w.2 ∈ C})
  continuousOn : ContinuousOn (fun z : Q.Points W.dim × unitInterval => F z.1 z.2)
    ({w ∈ W.space | w.2 ∈ C} ×ˢ univ)
  hasFDerivWithinAt : ∀ w ∈ W.space, w.2 ∈ C → ∃ L : (Fin W.dim → ℝ) →L[ℝ] (Fin W'.dim → ℝ),
    HasFDerivWithinAt (fun y => f (y, w.2)) L {y | (y, w.2) ∈ W.space} w.1 ∧
      ∀ v ∈ W.tangent w, W'.frame (f w, ρ w.2) *ᵥ L v = F w 0 *ᵥ (W.frame w *ᵥ v)
  det_pos : ∀ w ∈ W.space, w.2 ∈ C → ∀ t, 0 < t → 0 < (F w t).det
  frame_one : ∀ w ∈ W.space, w.2 ∈ C → F w 1 = 1
  singular : ∀ w ∈ W.space, w.2 ∈ C → (F w 0).det = 0 → (f w, ρ w.2) ∈ W'.wall ∧
    range (F w 0 *ᵥ ·) = W'.wallPlane (f w, ρ w.2)
  wall : ∀ w ∈ W.wall, w.2 ∈ C → (f w, ρ w.2) ∈ W'.wall ∧
    (F w 0 *ᵥ ·) '' W.wallPlane w = W'.wallPlane (f w, ρ w.2)
  proper : ∀ K ⊆ {z : Q.Points W'.dim | (z.1, ρ z.2) ∈ W'.space ∧ z.2 ∈ C}, IsCompact K →
    IsCompact {w ∈ W.space | w.2 ∈ C ∧ (f w, w.2) ∈ K}

/-- An isomorphism of the parts over `C` of two families, with its homotopy of frames and the
inverses of both. -/
@[ext]
structure Iso (W W' : FramedFamily Q) (C : Set Q.Point) where
  /-- The isomorphism. -/
  hom : Q.Points W.dim → Fin W'.dim → ℝ
  /-- Its homotopy of frames. -/
  homFrame : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  /-- The inverse. -/
  inv : Q.Points W'.dim → Fin W.dim → ℝ
  /-- Its homotopy of frames. -/
  invFrame : Q.Points W'.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isFramedMap_hom : W.IsFramedMap W' id C hom homFrame
  isFramedMap_inv : W'.IsFramedMap W id C inv invFrame
  hom_inv : ∀ w ∈ W.space, w.2 ∈ C → inv (hom w, w.2) = w.1 ∧
    ∀ t, invFrame (hom w, w.2) t * homFrame w t = 1
  inv_hom : ∀ w ∈ W'.space, w.2 ∈ C → hom (inv w, w.2) = w.1 ∧
    ∀ t, homFrame (inv w, w.2) t * invFrame w t = 1

/-- The part of a family with its points in the set `S`. -/
abbrev inter (W : FramedFamily Q) (S : Set (Q.Points W.dim)) : FramedFamily Q where
  dim := W.dim
  space := W.space ∩ S
  wall := W.wall ∩ S
  frame := S.indicator W.frame

/-- The family over the parameters `Q'` given by a map to the parameters `Q`. -/
abbrev pull (W : FramedFamily Q) (g : Q'.Point → Q.Point) : FramedFamily Q' where
  dim := W.dim
  space := {x | (x.1, g x.2) ∈ W.space}
  wall := {x | (x.1, g x.2) ∈ W.wall}
  frame x := W.frame (x.1, g x.2)

end FramedFamily

/-- The parameters over the unit cube over the stratum `j`. -/
def overCube (P : ParameterSpace) (j : ℕ) : Set (P.prod (cube j)).Point :=
  {b | ∀ k, b.2 k ∈ Icc 0 1}

/-- The unit cube is closed. -/
theorem isClosed_overCube (P : ParameterSpace) (j : ℕ) : IsClosed (overCube P j) := by
  simp only [overCube, ofPred_forall]
  exact isClosed_iInter fun k => isClosed_Icc.preimage ((continuous_apply k).comp' continuous_snd)

/-- The parameters over the stratum `j` itself. -/
def overStratum (P : ParameterSpace) (j : ℕ) : Set (P.prod (cube j)).Point :=
  {b | ∀ k, b.2 k ∈ Ioc 0 1}

/-- A family over `P` of constructible bundles over the `n`-simplex, of solidly framed manifolds
with walls.  The unzip of the closure of the stratum `j` is a family of manifolds with walls over
the cube; over the stratum it is a fibre bundle.  Over the face towards a lower stratum `i` the link
map leads to the unzip of its closure. -/
@[ext]
structure ConstructibleBundle (P : ParameterSpace) (n : ℕ) where
  /-- The unzips of the closures of the strata. -/
  unzip : ∀ j : Fin (n + 1), FramedFamily (P.prod (cube j))
  /-- The link maps, for `i ≤ j`. -/
  link : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (unzip j).dim →
    Fin (unzip i).dim → ℝ
  /-- Their homotopies of frames. -/
  frame : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (unzip j).dim → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ
  isManifold : ∀ j, (unzip j).IsManifold (overCube P j)
  isFibreBundle : ∀ j, (unzip j).IsFibreBundle (overStratum P j)
  isFramedMap : ∀ (i j : Fin (n + 1)) (h : i ≤ j), (unzip j).IsFramedMap (unzip i)
    (Prod.map id (lower h)) {b | b.2 ∈ face i j} (link i j h) (frame i j h)
  refl : ∀ j, ∀ w ∈ (unzip j).space, link j j le_rfl w = w.1 ∧ ∀ t, frame j j le_rfl w t = 1
  trans : ∀ (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k), ∀ w ∈ (unzip k).space,
    w.2.2 ∈ face i k → w.2.2 ∈ face j k →
      link i j h (link j k h' w, w.2.1, lower h' w.2.2) = link i k (h.trans h') w ∧
        ∀ t, frame i j h (link j k h' w, w.2.1, lower h' w.2.2) t * frame j k h' w t =
          frame i k (h.trans h') w t

namespace ConstructibleBundle

/-- The unzips lie over the cubes. -/
theorem mem_overCube {X : ConstructibleBundle P n} {j : Fin (n + 1)}
    {w : (P.prod (cube j)).Points (X.unzip j).dim} (hw : w ∈ (X.unzip j).space) :
    w.2 ∈ overCube P j :=
  (X.isManifold j).mem_base hw

/-- A chain of `q` isomorphisms of families of constructible bundles over the `n`-simplex: the maps
of the unzips, between any two bundles of the chain, with their homotopies of frames. -/
@[ext]
structure Chain (P : ParameterSpace) (q n : ℕ) where
  /-- The bundles. -/
  bundle : Fin (q + 1) → ConstructibleBundle P n
  /-- The isomorphisms of the unzips. -/
  iso : ∀ (a b : Fin (q + 1)) (j : Fin (n + 1)), (P.prod (cube j)).Points ((bundle a).unzip j).dim →
    Fin ((bundle b).unzip j).dim → ℝ
  /-- Their homotopies of frames. -/
  isoFrame : ∀ (a _ : Fin (q + 1)) (j : Fin (n + 1)),
    (P.prod (cube j)).Points ((bundle a).unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isFramedMap : ∀ a b j, ((bundle a).unzip j).IsFramedMap ((bundle b).unzip j) id (overCube P j)
    (iso a b j) (isoFrame a b j)
  refl : ∀ a j, ∀ w ∈ ((bundle a).unzip j).space, iso a a j w = w.1 ∧ ∀ t, isoFrame a a j w t = 1
  trans : ∀ a b c j, ∀ w ∈ ((bundle a).unzip j).space, iso b c j (iso a b j w, w.2) = iso a c j w ∧
    ∀ t, isoFrame b c j (iso a b j w, w.2) t * isoFrame a b j w t = isoFrame a c j w t
  link : ∀ a b (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ ((bundle a).unzip j).space, w.2.2 ∈ face i j →
    (bundle b).link i j h (iso a b j w, w.2) =
        iso a b i ((bundle a).link i j h w, w.2.1, lower h w.2.2) ∧
      ∀ t, (bundle b).frame i j h (iso a b j w, w.2) t * isoFrame a b j w t =
        isoFrame a b i ((bundle a).link i j h w, w.2.1, lower h w.2.2) t *
          (bundle a).frame i j h w t

end ConstructibleBundle

end HigherFusion

end
