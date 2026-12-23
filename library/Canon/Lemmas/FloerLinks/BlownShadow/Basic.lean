/-
Shadows with the crossing points blown up to ladders.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.FloerLinks.FlatMap.UprightBindings

/-!
# Blown shadows

The shadow of a cobordism with fixed crossing points in the plane and time carries one foam for
each state: every crossing line is replaced by the ladder of the state times the interval, the
four branches at the crossing running into the four outer corners of the ladder.  A chain map is
shaped like the shadow when its foam at each state is homeomorphic to this model, as the charts
of its two ends say on the two planes.

## Main definitions

* `FloerLinks.BlownShadow.Base`: crossing points with branches and radii.
* `FloerLinks.BlownShadow.lift`: the height over the branches that separates them.
* `FloerLinks.BlownShadow.IsBased`: a drawing has these crossings and branches.
* `FloerLinks.BlownShadow.modelSet`: the model of a state.
* `FloerLinks.BlownShadow.IsShapedMap`: a chain map shaped like a shadow.
-/

noncomputable section

open GlFoam FoamCat Set
open scoped Manifold

namespace FloerLinks.BlownShadow

open Trace

/-- The plane, time, and a coordinate for each of the eight points of a ladder. -/
abbrev Space : Type := Trace.Space × (Fin 8 → ℝ)

/-- The point of the model ladder that stands for a point of a ladder. -/
def corner (i : Fin 8) : Fin 8 → ℝ := Pi.single i 1

/-- The outer corners of a ladder: the tails of its left and right strands, then their heads. -/
def outer : Finset (Fin 8) := {0, 1, 2, 3}

/-- The point at height `z` over a point of the plane and the model ladder. -/
def endPoint (z : ℝ) (a : (ℝ × ℝ) × (Fin 8 → ℝ)) : Space := ((a.1, z), a.2)

/-- Crossing points, each with four branches and a radius. -/
structure Base (m : ℕ) where
  /-- The crossing points. -/
  point : Fin m → ℝ × ℝ
  /-- The branch that runs into an outer corner, without the crossing point. -/
  arc : Fin m → Fin 8 → Set (ℝ × ℝ)
  /-- The radius inside which the branches are pulled apart. -/
  radius : Fin m → ℝ

variable {m : ℕ} (B : Base m)

/-- The branches are separate, closed with their points, and miss the points. -/
structure Base.IsClear : Prop where
  /-- The radii are positive. -/
  radius_pos : ∀ c, 0 < B.radius c
  /-- The points are distinct. -/
  point_injective : Function.Injective B.point
  /-- No point is on a branch. -/
  point_not_mem : ∀ c c', ∀ g ∈ outer, B.point c ∉ B.arc c' g
  /-- Branches are disjoint. -/
  disjoint : ∀ c c', ∀ g ∈ outer, ∀ g' ∈ outer, (c, g) ≠ (c', g') →
    Disjoint (B.arc c g) (B.arc c' g')
  /-- A branch with its point is closed. -/
  isClosed : ∀ c, ∀ g ∈ outer, IsClosed (insert (B.point c) (B.arc c g))

open Classical in
/-- The height over the plane: towards the outer corner along each branch, zero away from the
points. -/
def lift (a : ℝ × ℝ) : Fin 8 → ℝ :=
  ∑ c, ∑ g ∈ outer,
    (if a ∈ B.arc c g then max 0 (1 - dist a (B.point c) / B.radius c) else 0) • corner g

/-- Where nothing is allowed to move: the two planes and the discs about the points. -/
def baseRim : Set Trace.Space :=
  {x | x.2 = 0 ∨ x.2 = 1 ∨ ∃ c, dist x.1 (B.point c) ≤ B.radius c}

/-- The point at which the segments of a crossing meet. -/
def crossPoint (D : DrawnDiagram) (c : Fin D.numCrossings) : ℝ × ℝ :=
  (Placement.exists_crossPoint (D := D) c).choose

/-- It is on both segments. -/
theorem isCrossPoint_crossPoint (D : DrawnDiagram) (c : Fin D.numCrossings) :
    Placement.IsCrossPoint D c (crossPoint D c) :=
  (Placement.exists_crossPoint (D := D) c).choose_spec.1

variable (D : DrawnDiagram) (σ : Fin D.numCrossings ≃ Fin m) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))

/-- The drawing `h` of `D` has the crossing points of the base, the crossing `c` that of `σ c`,
its strands start along the branches, and its picture has nothing else near the points. -/
structure IsBased : Prop where
  /-- Crossings go to the points. -/
  point : ∀ c, h (crossPoint D c) = B.point (σ c)
  /-- Strands start along their branches. -/
  germ : ∀ c, ∀ g ∈ outer, ∃ s₀ > 0, ∀ s ∈ Ioc (0 : ℝ) s₀,
    h (AffineMap.lineMap (crossPoint D c) (D.node c g) s) ∈ B.arc (σ c) g
  /-- Near a point there are only its branches. -/
  near : ∀ q ∈ diagramSupport D, ∀ i, dist (h q) (B.point i) ≤ B.radius i →
    h q = B.point i ∨ ∃ g ∈ outer, h q ∈ B.arc i g

/-- The half strand from the crossing point to an outer corner, in the model. -/
def strandLift (c : Fin D.numCrossings) (g : Fin 8) (s : ℝ) : (ℝ × ℝ) × (Fin 8 → ℝ) :=
  (h (AffineMap.lineMap (crossPoint D c) (D.node c g) s),
    if s = 0 then corner g else lift B (h (AffineMap.lineMap (crossPoint D c) (D.node c g) s)))

/-- A segment of a ladder in the model: half a strand and an edge of the model ladder at the outer
segments, an edge of the model ladder at the inner ones. -/
def pieceLift (c : Fin D.numCrossings) (k : Fin 8) (s : ℝ) : (ℝ × ℝ) × (Fin 8 → ℝ) :=
  if ladderSource k ∈ outer then
    if s ≤ 1 / 2 then strandLift B D h c (ladderSource k) (1 - 2 * s)
    else (B.point (σ c),
      AffineMap.lineMap (corner (ladderSource k)) (corner (ladderTarget k)) (2 * s - 1))
  else if ladderTarget k ∈ outer then
    if s ≤ 1 / 2 then (B.point (σ c),
      AffineMap.lineMap (corner (ladderSource k)) (corner (ladderTarget k)) (2 * s))
    else strandLift B D h c (ladderTarget k) (2 * s - 1)
  else (B.point (σ c), AffineMap.lineMap (corner (ladderSource k)) (corner (ladderTarget k)) s)

/-- `ι` takes the web of the state `r` into the model: plain segments by the chart and the height,
ladders as `pieceLift` says. -/
structure IsEndLift (r : D.State) (ι : ℝ × ℝ → (ℝ × ℝ) × (Fin 8 → ℝ)) : Prop where
  /-- Plain segments. -/
  plain : ∀ q ∈ plainSupport D, ι q = (h q, lift B (h q))
  /-- The segments of a ladder that are present. -/
  piece : ∀ c k, D.pieceThickness r (.inr (c, k)) ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
    ι (AffineMap.lineMap (D.node c (ladderSource k)) (D.node c (ladderTarget k)) s) =
      pieceLift B D σ h c k s

variable (S : Set Trace.Space) (v : Fin m → ℕ)

/-- The model of a state: the shadow away from the points under its height, and over each point
the ladder with rung `v c` times the interval. -/
def modelSet : Set Space :=
  {x | x.1 ∈ S ∧ x.1.1 ∉ range B.point ∧ x.2 = lift B x.1.1} ∪
    {x | ∃ c, x.1.1 = B.point c ∧ x.1.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ k, ladderLabel 1 1 (v c) k ≠ 0 ∧
      x.2 ∈ segment ℝ (corner (ladderSource k)) (corner (ladderTarget k))}

/-- The lines over the two vertices of the ladders that have them. -/
def nodeSet : Set Space :=
  {x | x.1.2 ∈ Ioo (0 : ℝ) 1 ∧ ∃ c, v c = 1 ∧ x.1.1 = B.point c ∧
    (x.2 = corner 4 ∨ x.2 = corner 7)}

variable {N : ℕ} {A C : DrawnLink}

/-- The foam is the model of the state: a homeomorphism onto it keeps the planes, is the lift of
the two charts there, and takes bindings to the lines over the vertices. -/
structure IsFoamShape (σ : Fin A.diagram.numCrossings ≃ Fin m)
    (τ : Fin C.diagram.numCrossings ≃ Fin m) (r : A.diagram.State) (r' : C.diagram.State)
    (W : FoamBetween (A.diagram.resolution r) (C.diagram.resolution r')) : Prop where
  /-- No decorations. -/
  undecorated : IsUndecorated W
  /-- A facet that misses the lower web has thickness one. -/
  thin : ∀ t, (∃ e, W.toFoam.facet t = W.toFoam.facet (W.bottomSide e).1) ∨
    W.thickness (W.toFoam.facet t) = 1
  /-- The homeomorphism. -/
  exists_map : ∃ e : Trace.Space → Space, ContinuousOn e (foamSupport W) ∧
    InjOn e (foamSupport W) ∧ e '' foamSupport W = modelSet B S (fun i => r (σ.symm i)) ∧
    (∀ x ∈ foamSupport W, ((e x).1.2 = 0 ↔ x.2 = 0) ∧ ((e x).1.2 = 1 ↔ x.2 = 1)) ∧
    (∃ ι, IsEndLift B A.diagram σ A.chart r ι ∧
      ∀ q ∈ webSupport (A.diagram.resolution r), e (q, 0) = endPoint 0 (ι q)) ∧
    (∃ ι, IsEndLift B C.diagram τ C.chart r' ι ∧
      ∀ q ∈ webSupport (C.diagram.resolution r'), e (q, 1) = endPoint 1 (ι q)) ∧
    ∀ x, IsBindingPoint W.vertex x → e x ∈ nodeSet B (fun i => r (σ.symm i))

/-- The chain map is shaped like the shadow: between states that differ at some point it is zero,
between others a foam that is the model, with the sign of renumbering. -/
structure IsShapedMap (σ : Fin A.diagram.numCrossings ≃ Fin m)
    (τ : Fin C.diagram.numCrossings ≃ Fin m) {d : ℤ}
    (F : GradedChainMap N A.diagram C.diagram d) : Prop where
  /-- Other states do not occur. -/
  component_eq_zero : ∀ (r : A.diagram.State) (r' : C.diagram.State),
    (∃ i, (r (σ.symm i) : ℕ) ≠ r' (τ.symm i)) → F.component r r' = 0
  /-- The foams. -/
  component_eq : ∀ (r : A.diagram.State) (r' : C.diagram.State),
    (∀ i, (r (σ.symm i) : ℕ) = r' (τ.symm i)) →
    ∃ W : FoamBetween (A.diagram.resolution r) (C.diagram.resolution r'),
      F.component r r' = renumberSign (σ.trans τ.symm) r • StateSpace.foamMap N ℤ W ∧
      IsFoamShape B S σ τ r r' W

end FloerLinks.BlownShadow

end
