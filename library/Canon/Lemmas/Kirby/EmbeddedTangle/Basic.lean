/-
Kirby tangles in the cube and their 2-deformations.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Moved
import Canon.Lemmas.Tangle.BendMap
import Canon.Lemmas.Tangle.TransversalEnds

/-!
# Kirby tangles in the cube up to 2-deformation

A Kirby tangle from `E_k` to `E_l` lies in the cube `[0, 1] × [-1, 1] × [0, 1]` and has `k` ends at
the points of `E_k` on the bottom and `l` ends at the points of `E_l` on the top.  It consists of an
undotted tangle with the blackboard framing and of disks, which are spanned by its dotted unknots.
Two Kirby tangles are 2-equivalent when they are related by a finite sequence of 2-deformations: of
ambient isotopies, of pushes of an arc through a disk, of additions and deletions of a dotted unknot
whose disk is pierced by one closed component only, once, together with this component, and of
slides of a component over another one, which is closed.  This is the definition of Beliakova,
Bobtcheva, De Renzi and Piergallini (bbrp-algebraic-presentation-4, pp. 32-33).

In a push an arc is moved inside a piece of a surface to which the framing is normal, across a
segment in which the piece meets a disk.  In a slide an annulus to which the framing is normal leads
from a closed component to a parallel of it, and another component is replaced by its sum with this
parallel along a band.

## Main definitions

* `Kirby.CubeTangle X Y`: Kirby tangles from finite sets `X` to finite sets `Y`.
* `Kirby.EmbeddedTangle k l`: Kirby tangles from `E_k` to `E_l`.
* `Kirby.CubeTangle.IsIsotopic`, `IsPush`, `IsPair`, `IsSlide`: the 2-deformations (a) to (d).
* `Kirby.CubeTangle.TwoEquivalent`: 2-equivalence.
* `Kirby.CubeTangle.IsStack`, `Kirby.CubeTangle.IsBeside`: vertical and horizontal juxtaposition.
-/

open Metric Set Function TangleB StatementNotions Manifold
open scoped ContDiff Topology

noncomputable section

namespace Kirby

/-- The set `E_k` of `k` points that are uniformly distributed in the open unit interval. -/
def endPoints (k : ℕ) : Finset ℝ :=
  (Finset.range k).image fun i : ℕ => ((i : ℝ) + 1) / (k + 1)

/-- A Kirby tangle in the cube `[0, 1] × [-1, 1] × [0, 1]`, from the points of `X` on the bottom to
the points of `Y` on the top.  Its arcs are vertical near their ends, so that Kirby tangles on top
of each other form a smooth one. -/
structure CubeTangle (X Y : Finset ℝ) where
  /-- The number of arcs. -/
  {arcs : ℕ}
  /-- The number of closed undotted components. -/
  {circles : ℕ}
  /-- The number of dotted unknots. -/
  {dots : ℕ}
  /-- The Kirby tangle. -/
  toKirbyTangle : KirbyTangle arcs circles dots
  width_eq : toKirbyTangle.width = 1
  height_eq : toKirbyTangle.height = 1
  source_eq : toKirbyTangle.source = X
  target_eq : toKirbyTangle.target = Y
  hasVerticalEnds : toKirbyTangle.toTangleB.HasVerticalEnds

/-- A Kirby tangle in the cube from the points of `E_k` on the bottom to the points of `E_l` on the
top. -/
abbrev EmbeddedTangle (k l : ℕ) :=
  CubeTangle (endPoints k) (endPoints l)

namespace CubeTangle

variable {X Y Z X₁ Y₁ X₂ Y₂ : Finset ℝ}

/-- The points of the undotted tangle. -/
def undotted (K : CubeTangle X Y) : Set (ℝ × ℝ × ℝ) :=
  K.toKirbyTangle.carrier

/-- The disks spanned by the dotted unknots. -/
def disks (K : CubeTangle X Y) : Set (Set (ℝ × ℝ × ℝ)) :=
  range fun i => K.toKirbyTangle.disk i '' closedBall 0 1

/-- The dotted unknots. -/
def dotted (K : CubeTangle X Y) : Set (ℝ × ℝ × ℝ) :=
  ⋃ i, K.toKirbyTangle.disk i '' sphere 0 1

/-- The closed components of the undotted tangle. -/
def closedComponents (K : CubeTangle X Y) : Set (Set (ℝ × ℝ × ℝ)) :=
  range fun j => range (K.toKirbyTangle.circle j)

/-! ### The 2-deformations -/

/-- **Ambient isotopy**, the 2-deformation (a): an isotopy of the cube that is fixed near the
boundary carries the undotted framed tangle of `K` and the disks to those of `K'`.  The framing is
given by the half planes that it spans with the tangent lines. -/
def IsIsotopic (K K' : CubeTangle X Y) : Prop :=
  ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily (openBox 1 1) H ∧
    pushPair (H 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB =
      halfPlanes K'.toKirbyTangle.toFramedTangleB ∧ K'.disks = (H 1 '' ·) '' K.disks

/-- The map `p` embeds the part `R` of the plane into the open cube.  The image projects without
folds to the plane of the diagram, so the blackboard framing is normal to it. -/
def IsFlatPiece (p : ℝ × ℝ → ℝ × ℝ × ℝ) (R : Set (ℝ × ℝ)) : Prop :=
  ContDiff ℝ ∞ p ∧ InjOn p R ∧ MapsTo p R (openBox 1 1) ∧
    ∀ q ∈ R, Injective (fderiv ℝ (proj ∘ p) q)

/-- The graph of the function `f` over the interval `[-r, r]`. -/
def graphOver (r : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (fun x => (x, f x)) '' Icc (-r) r

/-- The undotted tangles of `K` and `K'` agree outside the image of `R` under `p`, where `K` is the
image of `A` and `K'` the image of `A'`. -/
def AgreeOutside (K K' : CubeTangle X Y) (p : ℝ × ℝ → ℝ × ℝ × ℝ) (R A A' : Set (ℝ × ℝ)) : Prop :=
  K.undotted \ p '' R = K'.undotted \ p '' R ∧ K.undotted ∩ p '' R = p '' A ∧
    K'.undotted ∩ p '' R = p '' A'

/-- **Pushing an arc through a disk**, the 2-deformation (b).  The image of a square under `p` meets
the disk `Δ` in the segment `y = 0`, away from the rim, and it meets no other disk.  An arc of `K`
in this image, on one side of the segment, is pushed across it, so that two opposite points of
intersection with `Δ` appear. -/
def IsPush (K K' : CubeTangle X Y) : Prop :=
  ∃ (p : ℝ × ℝ → ℝ × ℝ × ℝ) (f g : ℝ → ℝ), ∃ Δ ∈ K.disks, IsFlatPiece p (Icc (-1) 1) ∧
    K'.disks = K.disks ∧ Disjoint K.dotted (p '' Icc (-1) 1) ∧
    p '' Icc (-1) 1 ∩ Δ = p '' {q ∈ Icc (-1) 1 | q.2 = 0} ∧
    (∀ Δ' ∈ K.disks, Δ' ≠ Δ → Disjoint Δ' (p '' Icc (-1) 1)) ∧
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ (∀ x, 1 / 2 ≤ |x| → f x = g x) ∧
    (∀ x ∈ Icc (-1) 1, f x ∈ Ioo (-1) 0 ∧ g x ∈ Ioo (-1) 1) ∧
    {x ∈ Icc (-1) 1 | g x = 0}.ncard = 2 ∧
    K.AgreeOutside K' p (Icc (-1) 1) (graphOver 1 f) (graphOver 1 g)

/-- **Cancelling pairs**, the 2-deformation (c): a dotted unknot and a closed undotted component `C`
are added, such that the disk `Δ` of the dotted unknot is pierced once by `C` and by nothing
else. -/
def IsPair (K K' : CubeTangle X Y) : Prop :=
  ∃ Δ ∈ K'.disks, ∃ C ∈ K'.closedComponents, K.disks = K'.disks \ {Δ} ∧
    K.undotted = K'.undotted \ C ∧ ∃ x ∈ C, K'.undotted ∩ Δ = {x}

/-- **Parallels.**  The map `a` of period `4` in the first variable embeds an annulus, to which the
blackboard framing is normal.  It leads from a closed component of `K` to a parallel of it, and it
meets `K` in this component only.  It is transversal to the disks of `K`, which meet it in segments
across it. -/
def IsParallel (K : CubeTangle X Y) (a : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsFlatPiece a (Ico (-1) 3 ×ˢ Icc 0 1) ∧ (∀ t u, a (t + 4, u) = a (t, u)) ∧
    (range fun t => a (t, 0)) ∈ K.closedComponents ∧
    K.undotted ∩ a '' (univ ×ˢ Icc 0 1) = (range fun t => a (t, 0)) ∧
    Disjoint K.dotted (a '' (univ ×ˢ Icc 0 1)) ∧
    ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, K.toKirbyTangle.disk i w = a (t, u) →
      fderiv ℝ a (t, u) (1, 0) ∉ range (fderiv ℝ (K.toKirbyTangle.disk i) w) ∧
        ∀ v ∈ Icc (0 : ℝ) 1, a (t, v) ∈ K.toKirbyTangle.disk i '' closedBall 0 1

/-- A maximum with a minimum above it, between the vertical lines `x = -1` and `x = 1`. -/
def turns : Set (ℝ × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, p = bendMap id 0 (-1, t) - (0, 2) ∨ p = (0, 2) - bendMap id 0 (-1, t)}

/-- **Slides**, the 2-deformation (d), of a component over another one, which is closed.  It is
replaced by its sum with a parallel of the closed component, along a band.  This band lies in a box
`B`.  There the closed component, its parallel and the component that slides are three vertical
lines, from the left to the right, and in `K'` the last two are joined by a maximum and a minimum.
A longer band, which may also pass through disks, arises when the component is first moved by an
isotopy and pushed through these disks, by (b): `Kirby.CubeTangle.IsBandSlide.twoEquivalent`. -/
def IsSlide (K K' : CubeTangle X Y) : Prop :=
  ∃ (a : ℝ × ℝ → ℝ × ℝ × ℝ) (c d r s h : ℝ) (B : Set (ℝ × ℝ × ℝ)), K.IsParallel a ∧
    (0 < r ∧ 0 < s ∧ 0 < h) ∧ B = {q | |q.1 - c| < 4 * r ∧ |q.2.1| < s ∧ |q.2.2 - d| < 2 * h} ∧
    B ⊆ openBox 1 1 ∧ (∀ Δ ∈ K.disks, Disjoint Δ B) ∧
    K.undotted ∩ B = {q ∈ B | (q.1 = c - 3 * r ∨ q.1 = c + r) ∧ q.2.1 = 0} ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      a (t, u) = (c + (2 * u - 3) * r, 0, d + 2 * h * t)) ∧
    (∀ t ∈ Icc (1 : ℝ) 3, ∀ u ∈ Icc (0 : ℝ) 1, a (t, u) ∉ B) ∧
    K'.disks = K.disks ∧ K'.undotted = (K.undotted ∪ range fun t => a (t, 1)) \ B ∪
      {q ∈ B | (q.1 = c - 3 * r ∨ ((q.1 - c) / r, (q.2.2 - d) / h) ∈ turns) ∧ q.2.1 = 0}

/-- **2-equivalence**: the Kirby tangles `K` and `K'` are related by a finite sequence of
2-deformations. -/
def TwoEquivalent : CubeTangle X Y → CubeTangle X Y → Prop :=
  Relation.EqvGen fun K K' => K.IsIsotopic K' ∨ K.IsPush K' ∨ K.IsPair K' ∨ K.IsSlide K'

/-! ### Juxtaposition -/

/-- **Vertical juxtaposition**: `K''` is `K` with `K'` on top of it, the heights being rescaled by
the factor `1 / 2`. -/
def IsStack (K : CubeTangle X Y) (K' : CubeTangle Y Z) (K'' : CubeTangle X Z) : Prop :=
  K''.undotted = (fun q => (q.1, q.2.1, q.2.2 / 2)) '' K.undotted ∪
      (fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' K'.undotted ∧
    K''.disks = ((fun q => (q.1, q.2.1, q.2.2 / 2)) '' ·) '' K.disks ∪
      ((fun q => (q.1, q.2.1, (q.2.2 + 1) / 2)) '' ·) '' K'.disks

/-- **Horizontal juxtaposition**: `K''` is `K` with `K'` on the right of it, followed by a change of
the first coordinate which depends on the height. -/
def IsBeside (K : CubeTangle X₁ Y₁) (K' : CubeTangle X₂ Y₂) (K'' : CubeTangle X Y) : Prop :=
  ∃ r : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry r) ∧
    (∀ z ∈ Icc (0 : ℝ) 1, r z 0 = 0 ∧ r z 2 = 1 ∧ ∀ x ∈ Icc (0 : ℝ) 2, 0 < deriv (r z) x) ∧
    K''.undotted = (fun q => (r q.2.2 q.1, q.2.1, q.2.2)) '' K.undotted ∪
      (fun q => (r q.2.2 (q.1 + 1), q.2.1, q.2.2)) '' K'.undotted ∧
    K''.disks = ((fun q => (r q.2.2 q.1, q.2.1, q.2.2)) '' ·) '' K.disks ∪
      ((fun q => (r q.2.2 (q.1 + 1), q.2.1, q.2.2)) '' ·) '' K'.disks

end CubeTangle

end Kirby

end
