/-
Families of arcs of the plane that are graphs in rotated coordinates, and the closed curves in
space that lie over them: the vocabulary for presentations of knot groups.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bridge systems

A knot of `ℝ³` whose vertical projection is regular can be cut into finitely many arcs, each of
which projects injectively onto an arc of the plane that is a graph in suitably rotated
coordinates, and each of which passes over all the arcs that it crosses (an upper arc) or under
all of them (a lower arc).  A fibre-preserving homeomorphism of space then carries the upper arcs
above the horizontal plane and the lower arcs below it.  The complement of a curve in such a
position is the union of two open sets with free fundamental groups, which gives a presentation
of the knot group with one relator less than generators.

This file contains the vocabulary.  The plane is `ℝ × ℝ` and space is `(ℝ × ℝ) × ℝ`, the second
factor being the height.

## Main definitions

* `Knot.PlaneArc`: an arc of the plane that is the graph of a continuous function over a compact
  interval, in coordinates rotated by a given angle.
* `Knot.IsArcFamily P arc`: the arcs `arc i` have their end points in the set `P`, pass through
  no point of `P` elsewhere, and two of them meet in points of `P` only.
* `Knot.arcGraph arc ε`: the points of space that lie over the arcs at the height given by the
  function `ε`.
* `Knot.BridgeSystem`: a family of upper arcs and a family of lower arcs that close up, with end
  points in a finite set `P`, and a height function `ε ≥ 0` that vanishes exactly on `P`; its
  `carrier` consists of the disjoint closed curves formed by the upper arcs at height `ε` and the
  lower arcs at height `-ε`.
* `Knot.IsArcDecomposition γ N θ arc up`: the closed curve `γ` of `ℝ³` is cut at the parameters
  `θ + 2πk/N` into `N` arcs over the plane arcs `arc k`, the arcs with `up k = true` passing
  over the others.
-/

open Set

namespace Knot

/-- An arc of the plane that is a graph in rotated coordinates.  The rotation is given by the
cosine `c` and the sine `s` of its angle; in the rotated coordinates `(ξ, η)` the arc is the
graph `η = f ξ` over the interval `lo ≤ ξ ≤ hi`. -/
structure PlaneArc where
  /-- The cosine of the angle of the rotation. -/
  c : ℝ
  /-- The sine of the angle of the rotation. -/
  s : ℝ
  /-- The pair `(c, s)` is a point of the unit circle. -/
  sq_add_sq : c ^ 2 + s ^ 2 = 1
  /-- The left end of the interval of the rotated first coordinate. -/
  lo : ℝ
  /-- The right end of the interval of the rotated first coordinate. -/
  hi : ℝ
  /-- The interval is not degenerate. -/
  lo_lt_hi : lo < hi
  /-- The function whose graph, in the rotated coordinates, is the arc. -/
  f : ℝ → ℝ
  /-- The function is continuous. -/
  continuous_f : Continuous f

namespace PlaneArc

/-- The point of the plane with rotated coordinates `w = (ξ, η)`. -/
def rot (a : PlaneArc) (w : ℝ × ℝ) : ℝ × ℝ :=
  (a.c * w.1 - a.s * w.2, a.s * w.1 + a.c * w.2)

/-- The point of the arc with rotated first coordinate `ξ`. -/
def point (a : PlaneArc) (ξ : ℝ) : ℝ × ℝ := a.rot (ξ, a.f ξ)

/-- The arc, as a subset of the plane. -/
def carrier (a : PlaneArc) : Set (ℝ × ℝ) := a.point '' Icc a.lo a.hi

end PlaneArc

/-- The arcs `arc i` form a family of arcs with end points in `P`: both end points of every arc
lie in `P`, no other point of an arc lies in `P`, and two different arcs meet in points of `P`
only. -/
structure IsArcFamily {ι : Type*} (P : Set (ℝ × ℝ)) (arc : ι → PlaneArc) : Prop where
  /-- The left end point of every arc lies in `P`. -/
  lo_mem : ∀ i, (arc i).point (arc i).lo ∈ P
  /-- The right end point of every arc lies in `P`. -/
  hi_mem : ∀ i, (arc i).point (arc i).hi ∈ P
  /-- The points of an arc between its end points do not lie in `P`. -/
  notMem : ∀ i, ∀ ξ ∈ Ioo (arc i).lo (arc i).hi, (arc i).point ξ ∉ P
  /-- Two different arcs meet in points of `P` only. -/
  inter_subset : ∀ i j, i ≠ j → (arc i).carrier ∩ (arc j).carrier ⊆ P

/-- The points of space over the arcs `arc i` at the height given by the function `ε`: the
points `(q, ε q)` with `q` on one of the arcs. -/
def arcGraph {ι : Type*} (arc : ι → PlaneArc) (ε : ℝ × ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ ⋃ i, (arc i).carrier ∧ p.2 = ε p.1}

/-- A bridge system: a finite nonempty set `P` of points of the plane, a family of `nu` upper
arcs and a family of `nl` lower arcs with end points in `P`, such that at every point of `P` exactly
one arc starts and exactly one arc ends, and a continuous height function `ε ≥ 0` on the plane that
vanishes exactly on `P`.  An arc may be followed by one of either kind. -/
structure BridgeSystem where
  /-- The end points of the arcs. -/
  P : Finset (ℝ × ℝ)
  /-- The number of upper arcs. -/
  nu : ℕ
  /-- The number of lower arcs. -/
  nl : ℕ
  /-- The upper arcs. -/
  upper : Fin nu → PlaneArc
  /-- The lower arcs. -/
  lower : Fin nl → PlaneArc
  /-- The height function. -/
  ε : ℝ × ℝ → ℝ
  /-- There is at least one end point. -/
  nonempty : P.Nonempty
  /-- The upper arcs form a family of arcs with end points in `P`. -/
  isArcFamily_upper : IsArcFamily (P : Set (ℝ × ℝ)) upper
  /-- The lower arcs form a family of arcs with end points in `P`. -/
  isArcFamily_lower : IsArcFamily (P : Set (ℝ × ℝ)) lower
  /-- Every point of `P` is the left end of exactly one arc. -/
  existsUnique_lo : ∀ q ∈ P, ∃! i, (Sum.elim upper lower i).point (Sum.elim upper lower i).lo = q
  /-- Every point of `P` is the right end of exactly one arc. -/
  existsUnique_hi : ∀ q ∈ P, ∃! i, (Sum.elim upper lower i).point (Sum.elim upper lower i).hi = q
  /-- The height function is continuous. -/
  continuous_ε : Continuous ε
  /-- The height function takes no negative value. -/
  ε_nonneg : ∀ q, 0 ≤ ε q
  /-- The height function vanishes exactly on `P`. -/
  ε_eq_zero_iff : ∀ q, ε q = 0 ↔ q ∈ P

namespace BridgeSystem

/-- The curve of a bridge system, of one or more closed components: the upper arcs lifted to the
height `ε` and the lower arcs lifted to the height `-ε`. -/
def carrier (S : BridgeSystem) : Set ((ℝ × ℝ) × ℝ) :=
  arcGraph S.upper S.ε ∪ arcGraph S.lower fun q => -S.ε q

/-- Every point of `P` lies on an arc. -/
theorem subset (S : BridgeSystem) :
    ∀ q ∈ S.P, q ∈ (⋃ i, (S.upper i).carrier) ∪ ⋃ j, (S.lower j).carrier := by
  intro q hq
  have hmem : ∀ a : PlaneArc, a.point a.lo ∈ a.carrier := fun a =>
    mem_image_of_mem _ (left_mem_Icc.2 a.lo_lt_hi.le)
  obtain ⟨i | j, rfl, -⟩ := S.existsUnique_lo q hq
  · exact Or.inl (mem_iUnion.2 ⟨i, hmem _⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, hmem _⟩)

/-- There are as many arcs as end points. -/
theorem card_eq (S : BridgeSystem) : S.nu + S.nl = S.P.card := by
  have hlo : ∀ i, (Sum.elim S.upper S.lower i).point (Sum.elim S.upper S.lower i).lo ∈ S.P := by
    rintro (i | j)
    · exact S.isArcFamily_upper.lo_mem i
    · exact S.isArcFamily_lower.lo_mem j
  have h := Finset.card_bij (s := Finset.univ) (t := S.P) (fun i _ => _) (fun i _ => hlo i)
    (fun i _ j _ h => (S.existsUnique_lo _ (hlo j)).unique h rfl)
    fun q hq => (S.existsUnique_lo q hq).exists.imp fun i hi => ⟨Finset.mem_univ i, hi⟩
  simpa using h

end BridgeSystem

/-- The vertical projection of a point of `ℝ³`, as a point of the plane `ℝ × ℝ`. -/
def planePt (v : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (v 0, v 1)

/-- The closed curve `γ` of `ℝ³`, of period `2π`, is cut at the parameters `θ + 2πk/N` into `N`
arcs, the `k`-th of which lies over the plane arc `arc k`, with the rotated first coordinate as
a strictly increasing parameter.  The projections of the cut points are simple points of the
projection of `γ`.  Whenever points of two arcs with different parameters have the same
projection, exactly one of the two arcs has `up = true`, and its point is the higher one. -/
structure IsArcDecomposition (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (N : ℕ) (θ : ℝ)
    (arc : Fin N → PlaneArc) (up : Fin N → Bool) : Prop where
  /-- The `k`-th arc of `γ` lies over the plane arc `arc k`, and the rotated first coordinate is
  a strictly increasing continuous parameter on it, from `lo` to `hi`. -/
  param : ∀ k : Fin N, ∃ ξ : ℝ → ℝ,
    StrictMonoOn ξ (Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) ∧
    ContinuousOn ξ (Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N)) ∧
    ξ (θ + 2 * Real.pi * k / N) = (arc k).lo ∧
    ξ (θ + 2 * Real.pi * (k + 1) / N) = (arc k).hi ∧
    ∀ τ ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N),
      planePt (γ τ) = (arc k).point (ξ τ)
  /-- The projection of `γ` passes through the projection of a cut point only at the parameters
  of this cut point. -/
  simple : ∀ (k : Fin N) (τ : ℝ), planePt (γ τ) = planePt (γ (θ + 2 * Real.pi * k / N)) →
    ∃ m : ℤ, τ - (θ + 2 * Real.pi * k / N) = m * (2 * Real.pi)
  /-- Two points with different parameters and the same projection lie on an arc with
  `up = true` and on an arc with `up = false`, and the first one is higher. -/
  crossing : ∀ (k k' : Fin N) (τ τ' : ℝ),
    τ ∈ Icc (θ + 2 * Real.pi * k / N) (θ + 2 * Real.pi * (k + 1) / N) →
    τ' ∈ Icc (θ + 2 * Real.pi * k' / N) (θ + 2 * Real.pi * (k' + 1) / N) →
    planePt (γ τ) = planePt (γ τ') → (¬ ∃ m : ℤ, τ - τ' = m * (2 * Real.pi)) →
    up k ≠ up k' ∧ (up k = true → (γ τ') 2 < (γ τ) 2)

end Knot
