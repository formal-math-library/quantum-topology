/-
Cylinders over closed orbifolds which are cut open along two copies of a surface and joined.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.PlaneMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Basic

/-!
# Joins of cylinders over orbifolds

Two copies of an orbifold `S` lie in `Y`, with collars.  In the cylinder over `Y` they have tubes,
which are products of `S` and the plane.  In each plane cut out a segment, and join the two planes
crosswise along the segments.  So the join consists of the complement of the slits and of the
product of `S` and the punctured plane, which covers both planes.

## Main definitions

* `FurtherProofs.Orbifold.Join.tube u`: the tube that a collar gives.
* `FurtherProofs.Orbifold.Join.IsPair u`: disjoint collars of two copies of `S`.
* `FurtherProofs.Orbifold.Join.slits u`: the part of the tubes that is cut out.
* `FurtherProofs.Orbifold.Join.IsJoin u i r t`: the join, with the time `t`.
* `FurtherProofs.Orbifold.Join.IsCrossing G F F' u v Ψ`: the closed orbifold which arises when `Y`
  is cut along the copies of `S` and glued again crosswise.
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold)

variable {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The tube in the cylinder that a collar gives. -/
def tube (u : OpenPartialHomeomorph (ℝ × S) Y) : OpenPartialHomeomorph (ℝ × ℝ × S) (ℝ × Y) :=
  (OpenPartialHomeomorph.refl ℝ).prod u

/-- Disjoint collars of two copies of `S`. -/
structure IsPair (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) : Prop where
  source_eq (b : Bool) : (u b).source = univ
  disjoint : Disjoint (u false).target (u true).target

namespace IsPair

variable {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} (h : IsPair u)
include h

theorem mem_source (b : Bool) (p : ℝ × S) : p ∈ (u b).source := h.source_eq b ▸ mem_univ p

/-- The collars are injective, and their images are disjoint. -/
theorem apply_eq_iff {b b' : Bool} {p p' : ℝ × S} : u b p = u b' p' ↔ b = b' ∧ p = p' := by
  refine ⟨fun h1 => ?_, fun h1 => by rw [h1.1, h1.2]⟩
  have h2 : b = b' := by
    by_contra hb
    have h3 := (u b).map_source (h.mem_source b p)
    have h4 := (u b').map_source (h.mem_source b' p')
    rw [← h1] at h4
    cases b <;> cases b' <;>
      first | exact hb rfl | exact disjoint_left.1 h.disjoint h3 h4 |
        exact disjoint_left.1 h.disjoint h4 h3
  subst h2
  exact ⟨rfl, (u b).injOn (h.mem_source b p) (h.mem_source b p') h1⟩

end IsPair

/-- The part of the tubes that is cut out. -/
def slits (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) : Set (ℝ × Y) :=
  {q | |q.1| ≤ 1 ∧ ∃ b s, u b (0, s) = q.2}

/-- The points of the punctured plane outside the unit circle belong to the tube of `u true`, those
inside belong to the other one. -/
def cross (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) (p : ℝ × ℝ × S) : ℝ × Y :=
  tube (u (decide (1 < ‖toPlane p‖))) (planeMap fold p)

/-- The space `Z` with the proper time `t` is the join of the cylinder over `Y`: it consists of the
complement of the slits, by the map `i`, and of the product of `S` and the punctured plane, by the
map `r`. -/
structure IsJoin (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) (i : OpenPartialHomeomorph (ℝ × Y) Z)
    (r : OpenPartialHomeomorph (ℝ × ℝ × S) Z) (t : Z → ℝ) : Prop where
  source_left : i.source = (slits u)ᶜ
  source_right : r.source = {p | toPlane p ≠ 0}
  apply_right (p : ℝ × ℝ × S) : toPlane p ≠ 0 → ‖toPlane p‖ ≠ 1 → r p = i (cross u p)
  compl_target : i.targetᶜ = r '' {p | ‖toPlane p‖ = 1}
  continuous_time : Continuous t
  time_left (q : ℝ × Y) : q ∈ i.source → t (i q) = q.1
  time_right (p : ℝ × ℝ × S) : toPlane p ≠ 0 → t (r p) = (fold (toPlane p)).im
  isCompact_time (a b : ℝ) : IsCompact (t ⁻¹' Icc a b)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [OrbifoldSpace I Y]
  {Y' : Type*} [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' S] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}

/-- The orbifold `Y'` is `Y`, cut along the middles of the collars `u` of two copies of `S` and
glued again crosswise, by the bijection `Ψ`.  The bundles agree. -/
structure IsCrossing (G : QuaternionBundle TS) (F : QuaternionBundle T) (F' : QuaternionBundle T')
    (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) (v : Bool → OpenPartialHomeomorph (ℝ × S) Y')
    (Ψ : Y ≃ Y') : Prop where
  isPair : IsPair u
  isPair' : IsPair v
  apply_of_nonpos (b : Bool) (x : ℝ) (s : S) : x ≤ 0 → Ψ (u b (x, s)) = v b (x, s)
  apply_of_pos (b : Bool) (x : ℝ) (s : S) : 0 < x → Ψ (u b (x, s)) = v (!b) (x, s)
  agreesAlong (b : Bool) : G.cylinder.AgreesAlong F.toMetricBundle (u b)
  agreesAlong' (b : Bool) : G.cylinder.AgreesAlong F'.toMetricBundle (v b)
  agreesAt (y : Y) : (∀ b s, u b (0, s) ≠ y) → F.AgreesAt F'.toMetricBundle Ψ y

end FurtherProofs.Orbifold.Join
