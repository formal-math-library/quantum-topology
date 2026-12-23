/-
The walk of the cocore of the dent past a relative framed link: definitions.
-/
import Canon.Lemmas.FurtherNotions.Column.Basic
import Canon.Lemmas.FurtherNotions.Column.Slide.Turn

/-!
# The walk of a cocore past a link: definitions

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold.  The cocore of the 2-handle over a
point `w` of the open unit disc is the vertical segment `FurtherNotions.Column.cocore Φ w`.  To compare
the pushes of a relative framed link off two cocores, the cocore is moved from one point of the disc
to the other while the link stays in place.  This file fixes the vocabulary of that walk.

## Main definitions

* `FurtherNotions.Column.wall Φ w w'`: the points of the column over the segment from `w` to `w'`.
* `FurtherNotions.Column.IsCrossingPosition Φ c e ρ K C`: over a square about `c` the set `K` is a graph
  over a straight strip through `c` in the direction `e`, and `C` the graph over its middle line.
* `FurtherNotions.Column.IsCocoreStep Φ K C v v'`: the cocore gets from `v` to `v'` without meeting `K`,
  or by crossing one strand of `K` which is in crossing position after a change of the plane.
* `FurtherNotions.Column.IsWallGeneric Φ b a w w'`: the parametrised link `(b, a)` is in general
  position over the segment from `w` to `w'`. -/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Column

variable {W : Type*}

/-- The points of the column over the segment from `w` to `w'`. -/
def wall (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (w w' : EuclideanSpace ℝ (Fin 2)) :
    Set W :=
  Φ '' (segment ℝ w w' ×ˢ univ)

/-- The set `K`, with the set `C` as its centre lines, is in *crossing position* at the point `c` of
the plane, in the direction `e` and at the scale `ρ`: over the square with centre `c`, sides `12 ρ`
and one side parallel to `e`, it is the graph of a height function `τ` with values in `(3/4, 1)`
over the straight strip of width `ρ` about the line through `c` in the direction `e`, and `C` is the
part of this graph over the line. -/
def IsCrossingPosition (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W)
    (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (K C : Set W) : Prop :=
  ∃ τ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ τ ∧ (∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) ∧
    ∀ (x y : ℝ) (t : unitInterval), |x| ≤ 6 * ρ → |y| ≤ 6 * ρ →
      (Φ (c + x • e + y • turn e, t) ∈ K ↔
        |y| ≤ ρ / 2 ∧ (t : ℝ) = τ (c + x • e + y • turn e)) ∧
      (Φ (c + x • e + y • turn e, t) ∈ C ↔
        y = 0 ∧ (t : ℝ) = τ (c + x • e + y • turn e))

/-- One step of a walk of the cocore past the set `K` with centre lines `C`, from the point `v` to
the point `v'` of the open unit disc: either the two points are joined by a connected set of points
of the disc whose cocores miss `K`, or a diffeomorphism `H` of the plane, the identity outside a
disc of radius less than `1`, carries `K` to a set in crossing position and the two points to the
two points beside the strip, at the distance `3 ρ / 4` from its centre line. -/
def IsCocoreStep (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (K C : Set W)
    (v v' : EuclideanSpace ℝ (Fin 2)) : Prop :=
  v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
  v' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
  ((∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected S ∧ v ∈ S ∧ v' ∈ S ∧
      S ⊆ Metric.ball 0 1 ∧ ∀ w ∈ S, Disjoint K (cocore Φ w)) ∨
    ∃ (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
      (H H' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < ρ ∧ ‖e‖ = 1 ∧ ‖c‖ + 9 * ρ < 1 ∧ ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H' ∧
      (∀ u, H' (H u) = u) ∧ (∀ u, H (H' u) = u) ∧ (∃ r < 1, ∀ u, r ≤ ‖u‖ → H u = u) ∧
      IsCrossingPosition Φ c e ρ (planeLift Φ (fun p => H p.1) '' K)
        (planeLift Φ (fun p => H p.1) '' C) ∧
      H v = c + (3 * ρ / 4) • turn e ∧ H v' = c - (3 * ρ / 4) • turn e)

/-- The parametrised link `(b, a)` is in *general position over the segment* from `w` to `w'`:
finitely many centre lines pass over the segment, none at an end of a rectangle, no two over
the same point; where a centre line passes over the segment its shadow in the plane is not
parallel to the segment, and the shadow of the band is a local diffeomorphism there. -/
structure IsWallGeneric (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) {n m : ℕ}
    (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (w w' : EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The centre line of a closed band passes over the segment finitely often in a period. -/
  finite_band : ∀ i, {s | s ∈ Icc (0 : ℝ) 1 ∧ b i (s, 0) ∈ wall Φ w w'}.Finite
  /-- The centre line of a rectangle passes over the segment finitely often. -/
  finite_arc : ∀ j, {s | s ∈ Icc (0 : ℝ) 1 ∧ a j (s, 0) ∈ wall Φ w w'}.Finite
  /-- The ends of the rectangles do not lie over the segment. -/
  arc_mem_Ioo : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w w' → s ∈ Ioo (0 : ℝ) 1
  /-- Two points of centre lines of closed bands over one point of the segment coincide. -/
  band_band : ∀ q ∈ segment ℝ w w', ∀ i i' s s', b i (s, 0) ∈ line Φ q → b i' (s', 0) ∈ line Φ q →
    i = i' ∧ ∃ z : ℤ, s' = s + z
  /-- No centre line of a rectangle passes over a point of the segment under the centre line of
  a closed band. -/
  band_arc : ∀ q ∈ segment ℝ w w', ∀ i j s, ∀ s' ∈ Icc (0 : ℝ) 1, b i (s, 0) ∈ line Φ q →
    a j (s', 0) ∉ line Φ q
  /-- Two points of centre lines of rectangles over one point of the segment coincide. -/
  arc_arc : ∀ q ∈ segment ℝ w w', ∀ j j', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    a j (s, 0) ∈ line Φ q → a j' (s', 0) ∈ line Φ q → j = j' ∧ s = s'
  /-- Over the segment the shadow of the centre line of a closed band is not parallel to it. -/
  band_transverse : ∀ i s, b i (s, 0) ∈ wall Φ w w' → ∀ x : ℝ,
    fderiv ℝ (fun p : ℝ × ℝ => shadow Φ (b i p)) (s, 0) (1, 0) ≠ x • (w' - w)
  /-- Over the segment the shadow of the centre line of a rectangle is not parallel to it. -/
  arc_transverse : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w w' → ∀ x : ℝ,
    fderiv ℝ (fun p : ℝ × ℝ => shadow Φ (a j p)) (s, 0) (1, 0) ≠ x • (w' - w)
  /-- Over the segment the shadow of a closed band is a local diffeomorphism at its centre
  line. -/
  band_injective : ∀ i s, b i (s, 0) ∈ wall Φ w w' →
    Injective (fderiv ℝ (fun p : ℝ × ℝ => shadow Φ (b i p)) (s, 0))
  /-- Over the segment the shadow of a rectangle is a local diffeomorphism at its centre
  line. -/
  arc_injective : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w w' →
    Injective (fderiv ℝ (fun p : ℝ × ℝ => shadow Φ (a j p)) (s, 0))

/-- A point of the column lies over a segment exactly when the point of the plane under it lies on
the segment. -/
theorem mem_wall_iff {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} (hΦ : Injective Φ)
    {w w' : EuclideanSpace ℝ (Fin 2)} {x : W} :
    x ∈ wall Φ w w' ↔ x ∈ range Φ ∧ shadow Φ x ∈ segment ℝ w w' := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_range_self p, by rw [shadow_apply hΦ]; exact hp.1⟩
  · rintro ⟨⟨p, rfl⟩, h⟩
    rw [shadow_apply hΦ] at h
    exact ⟨p, ⟨h, mem_univ _⟩, rfl⟩

/-- The part of a column over a segment is closed. -/
theorem IsColumn.isClosed_wall {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [T2Space W]
    [ChartedSpace H W] {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} (hΦ : IsColumn I Φ)
    (w w' : EuclideanSpace ℝ (Fin 2)) : IsClosed (wall Φ w w') := by
  rw [wall, segment_eq_image']
  exact (((isCompact_Icc.image (continuous_const.add
    (continuous_id.smul continuous_const))).prod isCompact_univ).image
      hΦ.contMDiff.continuous).isClosed

end FurtherNotions.Column
