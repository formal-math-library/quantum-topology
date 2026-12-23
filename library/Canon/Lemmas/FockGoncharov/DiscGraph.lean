import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# Graphs drawn on the closed unit disc

Fixtures for graphs on the closed unit disc of the complex plane: the straight homotopy from the
identity of the disc to a map of the disc into itself, and the star graphs, made of segments from
the centre to points of the unit circle.  The statements about the graphs are written out in
terms of the vertices, the edges and their ends, so that they can be used for any formulation of
graphs on a space by vertices and paths.

## Main definitions

* `FockGoncharov.Disc`: the closed unit disc.
* `FockGoncharov.Disc.starEdge d hd i`: the segment from the centre to the point `d i` of the
  unit circle.
* `FockGoncharov.Disc.starVertices d hd`: the centre and the points `d i`.

## Main results

* `FockGoncharov.Disc.homotopicRel_id`: a map of the disc into itself is homotopic to the
  identity relative to any set of points that it fixes.
* `FockGoncharov.Disc.ncard_starEdge_end_centre`, `ncard_starEdge_end_tip`: the centre of a star
  is an end of every segment, and every other vertex is an end of one segment.
-/

open scoped unitInterval

noncomputable section

namespace FockGoncharov

/-- The closed unit disc of the complex plane. -/
abbrev Disc : Type := Metric.closedBall (0 : ℂ) 1

namespace Disc

/-- The point of the closed unit disc at a complex number of norm at most `1`. -/
def mk (z : ℂ) (hz : ‖z‖ ≤ 1) : Disc :=
  ⟨z, mem_closedBall_zero_iff.2 hz⟩

/-- The point `mk z hz` of the closed unit disc is the complex number `z`. -/
@[simp]
theorem coe_mk (z : ℂ) (hz : ‖z‖ ≤ 1) : (mk z hz : ℂ) = z :=
  rfl

/-- A point of the closed unit disc has norm at most `1`. -/
theorem norm_le_one (x : Disc) : ‖(x : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 x.2

/-- The centre of the disc. -/
def centre : Disc :=
  mk 0 (by simp)

/-- The centre of the closed unit disc is the complex number `0`. -/
@[simp]
theorem coe_centre : (centre : ℂ) = 0 :=
  rfl

/-- A map of the closed unit disc into itself is homotopic to the identity relative to any set
of points that it fixes: the disc is convex, and the homotopy moves each point along the segment
to its image. -/
theorem homotopicRel_id (r : C(Disc, Disc)) (Γ : Set Disc) (h : ∀ x ∈ Γ, r x = x) :
    (ContinuousMap.id Disc).HomotopicRel r Γ := by
  have hmem : ∀ p : I × Disc,
      ‖((1 : ℝ) - (p.1 : ℝ)) • (p.2 : ℂ) + (p.1 : ℝ) • (r p.2 : ℂ)‖ ≤ 1 := fun p =>
    mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1) p.2.2 (r p.2).2
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _))
  refine ⟨⟨⟨⟨fun p => mk _ (hmem p), ?_⟩, fun x => ?_, fun x => ?_⟩,
    fun t x hx => ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · refine Subtype.ext ?_
    show ((1 : ℝ) - (t : ℝ)) • (x : ℂ) + (t : ℝ) • (r x : ℂ) = (x : ℂ)
    rw [h x hx, ← add_smul, sub_add_cancel, one_smul]

section Star

variable {ι : Type*} (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1)

/-- The segment of the closed unit disc from the centre to the point `d i` of the unit circle,
as a path: the time `t` goes to `t • d i`. -/
def starEdge (i : ι) : C(I, Disc) :=
  ⟨fun t => mk ((t : ℝ) • d i) (by
    rw [norm_smul, hd i, mul_one, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact t.2.2), by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩

/-- The segment of a star towards the point `d i` of the unit circle is at `t • d i` at the time
`t`. -/
@[simp]
theorem coe_starEdge (i : ι) (t : I) : (starEdge d hd i t : ℂ) = (t : ℝ) • d i :=
  rfl

/-- The point `d i` of the unit circle, as a point of the closed unit disc. -/
def tip (i : ι) : Disc :=
  mk (d i) (hd i).le

/-- The point `tip d hd i` of the closed unit disc is the complex number `d i`. -/
@[simp]
theorem coe_tip (i : ι) : (tip d hd i : ℂ) = d i :=
  rfl

/-- A segment of a star starts at the centre. -/
theorem starEdge_zero (i : ι) : starEdge d hd i 0 = centre :=
  Subtype.ext (by simp)

/-- A segment of a star finishes at its point of the unit circle. -/
theorem starEdge_one (i : ι) : starEdge d hd i 1 = tip d hd i :=
  Subtype.ext (by simp)

/-- The point at time `t` of a segment of a star has norm `t`. -/
theorem norm_starEdge (i : ι) (t : I) : ‖(starEdge d hd i t : ℂ)‖ = t := by
  rw [coe_starEdge, norm_smul, hd i, mul_one, Real.norm_eq_abs, abs_of_nonneg t.2.1]

/-- The point at time `t` of a segment of a star is the centre only for `t = 0`. -/
theorem starEdge_eq_centre_iff (i : ι) (t : I) : starEdge d hd i t = centre ↔ t = 0 := by
  constructor
  · intro h
    have h1 := norm_starEdge d hd i t
    rw [h, coe_centre, norm_zero] at h1
    exact Subtype.ext h1.symm
  · rintro rfl
    exact starEdge_zero d hd i

/-- A point of a segment of a star that is a point `d j` of the unit circle is its last point. -/
theorem eq_one_of_starEdge_eq_tip {i j : ι} {t : I} (h : starEdge d hd i t = tip d hd j) :
    t = 1 := by
  have h1 := norm_starEdge d hd i t
  rw [h, coe_tip, hd j] at h1
  exact Subtype.ext h1.symm

/-- Segments of a star towards different points of the unit circle meet at the centre only, and
a segment passes once through each of its points. -/
theorem starEdge_eq_starEdge (hinj : Function.Injective d) {i j : ι} {s t : I} (hs : s ≠ 0)
    (h : starEdge d hd i s = starEdge d hd j t) : i = j ∧ s = t := by
  have hst : (s : ℝ) = t := by
    rw [← norm_starEdge d hd i s, h, norm_starEdge d hd j t]
  have hs0 : (s : ℝ) ≠ 0 := fun h0 => hs (Subtype.ext h0)
  have h2 : (s : ℝ) • d i = (t : ℝ) • d j := congrArg Subtype.val h
  rw [← hst] at h2
  exact ⟨hinj (smul_right_injective ℂ hs0 h2), Subtype.ext hst⟩

open Classical in
/-- The vertices of the star with segments towards the points `d i` of the unit circle: the
centre and the points `d i`. -/
def starVertices [Fintype ι] : Finset Disc :=
  insert centre (Finset.univ.image (tip d hd))

/-- A point of the closed unit disc is a vertex of the star exactly when it is the centre or one of
the points `d i` of the unit circle. -/
theorem mem_starVertices [Fintype ι] {x : Disc} :
    x ∈ starVertices d hd ↔ x = centre ∨ ∃ i, x = tip d hd i := by
  classical
  simp [starVertices, eq_comm]

/-- Both ends of every segment of a star are vertices. -/
theorem starEdge_end_mem [Fintype ι] (p : ι × Bool) :
    starEdge d hd p.1 (cond p.2 1 0) ∈ starVertices d hd := by
  rw [mem_starVertices]
  obtain ⟨i, b⟩ := p
  cases b
  · exact Or.inl (starEdge_zero d hd i)
  · exact Or.inr ⟨i, starEdge_one d hd i⟩

/-- The centre of a star is an end of every segment: as many segment ends lie at the centre as
there are segments. -/
theorem ncard_starEdge_end_centre [Fintype ι] :
    {p : ι × Bool | starEdge d hd p.1 (cond p.2 1 0) = centre}.ncard = Fintype.card ι := by
  have h : {p : ι × Bool | starEdge d hd p.1 (cond p.2 1 0) = centre} =
      (fun i : ι => (i, false)) '' Set.univ := by
    ext ⟨i, b⟩
    cases b
    · simp [starEdge_zero]
    · have h1 : starEdge d hd i 1 ≠ centre := fun h =>
        zero_ne_one ((starEdge_eq_centre_iff d hd i 1).1 h).symm
      simpa using h1
  rw [h, Set.ncard_image_of_injective _ fun i j hij => (Prod.ext_iff.1 hij).1, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- A point `d k` of the unit circle is an end of one segment of the star, when the points `d i`
are distinct. -/
theorem ncard_starEdge_end_tip (hinj : Function.Injective d) (k : ι) :
    {p : ι × Bool | starEdge d hd p.1 (cond p.2 1 0) = tip d hd k}.ncard = 1 := by
  have h : {p : ι × Bool | starEdge d hd p.1 (cond p.2 1 0) = tip d hd k} = {(k, true)} := by
    ext ⟨i, b⟩
    cases b
    · have h1 : starEdge d hd i 0 ≠ tip d hd k := fun h =>
        zero_ne_one (eq_one_of_starEdge_eq_tip d hd h)
      simpa using h1
    · have h1 : starEdge d hd i 1 = tip d hd k ↔ i = k := by
        rw [starEdge_one]
        exact ⟨fun h => hinj (congrArg Subtype.val h), fun h => h ▸ rfl⟩
      simpa using h1
  rw [h, Set.ncard_singleton]

/-- A point of the closed unit disc lies on a star exactly when it is a point of one of its
segments or its centre. -/
theorem mem_star_iff [Fintype ι] {x : Disc} :
    x ∈ (↑(starVertices d hd) ∪ ⋃ i, Set.range (starEdge d hd i) : Set Disc) ↔
      x = centre ∨ ∃ i t, starEdge d hd i t = x := by
  constructor
  · rintro (h | h)
    · rcases (mem_starVertices d hd).1 h with h | ⟨i, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, 1, (starEdge_one d hd i).trans h.symm⟩
    · obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 h
      exact Or.inr ⟨i, t, ht⟩
  · rintro (h | ⟨i, t, ht⟩)
    · exact Or.inl ((mem_starVertices d hd).2 (Or.inl h))
    · exact Or.inr (Set.mem_iUnion.2 ⟨i, t, ht⟩)

end Star

end Disc

end FockGoncharov

end
