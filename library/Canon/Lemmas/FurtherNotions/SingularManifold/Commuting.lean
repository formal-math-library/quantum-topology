import Canon.Lemmas.FurtherNotions.SingularManifold.CollarSystem
import Canon.Lemmas.FurtherNotions.SingularManifold.Collars

/-!
# The collars of a stratum commute

The distances of a stratum of a manifold with singularities from the deeper strata, and the maps
that change them, are commuting collars.
-/

open Bundle HigherBord Set

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M} (C : S.CollarSystem)

namespace ConeMaps.CollarSystem

/-- The deeper strata of the stratum `j`. -/
abbrev Deeper (k : ℕ) (j : Fin (k + 1)) : Type := {i : Fin k // (j : ℕ) ≤ i}

variable {j : Fin (k + 1)} {i i' : Fin k}

/-- On a cone, changing the distance changes the radius. -/
theorem slide_eq (h : (j : ℕ) ≤ i) {x : S.linkPoints i (linkIdx h)}
    (hx : x ∈ S.openLinkPoints i (linkIdx h)) {r r' : ℝ} (h0 : 0 < r) (hr : r < 4 * C.a)
    (h0' : 0 < r') (hr' : r' < 4 * C.a) {y : S.Stratum j}
    (hy : y.1 = S.cone i (r, .mk (linkIdx h) x)) :
    (C.slide i j (r', y)).1 = S.cone i (r', .mk (linkIdx h) x) :=
  (C.apply_cone i j h ⟨x.1.2⟩ x hx r h0 hr y hy).2.2 r' h0' hr'

/-- On a cone the distance is the radius. -/
theorem height_eq (h : (j : ℕ) ≤ i) {x : S.linkPoints i (linkIdx h)}
    (hx : x ∈ S.openLinkPoints i (linkIdx h)) {r : ℝ} (h0 : 0 < r) (hr : r < 4 * C.a)
    {y : S.Stratum j} (hy : y.1 = S.cone i (r, .mk (linkIdx h) x)) : C.height i j y = r :=
  (C.apply_cone i j h ⟨x.1.2⟩ x hx r h0 hr y hy).1

/-- The changed distance is the given one. -/
theorem height_slide (h : (j : ℕ) ≤ i) {y : S.Stratum j} (hy : C.height i j y < 4 * C.a) {r : ℝ}
    (h0 : 0 < r) (hr : r < 4 * C.a) : C.height i j (C.slide i j (r, y)) = r := by
  obtain ⟨x, hx, e⟩ := C.exists_cone i j h y hy
  exact C.height_eq h hx h0 hr (C.slide_eq h hx (C.height_pos i j y) hy h0 hr e)

/-- Changing the distance does not change the point beneath. -/
theorem foot_slide (h : (j : ℕ) ≤ i) (hne : Nonempty (S.Stratum i.succ)) {y : S.Stratum j}
    (hy : C.height i j y < 4 * C.a) {r : ℝ} (h0 : 0 < r) (hr : r < 4 * C.a) :
    C.foot i j hne (C.slide i j (r, y)) = C.foot i j hne y := by
  obtain ⟨x, hx, e⟩ := C.exists_cone i j h y hy
  have h1 := C.slide_eq h hx (C.height_pos i j y) hy h0 hr e
  rw [(C.apply_cone i j h hne x hx _ (C.height_pos i j y) hy y e).2.1,
    (C.apply_cone i j h hne x hx _ h0 hr _ h1).2.1]

/-- Changing the distance from one stratum does not change that from another. -/
theorem height_slide_of_ne (h : (j : ℕ) ≤ i) (h' : (j : ℕ) ≤ i') (hne : i' ≠ i) {y : S.Stratum j}
    (hy : C.height i j y < 4 * C.a) {r : ℝ} (h0 : 0 < r) (hr : r < 4 * C.a) :
    C.height i' j (C.slide i j (r, y)) = C.height i' j y := by
  obtain ⟨x, hx, e⟩ := C.exists_cone i j h y hy
  have h1 := C.slide_eq h hx (C.height_pos i j y) hy h0 hr e
  rcases lt_or_gt_of_ne hne with hi | hi
  · rw [(C.height_link i i' j h' hi x hx _ h0 hr _ h1).1,
      (C.height_link i i' j h' hi x hx _ (C.height_pos i j y) hy y e).1]
  · have hS : Nonempty (S.Stratum i.succ) := ⟨x.1.2⟩
    rw [← C.height_foot i' i j h hi hS _ hy, ← C.height_foot i' i j h hi hS _
      ((C.height_slide h hy h0 hr).trans_lt hr), C.foot_slide h hS hy h0 hr]

omit C in
/-- A point of a link stays off the walls when a radial coordinate is put to a positive value. -/
theorem update_mem_openLinkPoints {j : Fin ((i : ℕ) + 1)} {x : S.linkPoints i j}
    (hx : x ∈ S.openLinkPoints i j) {p : ℕ} {t : ℝ} (ht : 0 < t)
    (h : (Function.update x.1.1 p t, x.1.2) ∈ S.linkPoints i j) :
    (⟨(Function.update x.1.1 p t, x.1.2), h⟩ : S.linkPoints i j) ∈ S.openLinkPoints i j := by
  intro i' hi'
  show Function.update x.1.1 p t (radialCoord i i') ≠ 0
  by_cases e : radialCoord i i' = p
  · rw [e, Function.update_self]
    exact ht.ne'
  · rw [Function.update_of_ne e]
    exact hx i' hi'

/-- Changes of the distances from two deeper strata commute. -/
theorem slide_comm_of_lt (h' : (j : ℕ) ≤ i') (hi : i' < i) {y : S.Stratum j}
    (hy : C.height i j y < 4 * C.a) (hy' : C.height i' j y < 4 * C.a) {r r' : ℝ} (h0 : 0 < r)
    (hr : r < 4 * C.a) (h0' : 0 < r') (hr' : r' < 4 * C.a) :
    C.slide i j (r, C.slide i' j (r', y)) = C.slide i' j (r', C.slide i j (r, y)) := by
  have h : (j : ℕ) ≤ i := h'.trans hi.le
  obtain ⟨x, hx, e⟩ := C.exists_cone i j h y hy
  have h1 := C.slide_eq h hx (C.height_pos i j y) hy h0 hr e
  obtain ⟨h2, h3⟩ := C.height_link i i' j h' hi x hx _ (C.height_pos i j y) hy y e
  have h4 : x.1.1 (radialCoord i i') < 4 * C.a := by
    rw [h2] at hy'
    exact (min_lt_iff.1 hy').resolve_right (lt_irrefl _)
  obtain ⟨h5, h6⟩ := (h3 h4).1 r' h0' hr'
  obtain ⟨h7, h8⟩ := ((C.height_link i i' j h' hi x hx _ h0 hr _ h1).2 h4).1 r' h0' hr'
  refine Subtype.ext ?_
  rw [h8]
  exact C.slide_eq h (update_mem_openLinkPoints hx h0' h5) (C.height_pos i j y) hy h0 hr h6

/-- The collars of the stratum `j` commute. -/
theorem isCollared (j : Fin (k + 1)) :
    IsCollared (n - (j : ℕ)) C.a (fun i : Deeper k j => C.height i.1 j)
      fun i => C.slide i.1 j where
  pos := C.pos
  height_pos i := C.height_pos i.1 j
  continuous_height i := C.continuous_height i.1 j i.2
  smooth_height i := C.smooth_height i.1 j i.2
  smooth_slide i := C.smooth_slide i.1 j i.2
  slide_height i y hy := by
    obtain ⟨x, hx, e⟩ := C.exists_cone i.1 j i.2 y hy
    exact Subtype.ext
      ((C.slide_eq i.2 hx (C.height_pos i.1 j y) hy (C.height_pos i.1 j y) hy e).trans
      e.symm)
  height_slide i y r hy h0 hr := C.height_slide i.2 hy h0 hr
  slide_slide i y r r' hy h0 hr h0' hr' := by
    obtain ⟨x, hx, e⟩ := C.exists_cone i.1 j i.2 y hy
    exact Subtype.ext ((C.slide_eq i.2 hx h0' hr' h0 hr
      (C.slide_eq i.2 hx (C.height_pos i.1 j y) hy h0' hr' e)).trans
        (C.slide_eq i.2 hx (C.height_pos i.1 j y) hy h0 hr e).symm)
  height_slide_of_ne i i' y r hne hy h0 hr :=
    C.height_slide_of_ne i.2 i'.2 (fun e => hne (Subtype.ext e)) hy h0 hr
  slide_comm i i' y r r' hne hy hy' h0 hr h0' hr' := by
    rcases lt_or_gt_of_ne fun e => hne (Subtype.ext e) with hi | hi
    · exact (C.slide_comm_of_lt i.2 hi hy' hy h0' hr' h0 hr).symm
    · exact C.slide_comm_of_lt i'.2 hi hy hy' h0 hr h0' hr'
  isCompact_le δ hδ := by
    convert C.isCompact_le j δ hδ using 1
    ext y
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.1 i.2⟩

end ConeMaps.CollarSystem

end CobordismSingularities
