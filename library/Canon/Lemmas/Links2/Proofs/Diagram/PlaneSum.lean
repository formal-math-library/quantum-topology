/-
Connected sums of knot diagrams as curves in the plane.
-/
import Canon.Lemmas.Diagram.PlaneSum
import Canon.Published2.OrientedDiagram.ConnectedSum

/-!
# Connected sums of knot diagrams as curves in the plane

In the proofs a knot diagram `D` is the sum of two knot diagrams when it runs through the crossings
of the first one on the left half of the circle, through those of the second one on the right half,
and has no other crossings.  The official connected sum is that of the codes of the diagrams.  The
sums in the sense of the proofs are the curves through the crossings of both diagrams on the two
halves of the circle whose codes are official connected sums.

## Main results

* `Published2.Links.PlaneSum.isPlaneSum_iff`: two diagrams with crossings.
* `Published2.Links.PlaneSum.isPlaneSum_iff_left`, `Published2.Links.PlaneSum.isPlaneSum_iff_right`:
  a diagram and a curve without crossings.
-/

open Diagram Diagram.PlaneDiagram

namespace Published2.Links.PlaneSum

variable {D₁ D₂ D : PlaneDiagram 1} {X Y : Σ P : PD, P.Orientation}

/-- The knot diagram `D` runs through the crossings of `E` as `E` does: at the same parameters, with
the same tangent vectors and the same branches on top. -/
def FollowsAtCrossings (D E : PlaneDiagram 1) : Prop :=
  ∀ t, E 0 t ∈ E.crossings →
    D 0 t = E 0 t ∧ deriv (D 0) t = deriv (E 0) t ∧ (D.IsOver 0 t ↔ E.IsOver 0 t)

/-- A diagram that runs through the crossings of another one has them as crossings. -/
theorem crossings_subset (h : FollowsAtCrossings D D₁) : D₁.crossings ⊆ D.crossings := by
  rintro p ⟨i, j, s, t, hs, ht, hne⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h1 := (h s (hs ▸ ⟨0, 0, s, t, hs, ht, hne⟩)).1
  have h2 := (h t (ht ▸ ⟨0, 0, s, t, hs, ht, hne⟩)).1
  exact ⟨0, 0, s, t, h1.trans hs, h2.trans ht, hne⟩

/-- A diagram meets the crossings of another one only at the parameters of that one. -/
theorem mem_crossings_of_apply (h : FollowsAtCrossings D D₁) {t : ℝ} (ht : D 0 t ∈ D₁.crossings) :
    D₁ 0 t ∈ D₁.crossings := by
  obtain ⟨i, j, s, s', hs, hs', hne⟩ := id ht
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h1 := (h s (hs ▸ ht)).1.trans hs
  have h2 := (h s' (hs' ▸ ht)).1.trans hs'
  obtain h3 | h3 | h3 := D.no_triple (h1.trans h2.symm) h2
  · exact (hne h3).elim
  · rwa [← D₁.apply_eq_of_sameParam h3, hs']
  · rwa [← D₁.apply_eq_of_sameParam h3, hs]

/-- The curve `D` runs through the crossings of `E` as `E` does, all of them on the left half of the
circle. -/
def FollowsLeft (D E : PlaneDiagram 1) : Prop :=
  FollowsAtCrossings D E ∧ ∀ t, E 0 t ∈ E.crossings → Real.cos t < 0

/-- The curve `D` runs through the crossings of `E` as `E` does, all of them on the right half of
the circle. -/
def FollowsRight (D E : PlaneDiagram 1) : Prop :=
  FollowsAtCrossings D E ∧ ∀ t, E 0 t ∈ E.crossings → 0 < Real.cos t

/-- The curve `D` is the sum of two knot diagrams in the sense of the proofs exactly when it runs
through the crossings of `D₁` on the left half of the circle and through those of `D₂` on the right
half and has as many crossings as both together. -/
theorem isPlaneSum_iff_crossingNumber : IsPlaneSum D₁ D₂ D ↔ FollowsLeft D D₁ ∧ FollowsRight D D₂ ∧
    D.crossingNumber = D₁.crossingNumber + D₂.crossingNumber := by
  have key (h₁ : FollowsLeft D D₁) (h₂ : FollowsRight D D₂) :
      D₁.crossings ∪ D₂.crossings ⊆ D.crossings ∧
        (D₁.crossings ∪ D₂.crossings).ncard = D₁.crossings.ncard + D₂.crossings.ncard := by
    have hd : Disjoint D₁.crossings D₂.crossings := Set.disjoint_left.2 fun p hp hp' => by
      obtain ⟨i, -, t, -, ht, -⟩ := id hp'
      obtain rfl : i = 0 := Subsingleton.elim _ _
      subst ht
      have := h₁.2 t (mem_crossings_of_apply h₁.1 ((h₂.1 t hp').1 ▸ hp))
      exact lt_asymm this (h₂.2 t hp')
    exact ⟨Set.union_subset (crossings_subset h₁.1) (crossings_subset h₂.1),
      Set.ncard_union_eq hd D₁.finite_crossings D₂.finite_crossings⟩
  constructor
  · intro h
    have h₁ : FollowsLeft D D₁ := ⟨h.left, h.cos_neg⟩
    have h₂ : FollowsRight D D₂ := ⟨h.right, h.cos_pos⟩
    obtain ⟨hs, hn⟩ := key h₁ h₂
    refine ⟨h₁, h₂, ?_⟩
    rw [crossingNumber, crossingNumber, crossingNumber, ← hn]
    refine congrArg _ (Set.Subset.antisymm (fun p hp => ?_) hs)
    obtain ⟨i, -, t, -, ht, -⟩ := id hp
    obtain rfl : i = 0 := Subsingleton.elim _ _
    subst ht
    exact ((h.mem_crossings_iff t).1 hp).imp (fun h => (h₁.1 t h).1 ▸ h) fun h => (h₂.1 t h).1 ▸ h
  · rintro ⟨h₁, h₂, h⟩
    obtain ⟨hs, hn⟩ := key h₁ h₂
    have he := Set.eq_of_subset_of_ncard_le hs (h.trans hn.symm).le D.finite_crossings
    refine ⟨h₁.2, h₂.2, fun t => ⟨fun ht => ?_, fun ht => ?_⟩, h₁.1, h₂.1⟩
    · exact (he.ge ht).imp (mem_crossings_of_apply h₁.1) (mem_crossings_of_apply h₂.1)
    · exact hs (ht.imp (fun h => (h₁.1 t h).1 ▸ h) fun h => (h₂.1 t h).1 ▸ h)

/-- **Connected sums of knot diagrams.** Let `D₁` and `D₂` be knot diagrams with crossings. The
curve `D` is their sum in the sense of the proofs exactly when it runs through the crossings of `D₁`
on the left half of the circle and through those of `D₂` on the right half, and an official
connected sum of their codes is a code of `D`. -/
theorem isPlaneSum_iff (hX : X.1.Presents X.2 D₁) (hY : Y.1.Presents Y.2 D₂)
    (nX : X.1.numCrossings ≠ 0) (nY : Y.1.numCrossings ≠ 0) :
    IsPlaneSum D₁ D₂ D ↔ FollowsLeft D D₁ ∧ FollowsRight D D₂ ∧ ∃ a b,
      (OrientedDiagram.connectedSum X Y a b).1.Presents
        (OrientedDiagram.connectedSum X Y a b).2 D := by
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := h.exists_presents_connectSum hX hY nX nY
    exact ⟨⟨h.left, h.cos_neg⟩, ⟨h.right, h.cos_pos⟩, ⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  · rintro ⟨h₁, h₂, a, b, h⟩
    refine isPlaneSum_iff_crossingNumber.2 ⟨h₁, h₂, ?_⟩
    rw [← h.numCrossings_eq, ← hX.numCrossings_eq, ← hY.numCrossings_eq]
    rfl

/-- If the second diagram has no crossings, then the curve `D` is the sum exactly when it runs
through the crossings of the first diagram on the left half of the circle and a code of that diagram
is a code of `D`. -/
theorem isPlaneSum_iff_left (n₂ : D₂.crossings = ∅) (hX : X.1.Presents X.2 D₁) :
    IsPlaneSum D₁ D₂ D ↔ FollowsLeft D D₁ ∧ X.1.Presents X.2 D := by
  refine ⟨fun h => ⟨⟨h.left, h.cos_neg⟩, h.presents_left n₂ hX⟩, fun ⟨h₁, h⟩ => ?_⟩
  refine isPlaneSum_iff_crossingNumber.2 ⟨h₁, ⟨fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · simp [n₂] at ht
  · simp [n₂] at ht
  · rw [← h.numCrossings_eq, ← hX.numCrossings_eq, D₂.crossingNumber_eq_zero_iff.2 n₂, add_zero]

/-- If the first diagram has no crossings, then the curve `D` is the sum exactly when it runs
through the crossings of the second diagram on the right half of the circle and a code of that
diagram is a code of `D`. -/
theorem isPlaneSum_iff_right (n₁ : D₁.crossings = ∅) (hY : Y.1.Presents Y.2 D₂) :
    IsPlaneSum D₁ D₂ D ↔ FollowsRight D D₂ ∧ Y.1.Presents Y.2 D := by
  refine ⟨fun h => ⟨⟨h.right, h.cos_pos⟩, h.presents_right n₁ hY⟩, fun ⟨h₂, h⟩ => ?_⟩
  refine isPlaneSum_iff_crossingNumber.2 ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, h₂, ?_⟩
  · simp [n₁] at ht
  · simp [n₁] at ht
  · rw [← h.numCrossings_eq, ← hY.numCrossings_eq, D₁.crossingNumber_eq_zero_iff.2 n₁, zero_add]

end Published2.Links.PlaneSum
