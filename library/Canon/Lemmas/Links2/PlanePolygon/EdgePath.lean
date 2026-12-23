import Canon.Published2.Polygon.Simple
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The path along the edges of a polygon

The edges of a polygon, each without its last point, cover the boundary. The polygon is simple
exactly if no point is covered twice.

## Main results

* `Published2.Polygon.isSimple_iff_injOn_edgePath`: the simple polygons.
-/

open Set

namespace Published2.Polygon

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {n : ℕ} {p : Polygon P n}

namespace IsSimple

/-- The ends of a side of a simple polygon are different. -/
theorem ne_finRotate (hp : IsSimple p) (i : Fin n) : p i ≠ p (finRotate n i) := fun h => by
  have h1 := hp.injective h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by have := hp.three_le; omega⟩
  simp [finRotate_apply] at h1

/-- A side of a simple polygon passes through no point twice. -/
theorem edgePath_injective (hp : IsSimple p) (i : Fin n) : Function.Injective (p.edgePath ℝ i) :=
  AffineMap.lineMap_injective ℝ (hp.ne_finRotate i)

/-- Two points of sides of a simple polygon coincide only if they are the same point of the same
side, or both are end points. -/
theorem eq_or_of_edgePath_eq (hp : IsSimple p) {i j : Fin n} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : p.edgePath ℝ i s = p.edgePath ℝ j t) :
    i = j ∧ s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  by_cases hij : i = j
  · subst hij
    exact Or.inl ⟨rfl, hp.edgePath_injective i h⟩
  · have h1 := hp.inter_subset i j hij ⟨⟨s, hs, rfl⟩, ⟨t, ht, h.symm⟩⟩
    have key : ∀ (k : Fin n) (u : ℝ), p.edgePath ℝ k u ∈ ({p k, p (finRotate n k)} : Set P) →
        u = 0 ∨ u = 1 := by
      rintro k u (hk | hk)
      · exact .inl (hp.edgePath_injective k (hk.trans (AffineMap.lineMap_apply_zero _ _).symm))
      · exact .inr (hp.edgePath_injective k (hk.trans (AffineMap.lineMap_apply_one _ _).symm))
    exact Or.inr ⟨key i s h1.1, key j t (h ▸ h1.2)⟩

/-- Without their ends the sides of a simple polygon have no common point. -/
theorem injOn_edgePath (hp : IsSimple p) :
    InjOn (fun x : Fin n × ℝ => p.edgePath ℝ x.1 x.2) (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨i, s⟩ ⟨-, hs0, hs1⟩ ⟨j, t⟩ ⟨-, ht0, ht1⟩ h
  rcases hp.eq_or_of_edgePath_eq ⟨hs0, hs1.le⟩ ⟨ht0, ht1.le⟩ h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · rfl
  · obtain rfl := h1.resolve_right hs1.ne
    obtain rfl := h2.resolve_right ht1.ne
    have h3 : p i = p j := (AffineMap.lineMap_apply_zero _ _).symm.trans
      (h.trans (AffineMap.lineMap_apply_zero _ _))
    rw [hp.injective h3]

end IsSimple

/-- The edges of a polygon, each without its end, cover the boundary. -/
theorem boundary_eq_image (p : Polygon P n) :
    p.boundary ℝ = (fun x : Fin n × ℝ => p.edgePath ℝ x.1 x.2) '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  ext x
  simp only [Polygon.boundary, mem_iUnion]
  constructor
  · rintro ⟨i, t, ⟨ht0, ht1⟩, rfl⟩
    rcases ht1.lt_or_eq with ht | rfl
    · exact ⟨(i, t), ⟨trivial, ht0, ht⟩, rfl⟩
    · exact ⟨(finRotate n i, 0), ⟨trivial, by norm_num⟩,
        (AffineMap.lineMap_apply_zero _ _).trans (AffineMap.lineMap_apply_one _ _).symm⟩
  · rintro ⟨⟨i, t⟩, ⟨-, ht0, ht1⟩, rfl⟩
    exact ⟨i, t, ⟨ht0, ht1.le⟩, rfl⟩

/-- A polygon is simple exactly if it has a vertex and the path that runs through its edges one
after the other, each from its start, included, to its end, left out, passes through no point
twice. -/
theorem isSimple_iff_injOn_edgePath : IsSimple p ↔ n ≠ 0 ∧
    InjOn (fun x : Fin n × ℝ => p.edgePath ℝ x.1 x.2) (univ ×ˢ Ico (0 : ℝ) 1) := by
  refine ⟨fun hp => ⟨by have := hp.three_le; omega, hp.injOn_edgePath⟩, ?_⟩
  rintro ⟨h0, h⟩
  have h' : ∀ i j s t, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
      p.edgePath ℝ i s = p.edgePath ℝ j t → i = j ∧ s = t := fun i j s t hs ht e =>
    Prod.mk.inj (@h (i, s) ⟨trivial, hs⟩ (j, t) ⟨trivial, ht⟩ e)
  have hz : ∀ i, p.edgePath ℝ i 0 = p i := fun i => AffineMap.lineMap_apply_zero _ _
  have ho : ∀ i, p.edgePath ℝ i 1 = p.edgePath ℝ (finRotate n i) 0 := fun i => by
    rw [hz]; exact AffineMap.lineMap_apply_one _ _
  have hm (a b : P) : AffineMap.lineMap a b (1 / 2 : ℝ) = midpoint ℝ a b := by
    rw [one_div, ← invOf_eq_inv]; rfl
  refine ⟨?_, fun i j e => ?_, ?_⟩
  · by_contra! hn
    interval_cases n
    · exact h0 rfl
    · have := h' 0 0 0 (1 / 2) (by norm_num) (by norm_num) (by simp [Polygon.edgePath])
      norm_num at this
    · have := h' 0 1 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        ((hm _ _).trans ((midpoint_comm _ _).trans (hm _ _).symm))
      norm_num at this
  · exact (h' i j 0 0 (by norm_num) (by norm_num) (by rw [hz, hz, e])).1
  · rintro i j hij x ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, ⟨t, ⟨ht0, ht1⟩, e⟩⟩
    replace e : p.edgePath ℝ j t = p.edgePath ℝ i s := e
    change p.edgePath ℝ i s ∈ _
    rcases hs1.lt_or_eq with hs | rfl <;> rcases ht1.lt_or_eq with ht | rfl
    · exact absurd (h' i j s t ⟨hs0, hs⟩ ⟨ht0, ht⟩ e.symm).1 hij
    · rw [ho] at e
      obtain ⟨rfl, rfl⟩ := h' _ i 0 s (by norm_num) ⟨hs0, hs⟩ e
      simp [hz]
    · rw [ho] at e ⊢
      obtain ⟨rfl, rfl⟩ := h' j _ t 0 ⟨ht0, ht⟩ (by norm_num) e
      simp [hz]
    · rw [ho, ho] at e
      exact absurd ((finRotate n).injective
        (h' _ _ 0 0 (by norm_num) (by norm_num) e).1).symm hij

end Published2.Polygon
