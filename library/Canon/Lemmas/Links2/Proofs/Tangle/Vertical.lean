import Canon.Other.Proofs.Knot.Tangle.Basic
import Canon.Tangle.Elementary
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat

/-!
# The vertical tangle

`Canon.Tangle.vertical n` consists of the vertical segments over the points `1, …, n`, run upwards.
It is the tangle `TangleB.strands` of `n` upward letters, moved to the right by one half, and for an
even number of strands its picture in the plane is the flat tangle `FlatTangle.vert`.

## Main results

* `Published2.Links.VerticalTangle.strands_arc_eq`: the strands of the two tangles run through the
  same points, up to a translation by one half.
* `Published2.Links.VerticalTangle.image_vertical_eq_image_carrier`: hence the tangles cover the
  same points, up to this translation.
* `Published2.Links.VerticalTangle.image_vertical_eq_image_vert`: the vertical tangle of `2 n`
  strands is the flat tangle `FlatTangle.vert n` in the plane `y = 0`.
* `Published2.Links.VerticalTangle.shadow_vertical_eq_vert_iff`: the picture of the vertical tangle
  of `m` strands is `FlatTangle.vert n` exactly for `m = 2 n`.
-/

open Canon Set

namespace Published2.Links.VerticalTangle

variable {n : ℕ}

/-- The points of the vertical tangle: those of the vertical segments over `1, …, n`. -/
theorem mem_image_vertical {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ (Tangle.vertical n).image ↔
      ∃ k : Fin n, ∃ t ∈ Icc (0 : ℝ) 1, !₂[(k : ℝ) + 1, 0, t] = p := by
  simp only [Tangle.image, mem_iUnion]
  constructor
  · rintro ⟨k | k, h⟩
    · exact ⟨k, h⟩
    · exact k.elim0
  · rintro ⟨k, h⟩
    exact ⟨Sum.inl k, h⟩

/-- The `i`-th strand of the official tangle of `n` upward strands is the `i`-th strand of the
vertical tangle, moved to the left by one half and run through in the same way. -/
theorem strands_arc_eq (i : Fin n) (t : ℝ) :
    (TangleB.strands (List.replicate n false)).arc (i.cast (by simp)) t =
      ((Tangle.vertical n).arc i t 0 - 1 / 2, (Tangle.vertical n).arc i t 1,
        (Tangle.vertical n).arc i t 2) := by
  simp only [TangleB.strands, Tangle.vertical, TangleB.Curve.strand, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp; ring
  · simp
  · simp

/-- The vertical tangle on `n` points covers the same points as the official tangle of `n` upward
strands moved to the right by one half. -/
theorem image_vertical_eq_image_carrier (n : ℕ) :
    (Tangle.vertical n).image =
      (fun p : ℝ × ℝ × ℝ => !₂[p.1 + 1 / 2, p.2.1, p.2.2]) ''
        (TangleB.strands (List.replicate n false)).carrier := by
  ext p
  rw [mem_image_vertical]
  constructor
  · rintro ⟨k, t, ht, rfl⟩
    refine ⟨_, Or.inl (mem_iUnion.2 ⟨k.cast (by simp), t, ht, rfl⟩), ?_⟩
    rw [strands_arc_eq]
    simp [Tangle.vertical]
  · rintro ⟨_, h | h, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.cast (by simp) = i := ⟨i.cast (by simp), rfl⟩
      refine ⟨k, t, ht, ?_⟩
      rw [strands_arc_eq]
      simp [Tangle.vertical]
    · obtain ⟨j, -⟩ := mem_iUnion.1 h
      exact j.elim0

/-- The vertical tangle on `2 n` points is the flat tangle of `2 n` vertical segments, drawn in the
plane `y = 0`. -/
theorem image_vertical_eq_image_vert (n : ℕ) :
    (Tangle.vertical (2 * n)).image =
      (fun x : ℝ × ℝ => !₂[x.1, 0, x.2]) '' FlatTangle.vert n := by
  ext p
  simp only [mem_image_vertical, FlatTangle.vert, mem_image, mem_iUnion]
  constructor
  · rintro ⟨k, t, ht, rfl⟩
    exact ⟨_, ⟨k, t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, t, ht, rfl⟩, rfl⟩
    exact ⟨k, t, ht, rfl⟩

/-- The picture in the plane of the vertical tangle on `m` points is the flat tangle
`FlatTangle.vert n` exactly when `m = 2 n`. -/
theorem shadow_vertical_eq_vert_iff (m n : ℕ) :
    (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 2)) '' (Tangle.vertical m).image =
      FlatTangle.vert n ↔ m = 2 * n := by
  have key : ∀ (m k : ℕ), (((k : ℝ) + 1, (0 : ℝ)) : ℝ × ℝ) ∈
      (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 2)) '' (Tangle.vertical m).image ↔ k < m := by
    intro m k
    simp only [mem_image, mem_image_vertical]
    constructor
    · rintro ⟨_, ⟨l, t, -, rfl⟩, h⟩
      have h0 : (l : ℝ) + 1 = k + 1 := congrArg Prod.fst h
      have h1 : (l : ℕ) = k := by exact_mod_cast add_right_cancel h0
      exact h1 ▸ l.2
    · intro h
      exact ⟨_, ⟨⟨k, h⟩, 0, by simp, rfl⟩, by simp⟩
  have flat : (fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 2)) '' (Tangle.vertical (2 * n)).image =
      FlatTangle.vert n := by
    rw [image_vertical_eq_image_vert, image_image]
    simp
  constructor
  · intro h
    rw [← flat] at h
    have h' : ∀ k, k < m ↔ k < 2 * n := fun k => by rw [← key m k, ← key (2 * n) k, h]
    exact le_antisymm (not_lt.1 fun hlt => lt_irrefl _ ((h' _).1 hlt))
      (not_lt.1 fun hlt => lt_irrefl _ ((h' _).2 hlt))
  · rintro rfl
    exact flat

end Published2.Links.VerticalTangle
