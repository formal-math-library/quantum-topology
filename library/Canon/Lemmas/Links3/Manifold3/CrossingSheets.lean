/-
Two sheets that cross in a product with two lines or circles.
-/
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Two crossing sheets

The product of a curve `C` with two copies of a line or circle `L` contains the sheets over a point
of one factor. They cross along a copy of the curve. For the line these are two planes of space, for
the circle two tori of the 3-torus. An open embedding of the real line in `L` orients them.

## Main definitions

* `Published3.CrossingSheets.first`, `Published3.CrossingSheets.second`: the two sheets.
* `Published3.CrossingSheets.firstBicollar`, `Published3.CrossingSheets.secondBicollar`: their
  positive normals.
-/

open Topology

namespace Published3.CrossingSheets

variable (C : Type*) {L : Type*} [TopologicalSpace C] [TopologicalSpace L] {e : ℝ → L}

/-- The sheet over the point `e 0` of the first factor. -/
def first (e : ℝ → L) : C(C × L, C × L × L) := ⟨fun q => (q.1, e 0, q.2), by fun_prop⟩

/-- The sheet over the point `e 0` of the second factor. -/
def second (e : ℝ → L) : C(C × L, C × L × L) := ⟨fun q => (q.1, q.2, e 0), by fun_prop⟩

/-- The positive normal of the first sheet is the direction of `e` in the first factor. -/
def firstBicollar (he : IsOpenEmbedding e) : (first C e).Bicollar where
  toFun := ⟨fun q => (q.1.1, e q.2, q.1.2), by have := he.continuous; fun_prop⟩
  isOpenEmbedding := ((Homeomorph.prodAssoc C L L).trans
    ((Homeomorph.refl C).prodCongr (Homeomorph.prodComm L L))).isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap he)
  zero _ := rfl

/-- The positive normal of the second sheet is the direction of `e` in the second factor. -/
def secondBicollar (he : IsOpenEmbedding e) : (second C e).Bicollar where
  toFun := ⟨fun q => (q.1.1, q.1.2, e q.2), by have := he.continuous; fun_prop⟩
  isOpenEmbedding := (Homeomorph.prodAssoc C L L).isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap he)
  zero _ := rfl

theorem mem_range_first (x : C × L × L) : x ∈ Set.range (first C e) ↔ x.2.1 = e 0 :=
  ⟨by rintro ⟨q, rfl⟩; rfl, fun h => ⟨(x.1, x.2.2), by simp [first, ← h]⟩⟩

theorem mem_range_second (x : C × L × L) : x ∈ Set.range (second C e) ↔ x.2.2 = e 0 :=
  ⟨by rintro ⟨q, rfl⟩; rfl, fun h => ⟨(x.1, x.2.1), by simp [second, ← h]⟩⟩

/-- The coordinates about the common curve of the two sheets. -/
def coordinates (q : (Set.range (first C e) ∩ Set.range (second C e) : Set (C × L × L)) × ℝ × ℝ) :
    C × L × L :=
  (q.1.1.1, e q.2.1, e q.2.2)

theorem isOpenEmbedding_coordinates (he : IsOpenEmbedding e) :
    IsOpenEmbedding (coordinates C (e := e)) := by
  let h : (Set.range (first C e) ∩ Set.range (second C e) : Set (C × L × L)) ≃ₜ C :=
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, e 0, e 0), (mem_range_first C _).2 rfl, (mem_range_second C _).2 rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Prod.ext
        ((mem_range_first C _).1 p.2.1).symm ((mem_range_second C _).1 p.2.2).symm))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact h.isOpenEmbedding.prodMap (he.prodMap he)

theorem coordinates_zero
    (p : (Set.range (first C e) ∩ Set.range (second C e) : Set (C × L × L))) :
    coordinates C (p, 0, 0) = p :=
  Prod.ext rfl (Prod.ext
    ((mem_range_first C _).1 p.2.1).symm ((mem_range_second C _).1 p.2.2).symm)

theorem exists_coordinates_eq (p : C) (a b : ℝ) : ∃ q, coordinates C (e := e) q = (p, e a, e b) ∧
    q.2 = (a, b) :=
  ⟨(⟨(p, e 0, e 0), (mem_range_first C _).2 rfl, (mem_range_second C _).2 rfl⟩, a, b), rfl, rfl⟩

theorem mem_image_coordinates (Q : ℝ → ℝ → Prop) (x : C × L × L) :
    x ∈ coordinates C (e := e) '' {q | Q q.2.1 q.2.2} ↔ ∃ a b, Q a b ∧ x.2 = (e a, e b) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, _, hq, rfl⟩
  · rintro ⟨a, b, hab, h⟩
    obtain ⟨q, hq, hqab⟩ := exists_coordinates_eq C (e := e) x.1 a b
    refine ⟨q, ?_, hq.trans (Prod.ext rfl h.symm)⟩
    rw [Set.mem_ofPred_eq, hqab]
    exact hab

/-- In the square `[-1, 1] × [-1, 1]` the lines `a + b = ±1` consist of the ends of the cross
`a = 0 ∨ b = 0` and of two strips that join them. -/
theorem abs_add_eq_one_iff {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a + b| = 1 ↔
    (a = 0 ∨ b = 0) ∧ ¬ |a| + |b| < 1 ∨ 0 ≤ a * b ∧ |a| + |b| = 1 := by
  constructor
  · intro h
    rcases le_or_gt 0 (a * b) with hab | hab
    · exact Or.inr ⟨hab, (abs_add_eq_add_abs_iff a b).2 (mul_nonneg_iff.1 hab) ▸ h⟩
    · exfalso
      obtain ⟨ha1, ha2⟩ := abs_le.1 ha
      obtain ⟨hb1, hb2⟩ := abs_le.1 hb
      rcases mul_neg_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases (abs_eq zero_le_one).1 h with h | h <;> linarith
  · rintro (⟨rfl | rfl, h⟩ | ⟨h, h'⟩)
    · rw [abs_zero, zero_add, not_lt] at h
      rw [zero_add, le_antisymm hb h]
    · rw [abs_zero, add_zero, not_lt] at h
      rw [add_zero, le_antisymm ha h]
    · rw [(abs_add_eq_add_abs_iff a b).2 (mul_nonneg_iff.1 h), h']

end Published3.CrossingSheets
