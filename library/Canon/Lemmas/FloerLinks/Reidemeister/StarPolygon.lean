/-
Polygons seen whole from a point, by computation with natural numbers.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.LatticePicture

/-!
# Star-shaped polygons with integer corners

The triangles between the sides of a polygon and a point, the polygon being on the left of its
sides, meet in the hulls of common corners when each pair of them is parted at the point, and a
segment meets such a triangle in common ends when a side of the triangle or the segment parts them.
Both are decided with natural numbers.

* `FloerLinks.quarterPoint`, `FloerLinks.quarters`: points counted in quarters.
* `FloerLinks.isFan`: the criterion for the triangles.
* `FloerLinks.isClear`: the criterion for a triangle and a segment.
* `FloerLinks.hull_inter_of_isFan`, `FloerLinks.hull_inter_of_isClear`: how they meet.
-/

open GlFoam GlFoam.Witness

namespace FloerLinks

/-- The point with the given coordinates, counted in quarters from the point `(-16, -16)`. -/
noncomputable def quarterPoint (z : ℕ × ℕ) : ℝ × ℝ :=
  ((z.1 : ℝ) / 4 - 16, (z.2 : ℝ) / 4 - 16)

/-- The coordinates of a lattice point in quarters from `(-16, -16)`. -/
def quarters (z : ℤ × ℤ) : ℕ × ℕ :=
  (4 * (z.1 + 16).toNat, 4 * (z.2 + 16).toNat)

/-- A lattice point in quarters. -/
theorem intPoint_eq_quarterPoint {z : ℤ × ℤ} (h : (-16, -16) ≤ z) :
    intPoint z = quarterPoint (quarters z) := by
  have key : ∀ {a : ℤ}, -16 ≤ a → (((a + 16).toNat : ℕ) : ℝ) = a + 16 := fun {a} ha => by
    have := Int.toNat_of_nonneg (show 0 ≤ a + 16 by omega)
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
  simp [intPoint, quarterPoint, quarters, key h.1, key h.2]

/-- Different quarters give different points. -/
theorem quarterPoint_injective : Function.Injective quarterPoint := fun z w h => by
  simp [quarterPoint, Prod.ext_iff] at h
  exact Prod.ext h.1 h.2

/-- The point `z` is on the left of the way from `p` to `q`. -/
def isLeft (p q z : ℕ × ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.add (Nat.mul p.2 q.1) (Nat.mul q.2 z.1)) (Nat.mul z.2 p.1))
    (Nat.add (Nat.add (Nat.mul p.1 q.2) (Nat.mul q.1 z.2)) (Nat.mul z.1 p.2))

/-- The criterion in real coordinates. -/
theorem isLeft_iff {p q z : ℕ × ℕ} : isLeft p q z = true ↔
    0 < det2 (quarterPoint q - quarterPoint p) (quarterPoint z - quarterPoint p) := by
  have e : det2 (quarterPoint q - quarterPoint p) (quarterPoint z - quarterPoint p) =
      (((p.1 * q.2 + q.1 * z.2 + z.1 * p.2 : ℕ) : ℝ) -
        (p.2 * q.1 + q.2 * z.1 + z.2 * p.1 : ℕ)) / 16 := by
    simp only [det2, quarterPoint, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  rw [show isLeft p q z = Nat.blt (p.2 * q.1 + q.2 * z.1 + z.2 * p.1)
    (p.1 * q.2 + q.1 * z.2 + z.1 * p.2) from rfl, Nat.blt_eq, e, ← Nat.cast_lt (α := ℝ), ← sub_pos]
  exact ⟨fun h => by positivity, fun h => by linarith⟩

/-- The linear form `det2 u`. -/
theorem exists_det2_form (u : ℝ × ℝ) : ∃ f : ℝ × ℝ →ₗ[ℝ] ℝ, ∀ z, f z = det2 u z :=
  ⟨u.1 • LinearMap.snd ℝ ℝ ℝ - u.2 • LinearMap.fst ℝ ℝ ℝ, fun z => by simp [det2]⟩

/-- Hulls parted by the line through `p` in the direction `u` meet on it. -/
theorem hull_inter_of_det2 {A B : Set (ℝ × ℝ)} (p u : ℝ × ℝ) (hA : ∀ a ∈ A, det2 u (a - p) ≤ 0)
    (hB : ∀ b ∈ B, 0 ≤ det2 u (b - p)) :
    convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ {a ∈ A | det2 u (a - p) = 0} := by
  obtain ⟨f, hf⟩ := exists_det2_form u
  have e : ∀ z, det2 u (z - p) = f z - f p := fun z => by rw [← hf, map_sub]
  simp only [e, sub_nonpos, sub_nonneg, sub_eq_zero] at hA hB ⊢
  exact hull_inter_hull_subset f _ hA hB

/-- **Hulls parted by a way**: a set on its left, with its ends, meets points on its right, or
ends, in the hull of the common points. -/
theorem hull_inter_of_beyond {A B : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (hp : p ∈ A) (hq : q ∈ A)
    (hA : ∀ a ∈ A, 0 ≤ det2 (q - p) (a - p))
    (hB : ∀ b ∈ B, det2 (q - p) (b - p) < 0 ∨ b = p ∨ b = q) :
    convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
  rw [Set.inter_comm]
  refine (hull_inter_of_det2 p (q - p) (fun b hb => ?_) hA).trans (convexHull_mono ?_)
  · rcases hB b hb with h | rfl | rfl
    exacts [h.le, by simp [det2], by simp [det2, mul_comm]]
  · rintro b ⟨hb, h0⟩
    rcases hB b hb with h | rfl | rfl
    exacts [absurd h0 h.ne, ⟨hp, hb⟩, ⟨hq, hb⟩]

/-- **Triangles parted at a common corner**: `c d C` comes after `a b C` round the corner `C`. -/
theorem hull_inter_of_next {a b c d C : ℝ × ℝ} (hab : 0 < det2 (b - a) (C - a))
    (hcd : 0 < det2 (d - c) (C - c)) (hc : b = c ∨ 0 < det2 (b - C) (c - C))
    (hd : 0 ≤ det2 (b - C) (d - C)) :
    convexHull ℝ {a, b, C} ∩ convexHull ℝ {c, d, C} ⊆ convexHull ℝ ({a, b, C} ∩ {c, d, C}) := by
  have hfc : 0 ≤ det2 (b - C) (c - C) := by
    rcases hc with rfl | hc
    exacts [by simp [det2, mul_comm], hc.le]
  have hfa : det2 (b - C) (a - C) < 0 := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hab ⊢
    linarith
  have h₀ : det2 (b - C) (b - C) = 0 := by simp [det2, mul_comm]
  have h₁ : det2 (b - C) (C - C) = 0 := by simp [det2]
  have hA : ∀ z ∈ ({a, b, C} : Set (ℝ × ℝ)), det2 (b - C) (z - C) ≤ 0 := by
    rintro z (rfl | rfl | rfl)
    exacts [hfa.le, h₀.le, h₁.le]
  have hB : ∀ z ∈ ({c, d, C} : Set (ℝ × ℝ)), 0 ≤ det2 (b - C) (z - C) := by
    rintro z (rfl | rfl | rfl)
    exacts [hfc, hd, h₁.ge]
  have hbC : {z ∈ ({a, b, C} : Set (ℝ × ℝ)) | det2 (b - C) (z - C) = 0} ⊆ {b, C} := by
    rintro z ⟨rfl | h, h0⟩
    exacts [absurd h0 hfa.ne, h]
  rintro x ⟨hx, hx'⟩
  have hx₁ := convexHull_mono hbC (hull_inter_of_det2 C (b - C) hA hB ⟨hx, hx'⟩)
  rcases hc with rfl | hc
  · refine convexHull_mono ?_ hx₁
    rintro z (rfl | rfl) <;> simp
  · have hneg : ∀ z, det2 (C - b) (z - C) = - det2 (b - C) (z - C) := fun z => by
      simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    have hx₂ : x ∈ convexHull ℝ {d, C} := by
      refine convexHull_mono ?_ (hull_inter_of_det2 (A := {c, d, C}) (B := {a, b, C}) C (C - b)
        (fun z hz => by rw [hneg]; linarith [hB z hz])
        (fun z hz => by rw [hneg]; linarith [hA z hz])
        ⟨hx', hx⟩)
      rintro z ⟨rfl | h, h0⟩
      · rw [hneg] at h0
        linarith
      · exact h
    have hcb : det2 (c - C) (b - C) < 0 := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at hc ⊢
      linarith
    have hcd' : 0 < det2 (c - C) (d - C) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at hcd ⊢
      linarith
    refine convexHull_mono ?_ (hull_inter_of_det2 (A := {b, C}) (B := {d, C}) C (c - C) ?_ ?_
      ⟨hx₁, hx₂⟩)
    · rintro z ⟨rfl | rfl, h0⟩
      exacts [absurd h0 hcb.ne, by simp]
    · rintro z (rfl | rfl)
      exacts [hcb.le, by simp [det2]]
    · rintro z (rfl | rfl)
      exacts [hcd'.le, by simp [det2]]

/-! ### The criteria -/

/-- The corners of the triangle between a side and the point `C`. -/
def triangle (C : ℕ × ℕ) (t : (ℕ × ℕ) × ℕ × ℕ) : Set (ℝ × ℝ) :=
  {quarterPoint t.1, quarterPoint t.2, quarterPoint C}

/-- Two points are the same. -/
def isSame (z w : ℕ × ℕ) : Bool := Nat.beq z.1 w.1 && Nat.beq z.2 w.2

/-- The criterion says so. -/
theorem isSame_iff {z w : ℕ × ℕ} : isSame z w = true ↔ z = w := by
  rw [isSame, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Prod.ext_iff]

/-- The side `t'` comes after `t` round `C`, at most half a turn on. -/
def isNext (C : ℕ × ℕ) (t t' : (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  (isSame t.2 t'.1 || isLeft C t.2 t'.1) && !isLeft t.2 C t'.2

/-- The point `C` is on the left of the sides, and of two sides one comes after the other. -/
def isFan (C : ℕ × ℕ) : List ((ℕ × ℕ) × ℕ × ℕ) → Bool
  | [] => true
  | t :: T => isLeft t.1 t.2 C && T.all (fun t' => isNext C t t' || isNext C t' t) && isFan C T

/-- The point `C` is on the left of the sides of a fan. -/
theorem isLeft_of_isFan {C : ℕ × ℕ} : ∀ {T : List ((ℕ × ℕ) × ℕ × ℕ)}, isFan C T = true →
    ∀ t ∈ T, isLeft t.1 t.2 C = true
  | [], _, _, ht => by simp at ht
  | t :: T, h, t', ht => by
    simp only [isFan, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    exacts [h.1.1, isLeft_of_isFan h.2 t' ht]

/-- A side that comes after another gives a triangle parted from that of the other. -/
theorem hull_inter_of_isNext {C : ℕ × ℕ} {t t' : (ℕ × ℕ) × ℕ × ℕ} (ht : isLeft t.1 t.2 C = true)
    (ht' : isLeft t'.1 t'.2 C = true) (h : isNext C t t' = true) :
    convexHull ℝ (triangle C t) ∩ convexHull ℝ (triangle C t') ⊆
      convexHull ℝ (triangle C t ∩ triangle C t') := by
  simp only [isNext, Bool.and_eq_true, Bool.or_eq_true, isSame_iff, Bool.not_eq_true',
    ← Bool.not_eq_true, isLeft_iff, not_lt] at h
  refine hull_inter_of_next (isLeft_iff.1 ht) (isLeft_iff.1 ht') (h.1.imp_left (congrArg _)) ?_
  have := h.2
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at this ⊢
  linarith

/-- **The triangles of a fan** meet in the hulls of their common corners. -/
theorem hull_inter_of_isFan {C : ℕ × ℕ} : ∀ {T : List ((ℕ × ℕ) × ℕ × ℕ)}, isFan C T = true →
    ∀ t ∈ T, ∀ t' ∈ T, convexHull ℝ (triangle C t) ∩ convexHull ℝ (triangle C t') ⊆
      convexHull ℝ (triangle C t ∩ triangle C t')
  | [], _, _, ht => by simp at ht
  | s :: T, h, t, ht => by
    have hleft := isLeft_of_isFan h
    simp only [isFan, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    have key : ∀ t' ∈ T, convexHull ℝ (triangle C s) ∩ convexHull ℝ (triangle C t') ⊆
        convexHull ℝ (triangle C s ∩ triangle C t') := fun t' ht' => by
      have hs := hleft s List.mem_cons_self
      have hs' := hleft t' (List.mem_cons_of_mem _ ht')
      rcases h.1.2 t' ht' with e | e
      · exact hull_inter_of_isNext hs hs' e
      · rw [Set.inter_comm, Set.inter_comm (triangle C s)]
        exact hull_inter_of_isNext hs' hs e
    intro t' ht'
    rcases List.mem_cons.1 ht with rfl | hT <;> rcases List.mem_cons.1 ht' with rfl | hT'
    · rw [Set.inter_self, Set.inter_self]
    · exact key t' hT'
    · rw [Set.inter_comm, Set.inter_comm (triangle C t)]
      exact key t hT
    · exact hull_inter_of_isFan h.2 t hT t' hT'

/-- The point `z` is on the right of the way from `p` to `q`, or one of its ends. -/
def isBeyond (p q z : ℕ × ℕ) : Bool :=
  isLeft q p z || (isSame z p || isSame z q)

/-- A side of the triangle between the side `t` and `C`, or the segment `y`, parts the two. -/
def isClear (C : ℕ × ℕ) (y t : (ℕ × ℕ) × ℕ × ℕ) : Bool :=
  (isBeyond t.1 t.2 y.1 && isBeyond t.1 t.2 y.2) ||
    (isBeyond y.1 y.2 C && (isBeyond y.1 y.2 t.1 && isBeyond y.1 y.2 t.2) ||
      (isBeyond y.2 y.1 C && (isBeyond y.2 y.1 t.1 && isBeyond y.2 y.1 t.2) ||
        (isBeyond t.2 C y.1 && isBeyond t.2 C y.2 || isBeyond C t.1 y.1 && isBeyond C t.1 y.2)))

/-- **A clear segment** meets the triangle in the hull of common ends. -/
theorem hull_inter_of_isClear {C : ℕ × ℕ} {y t : (ℕ × ℕ) × ℕ × ℕ} (ht : isLeft t.1 t.2 C = true)
    (h : isClear C y t = true) :
    convexHull ℝ (triangle C t) ∩ segment ℝ (quarterPoint y.1) (quarterPoint y.2) ⊆
      convexHull ℝ (triangle C t ∩ {quarterPoint y.1, quarterPoint y.2}) := by
  have hb : ∀ {p q z : ℕ × ℕ}, isBeyond p q z = true →
      det2 (quarterPoint q - quarterPoint p) (quarterPoint z - quarterPoint p) < 0 ∨
        quarterPoint z = quarterPoint p ∨ quarterPoint z = quarterPoint q := by
    intro p q z h
    simp only [isBeyond, Bool.or_eq_true, isSame_iff, isLeft_iff] at h
    rcases h with h | rfl | rfl
    · left
      simp only [det2, Prod.fst_sub, Prod.snd_sub] at h ⊢
      linarith
    exacts [.inr (.inl rfl), .inr (.inr rfl)]
  have hC := isLeft_iff.1 ht
  rw [← convexHull_pair]
  simp only [isClear, Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at hC
  rcases h with h | h | h | h | h
  · refine hull_inter_of_beyond (p := quarterPoint t.1) (q := quarterPoint t.2) (by simp [triangle])
      (by simp [triangle]) ?_ ?_
    · rintro z (rfl | rfl | rfl) <;> simp only [det2, Prod.fst_sub, Prod.snd_sub] <;> linarith
    · rintro z (rfl | rfl)
      exacts [hb h.1, hb h.2]
  · rw [Set.inter_comm, Set.inter_comm (triangle C t)]
    refine hull_inter_of_beyond (p := quarterPoint y.1) (q := quarterPoint y.2) (by simp)
      (by simp) ?_ ?_
    · rintro z (rfl | rfl) <;> simp only [det2, Prod.fst_sub, Prod.snd_sub] <;> linarith
    · rintro z (rfl | rfl | rfl)
      exacts [hb h.2.1, hb h.2.2, hb h.1]
  · rw [Set.inter_comm, Set.inter_comm (triangle C t)]
    refine hull_inter_of_beyond (p := quarterPoint y.2) (q := quarterPoint y.1) (by simp)
      (by simp) ?_ ?_
    · rintro z (rfl | rfl) <;> simp only [det2, Prod.fst_sub, Prod.snd_sub] <;> linarith
    · rintro z (rfl | rfl | rfl)
      exacts [hb h.2.1, hb h.2.2, hb h.1]
  · refine hull_inter_of_beyond (p := quarterPoint t.2) (q := quarterPoint C) (by simp [triangle])
      (by simp [triangle]) ?_ ?_
    · rintro z (rfl | rfl | rfl) <;> simp only [det2, Prod.fst_sub, Prod.snd_sub] <;> linarith
    · rintro z (rfl | rfl)
      exacts [hb h.1, hb h.2]
  · refine hull_inter_of_beyond (p := quarterPoint C) (q := quarterPoint t.1) (by simp [triangle])
      (by simp [triangle]) ?_ ?_
    · rintro z (rfl | rfl | rfl) <;> simp only [det2, Prod.fst_sub, Prod.snd_sub] <;> linarith
    · rintro z (rfl | rfl)
      exacts [hb h.1, hb h.2]

end FloerLinks
