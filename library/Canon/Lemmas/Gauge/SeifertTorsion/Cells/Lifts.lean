/-
Lifted cells of the lattice against the staircases.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.StairCurve

/-!
# Lifted cells against the staircases

An open cell of the lattice does not change sides of a staircase, and where the chain of a
staircase or a band has a non-zero coefficient, one translate of the cell lies in it.

* `Gauge.SeifertTorsion.side`: the open sides of a cell.
* `Gauge.SeifertTorsion.Slope.height_const`: the sign is constant on an open cell.
* `Gauge.SeifertTorsion.Slope.exists_height_eq_zero_of_arc`,
  `Gauge.SeifertTorsion.Slope.exists_height_eq_zero_of_fibre`,
  `Gauge.SeifertTorsion.Slope.exists_height_band`: translates in the staircases and the bands.
-/

open Set

noncomputable section

namespace Gauge.SeifertTorsion

/-- The open side of a lattice cell: the interval after `i`, or the point `i`. -/
def side (f : Bool) (i : ℤ) : Set ℝ := bif f then Ioo (i : ℝ) (i + 1) else {(i : ℝ)}

/-- Every number is on one side. -/
theorem exists_mem_side (x : ℝ) : ∃ f, x ∈ side f ⌊x⌋ := by
  rcases (Int.floor_le x).eq_or_lt with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h, Int.lt_floor_add_one x⟩

namespace Slope

variable (s : Slope) (h : ℤ)

/-- An open cell does not change sides of a staircase. -/
theorem height_const (k : ℤ) {f g : Bool} {i j : ℤ} {x x' : ℝ × ℝ}
    (hx : x ∈ side f i ×ˢ side g j) (hx' : x' ∈ side f i ×ˢ side g j) :
    (0 ≤ s.height h k x → 0 ≤ s.height h k x') ∧ (s.height h k x ≤ 0 → s.height h k x' ≤ 0) := by
  have key : (0 < s.height h k x ∧ 0 < s.height h k x') ∨
      (s.height h k x < 0 ∧ s.height h k x' < 0) ∨ (s.height h k x = s.height h k x') := by
    have par : ∀ {t : ℝ} {m : ℤ}, t ∈ Ioo (m : ℝ) (m + 1) → t - m ∈ Ioo (0 : ℝ) 1 :=
      fun ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := x'
    obtain ⟨a1, a2⟩ := hx
    obtain ⟨b1, b2⟩ := hx'
    cases f <;> cases g <;> simp only [side, cond_true, cond_false,
        mem_singleton_iff] at a1 a2 b1 b2
    · exact Or.inr (Or.inr (by rw [a1, a2, b1, b2]))
    · subst a1; subst b1
      obtain ⟨u1, u2, u3⟩ := s.height_fibre_sign h k i j (par a2)
      obtain ⟨v1, v2, v3⟩ := s.height_fibre_sign h k i j (par b2)
      rw [add_sub_cancel] at u1 u2 u3 v1 v2 v3
      rcases le_or_gt (k * h) (min (s.low (i - 1, j)) (s.low (i, j))) with e | e
      · exact Or.inl ⟨u1 e, v1 e⟩
      rcases le_or_gt (k * h) (max (s.low (i - 1, j)) (s.low (i, j))) with e' | e'
      · exact Or.inr (Or.inr ((u3 e e').trans (v3 e e').symm))
      · exact Or.inr (Or.inl ⟨u2 e', v2 e'⟩)
    · subst a2; subst b2
      obtain ⟨u1, u2, u3⟩ := s.height_arc_sign h k i j (par a1)
      obtain ⟨v1, v2, v3⟩ := s.height_arc_sign h k i j (par b1)
      rw [add_sub_cancel] at u1 u2 u3 v1 v2 v3
      rcases le_or_gt (k * h) (s.low (i, j)) with e | e
      · exact Or.inl ⟨u1 e, v1 e⟩
      rcases le_or_gt (k * h) (s.low (i, j - 1)) with e' | e'
      · exact Or.inr (Or.inr ((u3 e e').trans (v3 e e').symm))
      · exact Or.inr (Or.inl ⟨u2 e', v2 e'⟩)
    · obtain ⟨u1, u2⟩ := s.height_square_sign h k i j (par a1) (par a2)
      obtain ⟨v1, v2⟩ := s.height_square_sign h k i j (par b1) (par b2)
      simp only [add_sub_cancel] at u1 u2 v1 v2
      rcases le_or_gt (k * h) (s.low (i, j)) with e | e
      · exact Or.inl ⟨u1 e, v1 e⟩
      · exact Or.inr (Or.inl ⟨u2 e, v2 e⟩)
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | e
  · exact ⟨fun _ => b.le, fun hle => absurd a hle.not_gt⟩
  · exact ⟨fun hle => absurd a hle.not_gt, fun _ => b.le⟩
  · exact ⟨fun hle => e ▸ hle, fun hle => e ▸ hle⟩

variable {s h}

/-- The level is the least translation above the staircase. -/
theorem level_le_iff (hh : 0 < h) {k e : ℤ} {x : ℤ × ℤ} :
    s.level h k x ≤ e ↔ k * h ≤ s.low x + e * (2 * h) := by
  rw [level, neg_le, Int.le_ediv_iff_mul_le (by omega), neg_mul]
  omega

/-- The least value on the corners after a translation. -/
theorem low_translate (x : ℤ × ℤ) (e : ℤ) :
    s.low (x.1 + 2 * h * s.b * e, x.2 + 2 * h * s.a * e) = s.low x + e * (2 * h) := by
  simp only [low]
  linear_combination (2 * h * e) * s.det

/-- An arc with a non-zero coefficient has a translate in the staircase. -/
theorem exists_height_eq_zero_of_arc (hh : 0 < h) {k i j : ℤ}
    (hc : s.arcCoeff h (1 : ℤ) k (i, j) ≠ 0) :
    ∃ e, ∀ x ∈ side true (i + 2 * h * s.b * e) ×ˢ side false (j + 2 * h * s.a * e),
      s.height h k x = 0 := by
  refine ⟨s.level h k (i, j - 1), ?_⟩
  rintro ⟨x1, x2⟩ ⟨hx1, (rfl : x2 = _)⟩
  have hle : s.level h k (i, j - 1) < s.level h k (i, j) := by
    rcases lt_trichotomy (s.level h k (i, j - 1)) (s.level h k (i, j)) with hl | hl | hl
    · exact hl
    · simp [arcCoeff, hl] at hc
    · exfalso
      have h1 := (level_le_iff (s := s) hh (k := k) (x := (i, j))
        (e := s.level h k (i, j))).1 le_rfl
      have h2 : k * h ≤ s.low (i, j - 1) + s.level h k (i, j) * (2 * h) := by
        refine h1.trans ?_
        simp only [low]
        linarith [s.β_pos, mul_sub s.β (j + 1) 1]
      exact absurd ((level_le_iff hh).2 h2) (not_le.2 hl)
  have h1 : k * h ≤ s.low (i, j - 1) + s.level h k (i, j - 1) * (2 * h) :=
    (level_le_iff hh).1 le_rfl
  have h2 : s.low (i, j) + s.level h k (i, j - 1) * (2 * h) < k * h :=
    not_le.1 fun hle' => absurd ((level_le_iff hh).2 hle') (not_le.2 hle)
  obtain ⟨-, -, h3⟩ := s.height_arc_sign h k (i + 2 * h * s.b * s.level h k (i, j - 1))
    (j + 2 * h * s.a * s.level h k (i, j - 1))
    (u := x1 - ((i + 2 * h * s.b * s.level h k (i, j - 1) : ℤ) : ℝ))
    ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
  rw [add_sub_cancel] at h3
  refine h3 ?_ ?_
  · rw [low_translate (x := (i, j))]
    exact h2
  · rw [show j + 2 * h * s.a * s.level h k (i, j - 1) - 1 =
      (j - 1) + 2 * h * s.a * s.level h k (i, j - 1) by ring, low_translate (x := (i, j - 1))]
    exact h1

/-- An edge along the fibre with a non-zero coefficient has a translate in the staircase. -/
theorem exists_height_eq_zero_of_fibre (hh : 0 < h) {k i j : ℤ}
    (hc : s.fibreCoeff h (1 : ℤ) k (i, j) ≠ 0) :
    ∃ e, ∀ x ∈ side false (i + 2 * h * s.b * e) ×ˢ side true (j + 2 * h * s.a * e),
      s.height h k x = 0 := by
  set e := min (s.level h k (i - 1, j)) (s.level h k (i, j)) with he
  refine ⟨e, ?_⟩
  rintro ⟨x1, x2⟩ ⟨(rfl : x1 = _), hx2⟩
  have hne : s.level h k (i - 1, j) ≠ s.level h k (i, j) := fun hl => by
    simp [fibreCoeff, hl] at hc
  obtain ⟨-, -, h3⟩ := s.height_fibre_sign h k (i + 2 * h * s.b * e) (j + 2 * h * s.a * e)
    (u := x2 - ((j + 2 * h * s.a * e : ℤ) : ℝ)) ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  rw [add_sub_cancel, show i + 2 * h * s.b * e - 1 = (i - 1) + 2 * h * s.b * e by ring,
    low_translate (x := (i - 1, j)), low_translate (x := (i, j))] at h3
  have a := level_le_iff (s := s) hh (k := k) (e := e) (x := (i - 1, j))
  have b := level_le_iff (s := s) hh (k := k) (e := e) (x := (i, j))
  refine h3 ?_ ?_ <;> omega

/-- A square with a non-zero coefficient has a translate in the band. -/
theorem exists_height_band (hh : 0 < h) {k i j : ℤ}
    (hc : s.bandCoeff h (1 : ℤ) k (i, j) ≠ 0) :
    ∃ e, ∀ x ∈ side true (i + 2 * h * s.b * e) ×ˢ side true (j + 2 * h * s.a * e),
      0 ≤ s.height h k x ∧ s.height h (k + 1) x ≤ 0 := by
  set e := s.level h k (i, j)
  refine ⟨e, ?_⟩
  rintro ⟨x1, x2⟩ ⟨hx1, hx2⟩
  have h1 : k * h ≤ s.low (i, j) + e * (2 * h) := (level_le_iff hh).1 le_rfl
  have h2 : s.low (i, j) + e * (2 * h) < (k + 1) * h := by
    by_contra hle
    have hl := (level_le_iff (s := s) hh).2 (not_lt.1 hle)
    have hge : s.level h k (i, j) ≤ s.level h (k + 1) (i, j) := by
      rw [level_le_iff hh]
      have := (level_le_iff (s := s) hh (k := k + 1) (x := (i, j))
        (e := s.level h (k + 1) (i, j))).1 le_rfl
      linarith
    exact hc (by simp [bandCoeff, le_antisymm hge hl])
  have hu : x1 - ((i + 2 * h * s.b * e : ℤ) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
  have hv : x2 - ((j + 2 * h * s.a * e : ℤ) : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  obtain ⟨u1, -⟩ := s.height_square_sign h k _ _ hu hv
  obtain ⟨-, v2⟩ := s.height_square_sign h (k + 1) _ _ hu hv
  rw [add_sub_cancel, add_sub_cancel, low_translate (x := (i, j))] at u1 v2
  exact ⟨(u1 h1).le, (v2 h2).le⟩

end Slope

end Gauge.SeifertTorsion
