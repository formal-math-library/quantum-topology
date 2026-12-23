/-
Round circles about real points in a standard sphere with holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowCircle

/-!
# Round cuts of a standard sphere with holes

A round circle about a real point in a disc with holes on the real axis leaves two discs with a
row of holes: its inside, and its outside, in which the disc bounded by the circle is one hole.

## Main definitions

* `FurtherTheorems.MaximalMarkings.IsRoundCut`: the circle lies in the disc with holes.
* `FurtherTheorems.MaximalMarkings.innerHoles`, `FurtherTheorems.MaximalMarkings.outerHoles`: the two
  rows.

## Main results

* `FurtherTheorems.MaximalMarkings.IsRoundCut.openRowDisc_inner`: the inside.
* `FurtherTheorems.MaximalMarkings.IsRoundCut.openRowDisc_outer`: the outside.
-/

open Metric Set Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The circle of radius `r` about the real point `b` lies in the disc of radius `R` without the
disjoint discs about the points of `a`, which are real. -/
structure IsRoundCut (R : ℝ) (a : Finset ℂ) (b r : ℝ) : Prop where
  hole : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R
  disjoint : (a : Set ℂ).Pairwise fun z w => 1 < dist z w
  pos : 0 < r
  subset : sphere (b : ℂ) r ⊆ openHoledDisc R a

/-- The holes inside the circle. -/
def innerHoles (a : Finset ℂ) (b r : ℝ) : Finset ℝ :=
  (a.image Complex.re).filter fun y => |y - b| < r

/-- The holes outside the circle, and the disc which it bounds. -/
def outerHoles (a : Finset ℂ) (b r : ℝ) : Finset ℝ :=
  insert b ((a.image Complex.re).filter fun y => r < |y - b|)

/-- The radii of the holes outside the circle and of the disc which it bounds. -/
def outerRadius (b r y : ℝ) : ℝ :=
  if y = b then r else 1 / 2

namespace IsRoundCut

variable {R : ℝ} {a : Finset ℂ} {b r : ℝ}

/-- A statement about the centres of the holes. -/
theorem forall_mem_iff (h : IsRoundCut R a b r) {p : ℂ → Prop} :
    (∀ z ∈ a, p z) ↔ ∀ y : ℝ, (y : ℂ) ∈ a → p y :=
  ⟨fun hp y hy => hp y hy, fun hp z hz => by
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [(h.hole z hz).1])
    exact e ▸ hp z.re (e.symm ▸ hz)⟩

/-- The centres of the holes as real numbers. -/
theorem mem_image_re (h : IsRoundCut R a b r) {y : ℝ} : y ∈ a.image Complex.re ↔ (y : ℂ) ∈ a := by
  rw [Finset.mem_image]
  refine ⟨?_, fun hy => ⟨y, hy, Complex.ofReal_re y⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact (h.forall_mem_iff (p := fun z => (z.re : ℂ) ∈ a)).2 (fun y hy => hy) z hz

/-- The circle lies between the holes of a row. -/
theorem isHoleRow (h : IsRoundCut R a b r) :
    IsHoleRow 0 R (a.image Complex.re) (fun _ => 1 / 2) ∧
      sphere (b : ℂ) r ⊆ openRowDisc 0 R (a.image Complex.re) fun _ => 1 / 2 := by
  have ha : ∀ z ∈ a, z.im = 0 := fun z hz => (h.hole z hz).1
  have hR : ((b + r : ℝ) : ℂ) ∈ ball 0 R := (h.subset (by
    rw [mem_sphere, dist_ofReal, add_sub_cancel_left, abs_of_pos h.pos])).1
  exact ⟨(isHoleRow_standard_iff ha).2 ⟨dist_nonneg.trans_lt (mem_ball.1 hR),
    fun z hz => (h.hole z hz).2, h.disjoint⟩, openRowDisc_standard ha ▸ h.subset⟩

/-- The circle keeps away from the outer circle and from the holes. -/
theorem bounds (h : IsRoundCut R a b r) :
    |b| + r < R ∧ ∀ y : ℝ, (y : ℂ) ∈ a → |y - b| + 1 / 2 < r ∨ r + 1 / 2 < |y - b| := by
  obtain ⟨h₁, h₂⟩ := h.isHoleRow.1.bounds h.pos h.isHoleRow.2
  rw [sub_zero] at h₁
  exact ⟨h₁, fun y hy => h₂ y (h.mem_image_re.2 hy)⟩

/-- A point inside the circle is inside the outer one and outside the holes outside. -/
theorem of_dist_le (h : IsRoundCut R a b r) {z : ℂ} (hz : dist z b ≤ r) :
    dist z 0 < R ∧ ∀ y : ℝ, (y : ℂ) ∈ a → ¬ |y - b| < r → 1 / 2 < dist z y := by
  refine ⟨?_, fun y hy hyb => ?_⟩
  · have := dist_triangle z b 0
    rw [dist_zero_right (b : ℂ), Complex.norm_real, Real.norm_eq_abs] at this
    linarith [h.bounds.1]
  · have := dist_triangle (y : ℂ) z b
    rw [dist_ofReal, dist_comm (y : ℂ)] at this
    rcases h.bounds.2 y hy with h' | h' <;> linarith

/-- A point outside the circle is outside the holes inside. -/
theorem of_le_dist (h : IsRoundCut R a b r) {z : ℂ} (hz : r ≤ dist z b) {y : ℝ} (hy : (y : ℂ) ∈ a)
    (hyb : ¬ r < |y - b|) : 1 / 2 < dist z y := by
  have := dist_triangle z y b
  rw [dist_ofReal] at this
  rcases h.bounds.2 y hy with h' | h' <;> linarith

/-- A statement about the holes inside the circle. -/
theorem forall_innerHoles_iff (h : IsRoundCut R a b r) {p : ℝ → Prop} :
    (∀ y ∈ innerHoles a b r, p y) ↔ ∀ y : ℝ, (y : ℂ) ∈ a → |y - b| < r → p y := by
  simp only [innerHoles, Finset.mem_filter, h.mem_image_re, and_imp]

/-- A statement about the holes outside the circle and the disc which it bounds. -/
theorem forall_outerHoles_iff (h : IsRoundCut R a b r) {p : ℝ → ℝ → Prop} :
    (∀ y ∈ outerHoles a b r, p y (outerRadius b r y)) ↔
      p b r ∧ ∀ y : ℝ, (y : ℂ) ∈ a → r < |y - b| → p y (1 / 2) := by
  have hne : ∀ y, r < |y - b| → outerRadius b r y = 1 / 2 := fun y hy => if_neg <| by
    rintro rfl
    simp only [sub_self, abs_zero] at hy
    linarith [h.pos]
  simp only [outerHoles, Finset.forall_mem_insert, Finset.mem_filter, h.mem_image_re, and_imp]
  exact and_congr (by rw [outerRadius, if_pos rfl]) (forall₃_congr fun y _ hy => by rw [hne y hy])

/-- The holes inside the circle form a row. -/
theorem isHoleRow_inner (h : IsRoundCut R a b r) :
    IsHoleRow b r (innerHoles a b r) fun _ => 1 / 2 :=
  h.isHoleRow.1.inner h.pos h.isHoleRow.2

/-- The holes outside the circle and the disc which it bounds form a row. -/
theorem isHoleRow_outer (h : IsRoundCut R a b r) :
    IsHoleRow 0 R (outerHoles a b r) (outerRadius b r) := by
  have e : Function.update (fun _ => 1 / 2) b r = outerRadius b r :=
    funext fun y => Function.update_apply _ _ _ _
  exact e ▸ h.isHoleRow.1.outer h.pos h.isHoleRow.2

/-- The inside of the circle. -/
theorem openRowDisc_inner (h : IsRoundCut R a b r) :
    openRowDisc b r (innerHoles a b r) (fun _ => 1 / 2) = openHoledDisc R a ∩ ball (b : ℂ) r := by
  ext z
  simp only [openRowDisc, openHoledDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall,
    exists_prop, not_exists, not_and, not_le, mem_inter_iff, h.forall_mem_iff,
    h.forall_innerHoles_iff]
  refine ⟨fun ⟨hz, hy⟩ => ⟨⟨(h.of_dist_le hz.le).1, fun y hya => ?_⟩, hz⟩,
    fun ⟨hz, hzb⟩ => ⟨hzb, fun y hy _ => hz.2 y hy⟩⟩
  by_cases hyb : |y - b| < r
  exacts [hy y hya hyb, (h.of_dist_le hz.le).2 y hya hyb]

/-- The closed inside of the circle. -/
theorem rowDisc_inner (h : IsRoundCut R a b r) :
    rowDisc b r (innerHoles a b r) (fun _ => 1 / 2) = holedDisc R a ∩ closedBall (b : ℂ) r := by
  ext z
  simp only [rowDisc, holedDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall, exists_prop,
    not_exists, not_and, not_lt, mem_inter_iff, h.forall_mem_iff, h.forall_innerHoles_iff]
  refine ⟨fun ⟨hz, hy⟩ => ⟨⟨(h.of_dist_le hz).1.le, fun y hya => ?_⟩, hz⟩,
    fun ⟨hz, hzb⟩ => ⟨hzb, fun y hy _ => hz.2 y hy⟩⟩
  by_cases hyb : |y - b| < r
  exacts [hy y hya hyb, ((h.of_dist_le hz).2 y hya hyb).le]

/-- The outside of the circle. -/
theorem openRowDisc_outer (h : IsRoundCut R a b r) :
    openRowDisc 0 R (outerHoles a b r) (outerRadius b r) =
      openHoledDisc R a \ closedBall (b : ℂ) r := by
  ext z
  simp only [openRowDisc, openHoledDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall,
    exists_prop, not_exists, not_and, not_le, h.forall_mem_iff, Complex.ofReal_zero]
  rw [h.forall_outerHoles_iff (p := fun y s => s < dist z y)]
  refine ⟨fun ⟨hz, hzb, hy⟩ => ⟨⟨hz, fun y hya => ?_⟩, hzb⟩,
    fun ⟨hz, hzb⟩ => ⟨hz.1, hzb, fun y hy _ => hz.2 y hy⟩⟩
  by_cases hyb : r < |y - b|
  exacts [hy y hya hyb, h.of_le_dist hzb.le hya hyb]

/-- The closed outside of the circle. -/
theorem rowDisc_outer (h : IsRoundCut R a b r) :
    rowDisc 0 R (outerHoles a b r) (outerRadius b r) = holedDisc R a \ ball (b : ℂ) r := by
  ext z
  simp only [rowDisc, holedDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall, exists_prop,
    not_exists, not_and, not_lt, h.forall_mem_iff, Complex.ofReal_zero]
  rw [h.forall_outerHoles_iff (p := fun y s => s ≤ dist z y)]
  refine ⟨fun ⟨hz, hzb, hy⟩ => ⟨⟨hz, fun y hya => ?_⟩, hzb⟩,
    fun ⟨hz, hzb⟩ => ⟨hz.1, hzb, fun y hy _ => hz.2 y hy⟩⟩
  by_cases hyb : r < |y - b|
  exacts [hy y hya hyb, (h.of_le_dist hzb hya hyb).le]

end IsRoundCut

end FurtherTheorems.MaximalMarkings
