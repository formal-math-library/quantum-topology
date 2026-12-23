/-
The axes of a parametrised torus in the surface of the torus circle.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.Gluing.CorePath
import Canon.Lemmas.BorderedFloer.Gluing.SurfaceEmbedding
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.BorderedFloer.TorusSurface
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops

/-!
# The axes in the surface of the torus circle

When the square coordinates of the polygon, turned, give a parametrisation `φ` of a torus, the two
axes of `φ` are the segments from the centre to the middles of the sides: the diameters of the
marked disc followed by the cores.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsTorusPair`: compatible maps of the plane and of the surface.

## Main results

* `FloerTheory.BorderedUniqueness.IsTorusPair.axis_eq_front`, `IsTorusPair.axis_eq_back`: the axes.
* `FloerTheory.BorderedUniqueness.IsTorusPair.axis_mem_markedDisc_iff`: their parts in the disc.
* `FloerTheory.BorderedUniqueness.IsTorusPair.exists_axis_or_open`: the axes and the open square.
-/

open Set Function BorderedFloer BorderedFloer.AnalyticDiagramTest BorderedFloer.PointedMatchedCircle
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*}

/-- The maps `φ` and `ψ` parametrise one torus, and `ψ` is `φ` in the turned coordinates of the
square. -/
structure IsTorusPair (φ : ℝ × ℝ → M) (ψ : torusCircle.Surface → M) : Prop where
  /-- The fibres are the translates of the lattice. -/
  apply_eq_iff : ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))
  /-- The map of the surface in the coordinates of the square. -/
  apply_mk : ∀ x : Metric.closedBall (0 : ℂ) 1, ψ (Surface.mk x) =
    φ (-(TorusSurface.squareCoord x).2, -(TorusSurface.squareCoord x).1)
  /-- The map of the surface is injective. -/
  injective : Injective ψ

/-- The coordinates are homogeneous. -/
theorem squareCoord_ofReal_mul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    TorusSurface.squareCoord ((r : ℂ) * z) = r • TorusSurface.squareCoord z := by
  have h : TorusSurface.toSquare ((r : ℂ) * z) = (r : ℂ) * TorusSurface.toSquare z := by
    rcases hr.eq_or_lt with rfl | hr'
    · simp [TorusSurface.toSquare]
    simp only [TorusSurface.toSquare, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hr, ← mul_add]
    rw [mul_div_mul_left _ _ hr'.ne']
    ring
  simp only [TorusSurface.squareCoord, h, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ext <;> simp <;> ring

/-- The middles of the sides in the coordinates of the square. -/
theorem squareCoord_middle (q : Fin (4 * 1)) :
    TorusSurface.squareCoord (sidePoint q (1 / 2)) =
      ![((1 / 2 : ℝ), (0 : ℝ)), (0, -(1 / 2)), (-(1 / 2), 0), (0, 1 / 2)] q := by
  obtain ⟨a0, a1, a2, a3⟩ := TorusSurface.squareCoord_side (1 / 2) ⟨by norm_num, by norm_num⟩
  have hb : (Real.cos (π * (1 / 2) / 2) - Real.sin (π * (1 / 2) / 2)) /
      (2 * (Real.cos (π * (1 / 2) / 2) + Real.sin (π * (1 / 2) / 2))) = 0 := by
    rw [show π * (1 / 2) / 2 = π / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_self,
      zero_div]
  rw [hb] at a0 a1 a2 a3
  simp only [neg_zero] at a1 a2 a3
  fin_cases q
  · simpa using a0
  · simpa using a1
  · simpa using a2
  · simpa using a3

/-- The point at the radius `r` on the way to the middle of the side of the end `q`. -/
def spokePoint (q : Fin (4 * 1)) (r : ℝ) : torusCircle.Surface :=
  Surface.polar torusCircle r (Gluing.middle q)

variable {φ : ℝ × ℝ → M} {ψ : torusCircle.Surface → M} (h : IsTorusPair φ ψ)

include h

/-- A spoke is a half of its axis. -/
theorem IsTorusPair.apply_spoke {s : Fin 2} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ψ (spokePoint (frontEnd s) r) = φ (axisPoint s (r / 2)) ∧
      ψ (spokePoint (backEnd s) r) = φ (axisPoint s (-(r / 2))) := by
  have key : ∀ q : Fin (4 * 1), ψ (spokePoint q r) =
      φ (-(r • TorusSurface.squareCoord (sidePoint q (1 / 2))).2,
        -(r • TorusSurface.squareCoord (sidePoint q (1 / 2))).1) := fun q => by
    have he : Gluing.middle q = (((q : ℕ) : ℝ) + 1 / 2) / (4 * (1 : ℕ)) := rfl
    rw [spokePoint, he, torusCircle.polar_eq_side hr, torusCircle.planePoint_of_le
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_sidePoint_eq, mul_one]
          exact hr.2), h.apply_mk, squareCoord_ofReal_mul hr.1]
  constructor <;> rw [key, squareCoord_middle] <;> fin_cases s <;>
    simp [axisPoint, frontEnd, backEnd, div_eq_mul_inv]

/-- The first half of an axis. -/
theorem IsTorusPair.axis_eq_front (s : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    φ (axisPoint s t) = ψ (spokePoint (frontEnd s) (2 * t)) := by
  rw [(h.apply_spoke ⟨by linarith [ht.1], by linarith [ht.2]⟩).1,
    show 2 * t / 2 = t by ring]

/-- The second half of an axis. -/
theorem IsTorusPair.axis_eq_back (s : Fin 2) {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    φ (axisPoint s t) = ψ (spokePoint (backEnd s) (2 * (1 - t))) := by
  rw [(h.apply_spoke ⟨by linarith [ht.2], by linarith [ht.1]⟩).2, h.apply_eq_iff]
  fin_cases s
  · exact ⟨0, 1, by simp [axisPoint]⟩
  · exact ⟨1, 0, by simp [axisPoint]⟩

/-- Every point of an axis is on a spoke. -/
theorem IsTorusPair.exists_spoke (s : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ q, torusCircle.matching q = s ∧ ∃ r ∈ Icc (0 : ℝ) 1,
      φ (axisPoint s t) = ψ (spokePoint q r) ∧ (r ≤ 1 / 2 ↔ t ≤ 1 / 4 ∨ 3 / 4 ≤ t) ∧
        (1 / 2 ≤ r ↔ t ∈ Icc (1 / 4 : ℝ) (3 / 4)) := by
  rcases le_total t (1 / 2) with hh | hh
  · refine ⟨_, matching_frontEnd s, 2 * t, ⟨by linarith [ht.1], by linarith⟩,
      h.axis_eq_front s ⟨ht.1, hh⟩, ⟨fun _ => .inl (by linarith), fun ht' => ?_⟩,
      ⟨fun _ => ⟨by linarith, by linarith⟩, fun ht' => by linarith [ht'.1]⟩⟩
    rcases ht' with ht' | ht' <;> linarith
  · refine ⟨_, matching_backEnd s, 2 * (1 - t), ⟨by linarith [ht.2], by linarith⟩,
      h.axis_eq_back s ⟨hh, ht.2⟩, ⟨fun _ => .inr (by linarith), fun ht' => ?_⟩,
      ⟨fun _ => ⟨by linarith, by linarith⟩, fun ht' => by linarith [ht'.2]⟩⟩
    rcases ht' with ht' | ht' <;> linarith

/-- The axes meet the marked disc in its diameters. -/
theorem IsTorusPair.axis_mem_markedDisc_iff (s : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    φ (axisPoint s t) ∈ ψ '' Surface.markedDisc torusCircle ↔ t ≤ 1 / 4 ∨ 3 / 4 ≤ t := by
  obtain ⟨q, -, r, hr, he, hle, -⟩ := h.exists_spoke s ht
  rw [he, h.injective.mem_set_image, ← hle]
  refine ⟨fun ⟨r', t', hr', hx⟩ => ?_, fun h1 => ⟨r, _, ⟨hr.1, h1⟩, rfl⟩⟩
  by_contra hgt
  rw [spokePoint, torusCircle.polar_eq_planePoint hr,
    torusCircle.polar_eq_planePoint ⟨hr'.1, hr'.2.trans (by norm_num)⟩] at hx
  have hn := congrArg norm (torusCircle.eq_of_planePoint_eq
    (by rw [Gluing.norm_polar hr'.1]; linarith [hr'.2])
    (by rw [Gluing.norm_polar hr.1]; exact hr.2) hx.symm)
  rw [Gluing.norm_polar hr'.1, Gluing.norm_polar hr.1] at hn
  linarith [hr'.2]

/-- The cores are the middle halves of the axes. -/
theorem IsTorusPair.mem_core_iff (s : Fin 2) (x : M) :
    x ∈ ψ '' Surface.handleCore torusCircle s ↔
      ∃ t ∈ Icc (1 / 4 : ℝ) (3 / 4), x = φ (axisPoint s t) := by
  constructor
  · rintro ⟨_, ⟨q, r, hq, hr, rfl⟩, rfl⟩
    have he : (((q : ℕ) : ℝ) + 1 / 2) / (4 * ((1 : ℕ) : ℝ)) = Gluing.middle q := rfl
    obtain ⟨s', hs', hq'⟩ := end_cases q
    obtain rfl : s = s' := hq.symm.trans hs'
    rw [he]
    rcases hq' with rfl | rfl
    · refine ⟨1 - r / 2, ⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      rw [h.axis_eq_back s ⟨by linarith [hr.2], by linarith [hr.1]⟩,
        show 2 * (1 - (1 - r / 2)) = r by ring]
      rfl
    · refine ⟨r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
      rw [h.axis_eq_front s ⟨by linarith [hr.1], by linarith [hr.2]⟩,
        show 2 * (r / 2) = r by ring]
      rfl
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨q, hq, r, hr, he, -, hge⟩ := h.exists_spoke s ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact he ▸ mem_image_of_mem ψ ⟨q, r, hq, ⟨hge.2 ht, hr.2⟩, rfl⟩

/-- Points of the axes, at parameters short of one, agree only when equal or both at the
crossing. -/
theorem IsTorusPair.axis_eq_iff {s s' : Fin 2} {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) :
    φ (axisPoint s t) = φ (axisPoint s' t') ↔ t = t' ∧ (t = 0 ∨ s = s') := by
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨i, j, hij⟩ := (h.apply_eq_iff _ _).1 he
    have key : ∀ {a b : ℝ} {n : ℤ}, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 → a = b + n → a = b := by
      intro a b n ha hb hab
      have h1 : (n : ℝ) < 1 := by linarith [ha.2, hb.1]
      have h2 : (-1 : ℝ) < n := by linarith [ha.1, hb.2]
      have : n = 0 := by
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      simpa [this] using hab
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hij
    fin_cases s <;> fin_cases s' <;> simp [axisPoint] at hij ⊢
    · exact key (n := j) ht ht' hij.2
    · have e1 := key (n := i) h0 ht' hij.1
      have e2 := key (n := j) ht h0 (by simpa using hij.2)
      exact ⟨by linarith, e2⟩
    · have e1 := key (n := i) ht h0 (by simpa using hij.1)
      have e2 := key (n := j) h0 ht' hij.2
      exact ⟨by linarith, e1⟩
    · exact key (n := i) ht ht' hij.1
  · rintro ⟨rfl, hs⟩
    rcases hs with rfl | rfl
    · simp [axisPoint]
    · rfl

/-- A point of the torus is on an axis or over the open square. -/
theorem IsTorusPair.exists_axis_or_open (z : torusCircle.Surface) :
    (∃ s, ∃ t ∈ Ico (0 : ℝ) 1, ψ z = φ (axisPoint s t)) ∨
      ∃ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ψ z = φ x := by
  induction z using Quot.ind with
  | mk u =>
    obtain ⟨x, hx⟩ : ∃ x, ψ (Quot.mk _ u) = φ x := ⟨_, h.apply_mk u⟩
    have he : φ x = φ (Int.fract x.1, Int.fract x.2) :=
      (h.apply_eq_iff _ _).2 ⟨⌊x.1⌋, ⌊x.2⌋, Prod.ext (Int.fract_add_floor x.1).symm
        (Int.fract_add_floor x.2).symm⟩
    rw [he] at hx
    rcases (Int.fract_nonneg x.1).eq_or_lt with h1 | h1
    · exact .inl ⟨0, _, ⟨Int.fract_nonneg x.2, Int.fract_lt_one _⟩, by rw [hx, ← h1]; rfl⟩
    rcases (Int.fract_nonneg x.2).eq_or_lt with h2 | h2
    · exact .inl ⟨1, _, ⟨Int.fract_nonneg x.1, Int.fract_lt_one _⟩, by rw [hx, ← h2]; rfl⟩
    · exact .inr ⟨_, ⟨⟨h1, Int.fract_lt_one _⟩, h2, Int.fract_lt_one _⟩, hx⟩

/-- The open square is mapped injectively, off the axes. -/
theorem IsTorusPair.open_square {x : ℝ × ℝ} (hx : x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, φ x = φ y → x = y) ∧
      ∀ s t, φ x ≠ φ (axisPoint s t) := by
  have key : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → ∀ n : ℤ, a = b + n → b ∈ Ioo (0 : ℝ) 1 ∨ b = 0 →
      n = 0 ∧ b ≠ 0 := by
    intro a b ha n hab hb
    have hb' : 0 ≤ b ∧ b < 1 := by
      rcases hb with hb | rfl
      exacts [⟨hb.1.le, hb.2⟩, ⟨le_rfl, one_pos⟩]
    have h1 : (n : ℝ) < 1 := by linarith [ha.2, hb'.1]
    have h2 : (-1 : ℝ) < n := by linarith [ha.1, hb'.2]
    have hn : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    exact ⟨hn, fun e => by simp [hn, e] at hab; exact ha.1.ne' hab⟩
  refine ⟨fun y hy he => ?_, fun s t he => ?_⟩
  · obtain ⟨i, j, hij⟩ := (h.apply_eq_iff _ _).1 he
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hij ⊢
    obtain ⟨rfl, -⟩ := key hx.1 i hij.1 (.inl hy.1)
    obtain ⟨rfl, -⟩ := key hx.2 j hij.2 (.inl hy.2)
    simpa using hij
  · obtain ⟨i, j, hij⟩ := (h.apply_eq_iff _ _).1 he
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at hij
    unfold axisPoint at hij
    split_ifs at hij
    · exact (key hx.1 i hij.1 (.inr rfl)).2 rfl
    · exact (key hx.2 j hij.2 (.inr rfl)).2 rfl

end FloerTheory.BorderedUniqueness

end
