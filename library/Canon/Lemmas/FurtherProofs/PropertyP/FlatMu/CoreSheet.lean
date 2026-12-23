/-
The part of a sheet off the holes and its pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Ring

/-!
# The core of a sheet

The sheets of the product of a circle and a surface of genus two are used away from the boundaries
of their holes.  The point `(3 + 4 I) / 20` is fixed by the gluing map and lies in a horizontal and
in a vertical strip off the holes; the segments from it to the points of the strips fill the pieces
into which the slice at the time zero is cut.

## Main definitions

* `FurtherProofs.PropertyP.coreSheet`: the sheet off larger holes.
* `FurtherProofs.PropertyP.coreHorizontal`, `FurtherProofs.PropertyP.coreVertical`: the strips.
* `FurtherProofs.PropertyP.ringPoint`: the base point.
* `FurtherProofs.PropertyP.sheetPiece`: the pieces.
-/

open scoped ContDiff Manifold
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The sheet off the closed squares of side `7 / 25` about the Gaussian integers. -/
def coreSheet : Set (ℝ × ℂ) :=
  {x | ∀ m n : ℤ, 7 / 50 < |x.2.re - m| ∨ 7 / 50 < |x.2.im - n|}

/-- The product of the line and a horizontal strip. -/
def coreHorizontal : Set (ℝ × ℂ) := {x | x.2.im ∈ Ioo (7 / 50 : ℝ) (43 / 50)}

/-- The product of the line and a vertical strip. -/
def coreVertical : Set (ℝ × ℂ) := {x | x.2.re ∈ Ioo (7 / 50 : ℝ) (43 / 50)}

/-- The point `(3 + 4 I) / 20` of the circle of radius `1 / 4`. -/
def ringPoint : ℂ := ⟨3 / 20, 1 / 5⟩

/-- The two intervals of length `7 / 10` which cover the circle. -/
def pieceInterval : Fin 2 → Set ℝ := ![Ioo (-1 / 10) (3 / 5), Ioo (2 / 5) (11 / 10)]

/-- The pieces of the sheet near the time zero. -/
def sheetPiece (i j : Fin 2) : Set (ℝ × ℂ) :=
  {x | |x.1| < 1 / 10 ∧ x.2.re ∈ pieceInterval i ∧ x.2.im ∈ pieceInterval j ∧
    ∀ m n : ℤ, 1 / 18 < Complex.normSq (x.2 - ⟨m, n⟩)}

theorem ringInversion_ringPoint : ringInversion ringPoint = ringPoint := by
  have h : (16 * Complex.normSq ringPoint)⁻¹ = 1 := by
    norm_num [ringPoint, Complex.normSq_apply]
  rw [ringInversion, h, one_smul]

theorem ringPoint_mem_gluingRing : ringPoint ∈ gluingRing := by
  constructor <;> norm_num [ringPoint, Complex.normSq_apply, abs_of_pos]

theorem isOpen_coreHorizontal : IsOpen coreHorizontal :=
  isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_snd)

theorem isOpen_coreVertical : IsOpen coreVertical :=
  isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_snd)

theorem convex_coreHorizontal : Convex ℝ coreHorizontal :=
  (convex_Ioo _ _).linear_preimage (Complex.imLm.comp (LinearMap.snd ℝ ℝ ℂ))

theorem convex_coreVertical : Convex ℝ coreVertical :=
  (convex_Ioo _ _).linear_preimage (Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ))

theorem coreHorizontal_subset : coreHorizontal ⊆ coreSheet := fun _ hx _ n =>
  Or.inr (lt_abs_sub_intCast_of_lt hx.1 (hx.2.trans_eq (by norm_num)) n)

theorem coreVertical_subset : coreVertical ⊆ coreSheet := fun _ hx m _ =>
  Or.inl (lt_abs_sub_intCast_of_lt hx.1 (hx.2.trans_eq (by norm_num)) m)

theorem coreSheet_subset : coreSheet ⊆ sheet := fun _ hx m n =>
  (hx m n).imp (fun h => lt_trans (by norm_num) h) fun h => lt_trans (by norm_num) h

theorem ringPoint_mem_coreHorizontal (t : ℝ) : (t, ringPoint) ∈ coreHorizontal := by
  norm_num [coreHorizontal, ringPoint]

theorem ringPoint_mem_coreVertical (t : ℝ) : (t, ringPoint) ∈ coreVertical := by
  norm_num [coreVertical, ringPoint]

theorem pieceInterval_subset (i : Fin 2) : pieceInterval i ⊆ Ioo (-1 / 10 : ℝ) (11 / 10) := by
  fin_cases i
  exacts [Ioo_subset_Ioo le_rfl (by norm_num), Ioo_subset_Ioo (by norm_num) le_rfl]

/-- A point off a strip is near a whole number. -/
theorem exists_abs_sub_le {i : Fin 2} {r : ℝ} (hr : r ∈ pieceInterval i)
    (h : r ∉ Ioo (7 / 50 : ℝ) (43 / 50)) : ∃ m : ℤ, |r - m| ≤ 7 / 50 := by
  have h1 := pieceInterval_subset i hr
  rcases le_or_gt r (7 / 50) with h2 | h2
  · exact ⟨0, abs_le.2 ⟨by push_cast; linarith [h1.1], by simpa using h2⟩⟩
  · have h3 : 43 / 50 ≤ r := not_lt.1 fun h3 => h ⟨h2, h3⟩
    exact ⟨1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith [h1.2]⟩⟩

/-- The pieces lie in the union of the two strips. -/
theorem sheetPiece_subset (i j : Fin 2) : sheetPiece i j ⊆ coreHorizontal ∪ coreVertical := by
  rintro x ⟨-, hi, hj, hx⟩
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  obtain ⟨n, hn⟩ := exists_abs_sub_le hj h1
  obtain ⟨m, hm⟩ := exists_abs_sub_le hi h2
  have h3 := hx m n
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h3
  nlinarith [abs_le.1 hn, abs_le.1 hm, abs_nonneg (x.2.re - m), abs_nonneg (x.2.im - n),
    sq_abs (x.2.re - m), sq_abs (x.2.im - n)]

end FurtherProofs.PropertyP
