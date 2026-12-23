/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Plane

/-!
# Flat tetrahedra over the halves of a square

The diagonal of a square is pushed to one side.  The middle of the old diagonal is then an inner
point of one half.  Two flat tetrahedra have this point as a corner: one over the larger half, and
one over the other half and the gap between the diagonals.

## Main definitions

* `FurtherTheorems.GraphHQFT.bulge`: the diagonal is pushed.
* `FurtherTheorems.GraphHQFT.crease`: the flat tetrahedra.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsPair.chart_crease_eq_iff`: the lines of the tetrahedra in a
  region.
-/

open Function Set DefectTQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **The square with its diagonal pushed to one side.** -/
def bulge : C(I × Diamond, Diamond) where
  toFun z := ⟨(z.2.1.1 + z.1 * (1 - |z.2.1.1| - |z.2.1.2|) / 2, z.2.1.2), by
    have h := z.2.2
    have h₀ := z.1.2.1
    have h₁ := z.1.2.2
    have h₂ : (z.1 : ℝ) * (1 - |z.2.1.1| - |z.2.1.2|) ≤ 1 - |z.2.1.1| - |z.2.1.2| :=
      mul_le_of_le_one_left (by linarith) h₁
    have h₃ : 0 ≤ (z.1 : ℝ) * (1 - |z.2.1.1| - |z.2.1.2|) := mul_nonneg h₀ (by linarith)
    show |z.2.1.1 + z.1 * (1 - |z.2.1.1| - |z.2.1.2|) / 2| + |z.2.1.2| ≤ 1
    have := abs_add_le z.2.1.1 (z.1 * (1 - |z.2.1.1| - |z.2.1.2|) / 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ z.1 * (1 - |z.2.1.1| - |z.2.1.2|) / 2)] at this
    linarith⟩
  continuous_toFun := by fun_prop

theorem bulge_zero (p : Diamond) : bulge (0, p) = p :=
  Subtype.ext (Prod.ext (by simp [bulge]) rfl)

theorem bulge_of_eq (t : I) (p : Diamond) (hp : |p.1.1| + |p.1.2| = 1) : bulge (t, p) = p :=
  Subtype.ext (Prod.ext (by
    show p.1.1 + t * (1 - |p.1.1| - |p.1.2|) / 2 = p.1.1
    rw [show 1 - |p.1.1| - |p.1.2| = 0 by linarith, mul_zero, zero_div, add_zero]) rfl)

theorem bijective_bulge (t : I) : Bijective fun p => bulge (t, p) := by
  have h₀ := t.2.1
  have h₁ := t.2.2
  constructor
  · intro p p' (e : bulge (t, p) = bulge (t, p'))
    obtain ⟨h₃ : p.1.1 + t * (1 - |p.1.1| - |p.1.2|) / 2 =
        p'.1.1 + t * (1 - |p'.1.1| - |p'.1.2|) / 2, h₂ : p.1.2 = p'.1.2⟩ :=
      Prod.ext_iff.1 (congrArg Subtype.val e)
    refine Subtype.ext (Prod.ext ?_ h₂)
    rw [h₂] at h₃
    have h₄ : p.1.1 - p'.1.1 = t / 2 * (|p.1.1| - |p'.1.1|) := by linarith
    have h₅ := abs_abs_sub_abs_le_abs_sub p.1.1 p'.1.1
    have h₆ := congrArg abs h₄
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) / 2)] at h₆
    have h₇ : (t : ℝ) / 2 * |(|p.1.1| - |p'.1.1|)| ≤ 1 / 2 * |p.1.1 - p'.1.1| :=
      mul_le_mul (by linarith) h₅ (abs_nonneg _) (by norm_num)
    have h₈ : |p.1.1 - p'.1.1| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 h₈)
  · intro p
    have hp := p.2
    set r := 1 - |p.1.2| with hr
    have hr₀ : 0 ≤ r := by linarith [abs_nonneg p.1.1]
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc (a := -r) (b := r) (by linarith)
      (f := fun x => x + t * (r - |x|) / 2) (by fun_prop) (show p.1.1 ∈ _ by
        rw [abs_neg, abs_of_nonneg hr₀]
        have := abs_le.1 (show |p.1.1| ≤ r by linarith)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩)
    refine ⟨⟨(x, p.1.2), ?_⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
    · have := abs_le.2 hx
      show |x| + |p.1.2| ≤ 1
      linarith
    · rw [← hx']
      show x + t * (1 - |x| - |p.1.2|) / 2 = x + t * (r - |x|) / 2
      rw [hr]
      ring

/-- The corner of a tetrahedron over the middle of the side that is cut. -/
def midCorner (front : Bool) : Fin 4 :=
  bif front then 2 else 1

/-- The corner over the opposite corner. -/
def apexCorner (front : Bool) : Fin 4 :=
  (midCorner front).succAbove (cutSide front)

/-- The corners over the ends of the side. -/
def endCorner (front upper : Bool) : Fin 4 :=
  (midCorner front).succAbove ((cutSide front).succAbove (bif upper then 1 else 0))

theorem sum_corners {M : Type*} [AddCommMonoid M] (front : Bool) (g : Fin 4 → M) :
    ∑ i, g i = g (midCorner front) + (g (apexCorner front) + (g (endCorner front false) +
      g (endCorner front true))) := by
  rw [Fin.sum_univ_succAbove _ (midCorner front), Fin.sum_univ_succAbove _ (cutSide front),
    Fin.sum_univ_two]
  rfl

theorem forall_corner (front : Bool) {p : Fin 4 → Prop} : (∀ i, p i) ↔ p (midCorner front) ∧
    p (apexCorner front) ∧ p (endCorner front false) ∧ p (endCorner front true) := by
  refine ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨h₀, h₁, h₂, h₃⟩ i => ?_⟩
  have key : ∀ front i, i = midCorner front ∨ i = apexCorner front ∨ i = endCorner front false ∨
      i = endCorner front true := by decide
  rcases key front i with rfl | rfl | rfl | rfl <;> assumption

/-- **The direction of the flat tetrahedra** over the triangles. -/
def creaseSlant (front o : Bool) : Slant where
  coord := (midCorner front).insertNth (hemisphere o - 2)
    ((cutSide front).insertNth (-hemisphere o) fun _ => 1)
  coord_ne i := by
    refine (midCorner front).succAboveCases ?_ (fun j => ?_) i
    · rw [Fin.insertNth_apply_same]
      cases o <;> norm_num [hemisphere]
    rw [Fin.insertNth_apply_succAbove]
    refine (cutSide front).succAboveCases ?_ (fun j => ?_) j
    · rw [Fin.insertNth_apply_same]
      cases o <;> norm_num [hemisphere]
    · rw [Fin.insertNth_apply_succAbove]
      exact one_ne_zero
  sum_coord := by
    rw [Fin.sum_univ_succAbove _ (midCorner front), Fin.sum_univ_succAbove _ (cutSide front)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.sum_univ_two]
    ring

theorem creaseSlant_mid (front o : Bool) :
    (creaseSlant front o).coord (midCorner front) = hemisphere o - 2 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) ..

theorem creaseSlant_apex (front o : Bool) :
    (creaseSlant front o).coord (apexCorner front) = -hemisphere o :=
  (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) ..).trans
    (Fin.insertNth_apply_same (α := fun _ => ℝ) ..)

theorem creaseSlant_end (front o upper : Bool) :
    (creaseSlant front o).coord (endCorner front upper) = 1 :=
  (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) ..).trans
    (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) ..)

/-- **The flat tetrahedra** in the plane: for `o = true` over the half of the square with `0 ≤ x`,
for `o = false` over the other half and the gap up to the pushed diagonal. -/
def crease (front o : Bool) : C(stdSimplex ℝ (Fin 4), Diamond) where
  toFun y := ⟨(min (y (endCorner front false)) (y (endCorner front true)) +
      hemisphere o * y (apexCorner front), y (endCorner front true) - y (endCorner front false)), by
    have h := (sum_corners front y).symm.trans y.2.2
    have h₀ : 0 ≤ y (midCorner front) := y.2.1 _
    have h₁ : 0 ≤ y (apexCorner front) := y.2.1 _
    have h₂ : 0 ≤ y (endCorner front false) := y.2.1 _
    have h₃ : 0 ≤ y (endCorner front true) := y.2.1 _
    show |min _ _ + _| + |_ - _| ≤ 1
    have h₄ := abs_add_le (min (y (endCorner front false)) (y (endCorner front true)))
      (hemisphere o * y (apexCorner front))
    rw [abs_hemisphere_mul, abs_of_nonneg h₁, abs_of_nonneg (le_min h₂ h₃)] at h₄
    rcases le_total (y (endCorner front false)) (y (endCorner front true)) with h₅ | h₅
    · rw [min_eq_left h₅] at h₄ ⊢
      rw [abs_of_nonneg (sub_nonneg.2 h₅)]
      linarith
    · rw [min_eq_right h₅] at h₄ ⊢
      rw [abs_of_nonpos (sub_nonpos.2 h₅)]
      linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i, Continuous fun q : stdSimplex ℝ (Fin 4) => q i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact (((hc _).min (hc _)).add ((hc _).const_mul _)).prodMk ((hc _).sub (hc _))

/-- The lines of the flat tetrahedra. -/
theorem crease_eq_iff {front o : Bool} {y y' : stdSimplex ℝ (Fin 4)} :
    crease front o y = crease front o y' ↔
      ∃ s, ∀ i, y' i = y i + s * (creaseSlant front o).coord i := by
  have ho : hemisphere o * hemisphere o = 1 := by cases o <;> norm_num [hemisphere]
  simp only [forall_corner front, creaseSlant_mid, creaseSlant_apex, creaseSlant_end]
  have h := (sum_corners front y).symm.trans y.2.2
  have h' := (sum_corners front y').symm.trans y'.2.2
  constructor
  · intro e
    obtain ⟨h₁ : min (y (endCorner front false)) (y (endCorner front true)) +
      hemisphere o * y (apexCorner front) = min (y' (endCorner front false))
        (y' (endCorner front true)) + hemisphere o * y' (apexCorner front),
      h₂ : y (endCorner front true) - y (endCorner front false) =
        y' (endCorner front true) - y' (endCorner front false)⟩ :=
      Prod.ext_iff.1 (congrArg Subtype.val e)
    set s := y' (endCorner front false) - y (endCorner front false) with hs
    have h₃ : y' (endCorner front false) = y (endCorner front false) + s := by linarith
    have h₄ : y' (endCorner front true) = y (endCorner front true) + s := by linarith
    rw [h₃, h₄, min_add_add_right] at h₁
    have h₅ : y' (apexCorner front) = y (apexCorner front) + s * -hemisphere o := by
      linear_combination (-hemisphere o) * h₁ + (y (apexCorner front) - y' (apexCorner front)) * ho
    refine ⟨s, ?_, h₅, by linarith, by linarith⟩
    linarith
  · rintro ⟨s, h₀, h₁, h₂, h₃⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show min _ _ + _ = min _ _ + _
      rw [h₁, h₂, h₃, mul_one, min_add_add_right]
      linear_combination s * ho
    · show _ - _ = _ - _
      rw [h₂, h₃]
      ring

/-- A flat tetrahedron reaches the border of the square on its own side. -/
theorem hemisphere_mul_crease {front o : Bool} {y : stdSimplex ℝ (Fin 4)}
    (hy : |(crease front o y).1.1| + |(crease front o y).1.2| = 1) :
    hemisphere o * (crease front o y).1.1 = |(crease front o y).1.1| := by
  have h := (sum_corners front y).symm.trans y.2.2
  have h₀ : 0 ≤ y (midCorner front) := y.2.1 _
  have h₁ : 0 ≤ y (apexCorner front) := y.2.1 _
  have h₂ : 0 ≤ y (endCorner front false) := y.2.1 _
  have h₃ : 0 ≤ y (endCorner front true) := y.2.1 _
  have h₄ : 0 ≤ min (y (endCorner front false)) (y (endCorner front true)) := le_min h₂ h₃
  have h₅ : min (y (endCorner front false)) (y (endCorner front true)) +
      |y (endCorner front true) - y (endCorner front false)| =
        max (y (endCorner front false)) (y (endCorner front true)) := by
    rcases le_total (y (endCorner front false)) (y (endCorner front true)) with h₅ | h₅
    · rw [min_eq_left h₅, max_eq_right h₅, abs_of_nonneg (sub_nonneg.2 h₅)]
      ring
    · rw [min_eq_right h₅, max_eq_left h₅, abs_of_nonpos (sub_nonpos.2 h₅)]
      ring
  have h₆ := min_add_max (y (endCorner front false)) (y (endCorner front true))
  change |min _ _ + _| + |_ - _| = 1 at hy
  show hemisphere o * (min (y (endCorner front false)) (y (endCorner front true)) +
    hemisphere o * y (apexCorner front)) = |min (y (endCorner front false))
      (y (endCorner front true)) + hemisphere o * y (apexCorner front)|
  cases o
  · change |_ + -1 * _| + _ = _ at hy
    show -1 * (_ + -1 * _) = |_ + -1 * _|
    rcases abs_cases (min (y (endCorner front false)) (y (endCorner front true)) +
      -1 * y (apexCorner front)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hy ⊢ <;> linarith
  · change |_ + 1 * _| + _ = _ at hy
    show 1 * (_ + 1 * _) = |_ + 1 * _|
    rw [abs_of_nonneg (by linarith)]
    ring

/-- The pushed triangles are sides of the flat tetrahedra. -/
theorem bulge_one (front o : Bool) (q : stdSimplex ℝ (Fin 3)) :
    bulge (1, diamondHalf (cutSide front) o q) =
      crease front o (tetraSide (midCorner front) q) := by
  have h := sum_succAbove_eq_one (cutSide front) q
  have hq : ∀ i, tetraSide (midCorner front) q ((midCorner front).succAbove i) = q i :=
    stdSimplex.map_succAbove_apply _ q
  have ha : |hemisphere o * q (cutSide front)| = q (cutSide front) := by
    rw [abs_hemisphere_mul]
    exact abs_of_nonneg (q.2.1 _)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show hemisphere o * q (cutSide front) + (1 : ℝ) * (1 - |hemisphere o * q (cutSide front)| -
      |q ((cutSide front).succAbove 1) - q ((cutSide front).succAbove 0)|) / 2 =
        min (tetraSide _ q ((midCorner front).succAbove _))
          (tetraSide _ q ((midCorner front).succAbove _)) +
            hemisphere o * tetraSide _ q ((midCorner front).succAbove _)
    rw [hq, hq, hq, ha]
    show _ = min (q ((cutSide front).succAbove 0)) (q ((cutSide front).succAbove 1)) + _
    rcases le_total (q ((cutSide front).succAbove 0)) (q ((cutSide front).succAbove 1)) with h₅ | h₅
    · rw [min_eq_left h₅, abs_of_nonneg (sub_nonneg.2 h₅)]
      linarith
    · rw [min_eq_right h₅, abs_of_nonpos (sub_nonpos.2 h₅)]
      linarith
  · show _ = tetraSide _ q ((midCorner front).succAbove _) -
      tetraSide _ q ((midCorner front).succAbove _)
    rw [hq, hq]
    rfl

/-- The flat tetrahedra have a common side. -/
theorem crease_apex (front o : Bool) (q : stdSimplex ℝ (Fin 3)) :
    crease front o (tetraSide (apexCorner front) q) =
      crease front true (tetraSide (apexCorner front) q) := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  show min _ _ + _ * tetraSide (apexCorner front) q (apexCorner front) =
    min _ _ + _ * tetraSide (apexCorner front) q (apexCorner front)
  rw [tetraSide_apply_self, mul_zero, mul_zero]

namespace Region.IsPair

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {c : Bool → P.Index}
  {front : Bool} (h : P.IsPair c front)

/-- The lines of the flat tetrahedra in the region. -/
theorem chart_crease_eq_iff (hP : P.IsRegular) {o : Bool} {y y' : stdSimplex ℝ (Fin 4)} :
    h.chart (crease front o y) = h.chart (crease front o y') ↔
      ∃ s, ∀ i, y' i = y i + s * (creaseSlant front o).coord i := by
  rw [← crease_eq_iff]
  refine ⟨fun e => ?_, congrArg h.chart⟩
  rcases (crease front o y).2.eq_or_lt with hy | hy
  · obtain ⟨h₁, h₂⟩ := h.abs_eq e
    have h₃ := hemisphere_mul_crease hy
    have h₄ := hemisphere_mul_crease (h₁ ▸ h₂ ▸ hy)
    refine Subtype.ext (Prod.ext (mul_left_cancel₀ ?_ (h₃.trans (h₁.trans h₄.symm))) h₂)
    cases o <;> norm_num [hemisphere]
  · exact h.eq_of_chart_eq hP hy e

end Region.IsPair

end FurtherTheorems.GraphHQFT

end
