/-
The shape of the rigid domains of a nice bordered diagram.
-/
import Canon.BorderedFloer.HolomorphicCurves

/-!
# Cells

The domain of a rigid curve in a nice bordered diagram is an embedded closed disc: a bigon or a
square away from the puncture, or a rectangle that reaches the puncture in the sectors of one
chord.  A cell is such a disc with the coefficient one, given by a parametrisation by the closed
unit disc and the angles of its corners, the corners at the lower end and at the upper end
alternating, with the lower curves on the arcs that follow those at the lower end.  The
parametrisation may preserve the orientation or reverse it.  So the data do not tell the lower end
from the upper one, and a cell from `x` to `y` is also one from `y` to `x`; which of the two a
curve joins in this order is for its domain to say.

## Main definitions

* `FloerTheory.BorderedNice.circlePoint`: the point of the circle at an angle.
* `FloerTheory.BorderedNice.Cell`: the data.

## Main results

* `FloerTheory.BorderedNice.Cell.eq_one_iff`, `FloerTheory.BorderedNice.Cell.le_one`: the coefficients.
* `FloerTheory.BorderedNice.Cell.swap`: the ends of a cell may be exchanged.
-/

open Set Metric HeegaardFloer BorderedFloer
open scoped Real ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedNice

/-- The point of the unit circle at the angle `t`. -/
def circlePoint (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

/-- It has norm one. -/
theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

/-- It lies in the closed disc. -/
theorem circlePoint_mem (t : ℝ) : circlePoint t ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (norm_circlePoint t).le

/-- Its conjugate is the point at the opposite angle. -/
private theorem conj_circlePoint (t : ℝ) : conj (circlePoint t) = circlePoint (-t) := by
  simp [circlePoint, ← Complex.exp_conj]

/-- A whole turn changes nothing. -/
private theorem circlePoint_two_pi_sub (t : ℝ) : circlePoint (2 * π - t) = circlePoint (-t) := by
  simp [circlePoint, sub_mul, Complex.exp_sub, Complex.exp_neg]

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The function `n` is a cell between `x` and `y` with the chords `ρs`: one on an embedded open
disc and zero outside, of index one, whose boundary circle, in one of its two directions, runs from
each corner at the lower end along the lower curves to a corner at the upper end and from there
along the upper circles, each corner being convex, and meets the puncture only for a single chord,
in the sectors of that chord.  The direction need not be that of the boundary orientation, so `x`
and `y` may be exchanged, see `Cell.swap`. -/
structure Cell (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (n : H.Surface → ℤ) where
  /-- The number of corners at each end. -/
  sides : ℕ
  /-- There are one or two. -/
  sides_eq : sides = 1 ∨ sides = 2
  /-- The parametrisation. -/
  param : ℂ → H.Surface
  /-- It is continuous. -/
  continuousOn : ContinuousOn param (closedBall 0 1)
  /-- It is injective. -/
  injOn : InjOn param (closedBall 0 1)
  /-- The open disc goes to an open set. -/
  isOpen_image : IsOpen (param '' ball 0 1)
  /-- The coefficient is one exactly on that set. -/
  domain_eq : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = (param '' ball 0 1).indicator 1 a
  /-- The angles of the corners. -/
  corner : ℕ → ℝ
  /-- They increase. -/
  corner_lt : ∀ i < 2 * sides, corner i < corner (i + 1)
  /-- They go once round. -/
  corner_last : corner (2 * sides) = corner 0 + 2 * π
  /-- The corners at the lower end. -/
  bot_eq : (fun i => param (circlePoint (corner (2 * i)))) '' Iio sides = x.1 \ y.1
  /-- The corners at the upper end. -/
  top_eq : (fun i => param (circlePoint (corner (2 * i + 1)))) '' Iio sides = y.1 \ x.1
  /-- The arcs after the corners at the lower end go to the lower curves. -/
  alpha_arc : ∀ i < sides, ∀ t ∈ Icc (corner (2 * i)) (corner (2 * i + 1)),
    param (circlePoint t) ∈ H.alphaSet
  /-- The others go to the upper circles. -/
  beta_arc : ∀ i < sides, ∀ t ∈ Icc (corner (2 * i + 1)) (corner (2 * i + 2)),
    param (circlePoint t) ∈ H.betaSet
  /-- The corners are convex. -/
  convex : ∀ a ∈ x.1 \ y.1 ∪ y.1 \ x.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
    (fun _ : Fin 1 => H.betaSet) n a = 1 / 4
  /-- The other points of the generators are off the closed disc. -/
  common : ∀ a ∈ x.1 ∩ y.1, a ∉ param '' closedBall 0 1
  /-- The basepoint is not covered. -/
  baseRay : ∀ a ∈ H.baseRay, n a = 0
  /-- The disc misses the puncture, or there is one chord and one point over the puncture, on the
  first arc, near which the disc is the sector of the chord. -/
  east : (ρs = [] ∧ H.puncture ∉ param '' closedBall 0 1) ∨
    ∃ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 ∧ ρs = [{c}] ∧ sides = 1 ∧
      (∃ t ∈ Ioo (corner 0) (corner 1), param (circlePoint t) = H.puncture) ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, param '' ball 0 1 ∩ H.endChart.symm '' ball 0 r =
        (fun q : ℝ × ℝ => H.endChart.symm ((q.1 : ℂ) * circlePoint q.2)) ''
          Ioo 0 r ×ˢ Ioo (H.angle c.2) (H.angle c.1)
  /-- The index is one. -/
  index_eq : H.embeddedIndex x y n ρs = 1

namespace Cell

variable {H} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {n : H.Surface → ℤ} (C : Cell H x y ρs n)
include C

/-- The coefficient is one exactly on the open disc. -/
theorem eq_one_iff {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    n a = 1 ↔ a ∈ C.param '' ball 0 1 := by
  classical
  rw [C.domain_eq a ha, indicator_apply]
  split_ifs with h <;> simp [h]

/-- The coefficients are at most one. -/
theorem le_one {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) : n a ≤ 1 := by
  classical
  rw [C.domain_eq a ha, indicator_apply]
  split_ifs <;> simp

/-- They are not negative. -/
theorem nonneg {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) : 0 ≤ n a := by
  classical
  rw [C.domain_eq a ha, indicator_apply]
  split_ifs <;> simp

/-- There is at least one corner at each end. -/
theorem sides_pos : 0 < C.sides := by
  rcases C.sides_eq with h | h <;> omega

/-- A sequence with a cell has at most one set of chords, of one chord. -/
theorem chords_eq : ρs = [] ∨ ∃ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 ∧ ρs = [{c}] := by
  rcases C.east with ⟨h, -⟩ | ⟨c, hc, h, -⟩
  exacts [.inl h, .inr ⟨c, hc, h⟩]

/-- **The ends of a cell may be exchanged**: read through complex conjugation, a cell between `x`
and `y` is one between `y` and `x`. -/
def swap : Cell H y x ρs n :=
  have hs := C.sides_pos
  have himg : ∀ s : Set ℂ, (∀ z ∈ s, conj z ∈ s) → (C.param ∘ conj) '' s = C.param '' s := by
    intro s h
    rw [image_comp]
    congr 1
    exact Subset.antisymm (image_subset_iff.2 h) fun z hz => ⟨_, h z hz, Complex.conj_conj z⟩
  have hball : (C.param ∘ conj) '' ball 0 1 = C.param '' ball 0 1 :=
    himg _ fun z hz => by simpa using hz
  have hclosed : (C.param ∘ conj) '' closedBall 0 1 = C.param '' closedBall 0 1 :=
    himg _ fun z hz => by simpa using hz
  let c : ℕ → ℝ := fun j => if j < 2 * C.sides then -C.corner (2 * C.sides - 1 - j)
    else 2 * π - C.corner (2 * C.sides - 1)
  have hc : ∀ {j}, j < 2 * C.sides → c j = -C.corner (2 * C.sides - 1 - j) := fun hj => if_pos hj
  have hc' : ∀ {j}, j = 2 * C.sides → c j = 2 * π - C.corner (2 * C.sides - 1) :=
    fun hj => if_neg (by omega)
  have hcp : ∀ {j}, j < 2 * C.sides → ∀ i, i = 2 * C.sides - 1 - j →
      (C.param ∘ conj) (circlePoint (c j)) = C.param (circlePoint (C.corner i)) := by
    rintro j hj _ rfl
    rw [Function.comp_apply, conj_circlePoint, hc hj, neg_neg]
  { sides := C.sides
    sides_eq := C.sides_eq
    param := C.param ∘ conj
    continuousOn := C.continuousOn.comp Complex.continuous_conj.continuousOn
      fun z hz => by simpa using hz
    injOn := C.injOn.comp (starRingEnd ℂ).injective.injOn fun z hz => by simpa using hz
    isOpen_image := hball ▸ C.isOpen_image
    domain_eq := hball ▸ C.domain_eq
    corner := c
    corner_lt := fun j hj => by
      rw [hc hj]
      rcases (show j + 1 < 2 * C.sides ∨ j + 1 = 2 * C.sides by omega) with h | h
      · rw [hc h, neg_lt_neg_iff]
        convert C.corner_lt (2 * C.sides - 1 - (j + 1)) (by omega) using 2
        omega
      · rw [hc' h, show 2 * C.sides - 1 - j = 0 by omega]
        have h1 := C.corner_lt (2 * C.sides - 1) (by omega)
        rw [show 2 * C.sides - 1 + 1 = 2 * C.sides by omega, C.corner_last] at h1
        linarith
    corner_last := by
      rw [hc' rfl, hc (by omega), Nat.sub_zero]
      ring
    bot_eq := by
      rw [← C.top_eq]
      ext a
      simp only [mem_image, mem_Iio]
      constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨C.sides - 1 - i, by omega, ?_⟩
      · exact (hcp (by omega) _ (by omega)).symm
      · exact hcp (by omega) _ (by omega)
    top_eq := by
      rw [← C.bot_eq]
      ext a
      simp only [mem_image, mem_Iio]
      constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨C.sides - 1 - i, by omega, ?_⟩
      · exact (hcp (by omega) _ (by omega)).symm
      · exact hcp (by omega) _ (by omega)
    alpha_arc := fun i hi t ht => by
      rw [hc (by omega), hc (by omega)] at ht
      rw [Function.comp_apply, conj_circlePoint]
      refine C.alpha_arc (C.sides - 1 - i) (by omega) (-t) ⟨?_, ?_⟩
      · have := ht.2
        rw [show 2 * C.sides - 1 - (2 * i + 1) = 2 * (C.sides - 1 - i) by omega] at this
        linarith
      · have := ht.1
        rw [show 2 * C.sides - 1 - 2 * i = 2 * (C.sides - 1 - i) + 1 by omega] at this
        linarith
    beta_arc := fun i hi t ht => by
      rw [hc (by omega)] at ht
      rw [Function.comp_apply, conj_circlePoint]
      rcases (show i + 1 < C.sides ∨ i + 1 = C.sides by omega) with h | h
      · rw [hc (by omega)] at ht
        refine C.beta_arc (C.sides - 2 - i) (by omega) (-t) ⟨?_, ?_⟩
        · have := ht.2
          rw [show 2 * C.sides - 1 - (2 * i + 2) = 2 * (C.sides - 2 - i) + 1 by omega] at this
          linarith
        · have := ht.1
          rw [show 2 * C.sides - 1 - (2 * i + 1) = 2 * (C.sides - 2 - i) + 2 by omega] at this
          linarith
      · rw [hc' (by omega)] at ht
        rw [← circlePoint_two_pi_sub]
        refine C.beta_arc (C.sides - 1) (by omega) (2 * π - t) ⟨?_, ?_⟩
        · have := ht.2
          rw [show 2 * (C.sides - 1) + 1 = 2 * C.sides - 1 by omega]
          linarith
        · have := ht.1
          rw [show 2 * C.sides - 1 - (2 * i + 1) = 0 by omega] at this
          rw [show 2 * (C.sides - 1) + 2 = 2 * C.sides by omega, C.corner_last]
          linarith
    convex := fun a ha => C.convex a (Or.symm ha)
    common := fun a ha => hclosed ▸ C.common a (And.symm ha)
    baseRay := C.baseRay
    east := by
      rcases C.east with ⟨h1, h2⟩ | ⟨c₀, h1, h2, h3, ⟨t, ht, he⟩, hr⟩
      · exact .inl ⟨h1, hclosed ▸ h2⟩
      · refine .inr ⟨c₀, h1, h2, h3, ⟨-t, ?_, ?_⟩, hball ▸ hr⟩
        · rw [hc (by omega), hc (by omega), show 2 * C.sides - 1 - 0 = 1 by omega,
            show 2 * C.sides - 1 - 1 = 0 by omega]
          exact ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩
        · rw [Function.comp_apply, conj_circlePoint, neg_neg, he]
    index_eq := by
      have h := C.index_eq
      simp only [AnalyticBorderedDiagram.embeddedIndex] at h ⊢
      linarith }

end Cell

end FloerTheory.BorderedNice
