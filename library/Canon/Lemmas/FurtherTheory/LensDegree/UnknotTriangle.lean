/-
Triangles of the surgeries on the unknot with a negative framing.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.StraightTriangle
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknot

/-!
# Triangles of a negatively framed unknot

Between the circles `y = 0`, `x = 0` and `y = -p x + π / 2` of the torus of two angles there is a
straight triangle for every integer `k`, with the heights `2 π k + π / 2` on the second circle.  Its
last corner depends on `k` modulo `p` only.  The basepoint lies over no point of the triangles with
`-(p + 1) ≤ 2 k ≤ p`, and over `(2 k + p + 1) / 2` points of the next triangle with the same
corners.

## Main definitions

* `FloerAnalysis.FramedUnknot.height k`: the height of the triangle.
* `FloerAnalysis.FramedUnknot.lensPoint p k`: its last corner.

## Main results

* `FloerAnalysis.FramedUnknot.isStraightTriangle`: the triangles.
* `FloerAnalysis.FramedUnknot.isTriangleMultiplicity_zero`,
  `FloerAnalysis.FramedUnknot.isTriangleMultiplicity_next`: the multiplicities at the basepoint.
-/

open scoped Real
open Set HeegaardFloer HeegaardFloer.AngleTorus

noncomputable section

namespace FloerAnalysis.FramedUnknot

/-- The height of the `k`-th triangle. -/
def height (k : ℤ) : ℝ := (4 * k + 1) * (π / 2)

/-- The height is a quarter of a turn up to whole turns. -/
theorem exp_height (k : ℤ) : Circle.exp (height k) = Circle.exp (π / 2) :=
  Circle.exp_eq_exp.2 ⟨k, by rw [height]; ring⟩

/-- The height is not zero. -/
theorem height_ne_zero (k : ℤ) : height k ≠ 0 := by
  refine mul_ne_zero ?_ (by positivity)
  exact_mod_cast show (4 * k + 1 : ℤ) ≠ 0 by omega

/-- The last corner of the `k`-th triangle for the framing `-p`. -/
def lensPoint (p : ℕ) (k : ℤ) : AngleTorus := proj (height k / p : ℝ)

variable {p : ℕ}

/-- The last corner depends on `k` modulo `p` only. -/
theorem lensPoint_add (hp : 0 < p) (k : ℤ) : lensPoint p (k + p) = lensPoint p k := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨1, ?_⟩) (by simp [lensPoint, proj, AngleTorus.mk])
  simp only [Complex.ofReal_re, height]
  push_cast
  field_simp
  ring

/-- **The triangles of a negatively framed unknot.** -/
theorem isStraightTriangle (hp : 0 < p) (k : ℤ) :
    IsStraightTriangle (range (curveA 0)) (range (curveB 0)) (range (curveC (-p) 0)) (proj 0)
      (proj ((π / 2 : ℝ) * Complex.I)) (lensPoint p k) 0 (height k / p : ℝ)
      (height k * Complex.I) where
  first t := proj_mem_curveA.2 (by simp)
  second t := proj_mem_curveB.2 (by simp)
  third t := proj_mem_curveC.2 (Circle.exp_eq_one.2 ⟨k, by
    have hp' : (p : ℝ) ≠ 0 := by positivity
    simp
    rw [height]
    field_simp
    ring⟩)
  proj_left := rfl
  proj_top := Prod.ext (by simp [proj, AngleTorus.mk]) (by simp [proj, AngleTorus.mk, exp_height])
  proj_right := by rw [zero_add]; rfl
  pos := by
    have h := height_ne_zero k
    have e : ((starRingEnd ℂ) ((height k / p : ℝ) : ℂ) * (height k * Complex.I)).im =
        height k ^ 2 / p := by
      simp
      ring
    rw [e]
    positivity

/-- The points of the frame over the basepoint. -/
theorem proj_framePoint_eq_point (hp : 0 < p) (k : ℤ) (a : ℂ) :
    proj (StraightTriangle.framePoint 0 (height k / p : ℝ) (height k * Complex.I) a) = point ↔
      ∃ i j : ℤ, a.re * (4 * k + 1) = 2 * p * (2 * i + 1) ∧
        a.im * (4 * k + 1) = 2 * (2 * j + 1) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hπ := Real.pi_ne_zero
  have h1 : (StraightTriangle.framePoint 0 (height k / p : ℝ) (height k * Complex.I) a).re =
      a.re * (4 * k + 1) * (π / 2) / p := by
    simp [StraightTriangle.framePoint, height]
    ring
  have h2 : (StraightTriangle.framePoint 0 (height k / p : ℝ) (height k * Complex.I) a).im =
      a.im * (4 * k + 1) * (π / 2) := by
    simp [StraightTriangle.framePoint, height]
    ring
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    rw [h1] at hi
    rw [h2] at hj
    refine ⟨i, j, ?_, ?_⟩
    · field_simp at hi
      linarith
    · field_simp at hj
      linarith
  · rintro ⟨i, j, hi, hj⟩
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨i, ?_⟩) (Circle.exp_eq_exp.2 ⟨j, ?_⟩)
    · rw [h1, hi]
      field_simp
      ring
    · rw [h2, hj]
      field_simp
      ring

/-- The basepoint is off the three circles. -/
theorem point_notMem (m : ℤ) :
    point ∉ range (curveA 0) ∪ range (curveB 0) ∪ range (curveC m 0) := by
  rintro ((h | h) | h)
  exacts [exp_pi_ne_one (proj_mem_curveA.1 h), exp_pi_ne_one (proj_mem_curveB.1 h),
    point_notMem_curveC m h]

/-- The next triangle with the same corners. -/
theorem isStraightTriangle_next (hp : 0 < p) (k : ℤ) :
    IsStraightTriangle (range (curveA 0)) (range (curveB 0)) (range (curveC (-p) 0)) (proj 0)
      (proj ((π / 2 : ℝ) * Complex.I)) (lensPoint p k) 0 (height (k + p) / p : ℝ)
      (height (k + p) * Complex.I) :=
  lensPoint_add hp k ▸ isStraightTriangle hp (k + p)

/-- **The first triangles avoid the basepoint.** -/
theorem isTriangleMultiplicity_zero (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k)
    (h₂ : 2 * k ≤ p) :
    IsTriangleMultiplicity point (isStraightTriangle hp k).triangleClass 0 := by
  refine (isStraightTriangle hp k).isTriangleMultiplicity_card (point_notMem _) ∅ fun a => ?_
  simp only [Finset.notMem_empty, false_iff, not_and]
  intro a1 a2 a3 a4
  obtain ⟨i, j, hi, hj⟩ := (proj_framePoint_eq_point hp k a).1 a4
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  rcases lt_or_ge k 0 with hk | hk
  · have hK : (4 * k + 1 : ℝ) < 0 := by exact_mod_cast (by omega : 4 * k + 1 < 0)
    have e1 : 2 * p * (2 * i + 1) < 0 := by
      exact_mod_cast (hi ▸ mul_neg_of_pos_of_neg a1 hK : (2 * p * (2 * i + 1) : ℝ) < 0)
    have e2 : 2 * (2 * j + 1) < 0 := by
      exact_mod_cast (hj ▸ mul_neg_of_pos_of_neg a2 hK : (2 * (2 * j + 1) : ℝ) < 0)
    have e3 : 4 * k + 1 < 2 * p * (2 * i + 1) + 2 * (2 * j + 1) := by
      have : (4 * k + 1 : ℝ) < 2 * p * (2 * i + 1) + 2 * (2 * j + 1) := by
        rw [← hi, ← hj]
        nlinarith
      exact_mod_cast this
    have e4 : 2 * i + 1 ≤ -1 := by
      have := neg_of_mul_neg_right e1 (by omega)
      omega
    nlinarith
  · have hK : (0 : ℝ) < 4 * k + 1 := by exact_mod_cast (by omega : 0 < 4 * k + 1)
    have e1 : 0 < 2 * p * (2 * i + 1) := by
      exact_mod_cast (hi ▸ mul_pos a1 hK : (0 : ℝ) < (2 * p * (2 * i + 1) : ℝ))
    have e2 : 0 < 2 * (2 * j + 1) := by
      exact_mod_cast (hj ▸ mul_pos a2 hK : (0 : ℝ) < (2 * (2 * j + 1) : ℝ))
    have e3 : 2 * p * (2 * i + 1) + 2 * (2 * j + 1) < 4 * k + 1 := by
      have : (2 * p * (2 * i + 1) + 2 * (2 * j + 1) : ℝ) < 4 * k + 1 := by
        rw [← hi, ← hj]
        nlinarith
      exact_mod_cast this
    have e4 : 1 ≤ 2 * i + 1 := by
      have := pos_of_mul_pos_right e1 (by omega)
      omega
    nlinarith

/-- **The next triangle with the same corners** lies over the basepoint `(2 k + p + 1) / 2`
times. -/
theorem isTriangleMultiplicity_next (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k)
    (h₂ : 2 * k ≤ p) :
    IsTriangleMultiplicity point (isStraightTriangle_next hp k).triangleClass
      ((2 * k + p + 1) / 2) := by
  classical
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hK : (0 : ℝ) < 4 * (k + p : ℤ) + 1 := by
    exact_mod_cast (by omega : 0 < 4 * (k + p) + 1)
  set K : ℝ := 4 * (k + p : ℤ) + 1 with hKdef
  set N : ℕ := ((2 * k + p + 1) / 2).toNat with hN
  have hNe : (N : ℤ) = (2 * k + p + 1) / 2 := Int.toNat_of_nonneg (by omega)
  let f : ℕ → ℂ := fun j => ⟨2 * p / K, 2 * (2 * j + 1) / K⟩
  have hf : Function.Injective f := fun j j' h => by
    have e := congrArg Complex.im h
    simp only [f] at e
    field_simp at e
    exact_mod_cast (by linarith : (j : ℝ) = j')
  have hcard : ((Finset.range N).image f).card = N := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  rw [← hNe, ← hcard]
  refine (isStraightTriangle_next hp k).isTriangleMultiplicity_card (point_notMem _) _ fun a => ?_
  rw [proj_framePoint_eq_point hp (k + p) a, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : (j : ℤ) < (2 * k + p + 1) / 2 := by
      rw [← hNe]
      exact_mod_cast Finset.mem_range.1 hj
    have hlt : (2 * p + 2 * (2 * j + 1) : ℝ) < K := by
      rw [hKdef]
      exact_mod_cast (by omega : 2 * (p : ℤ) + 2 * (2 * j + 1) < 4 * (k + p) + 1)
    refine ⟨by positivity, by positivity, ?_, 0, j, ?_, ?_⟩
    · show 2 * p / K + 2 * (2 * j + 1) / K < 1
      rw [← add_div, div_lt_one hK]
      exact hlt
    · show 2 * p / K * K = _
      rw [div_mul_cancel₀ _ hK.ne']
      simp
    · show 2 * (2 * j + 1) / K * K = _
      rw [div_mul_cancel₀ _ hK.ne']
      simp
  · rintro ⟨a1, a2, a3, i, j, hi, hj⟩
    have e1 : 0 < 2 * p * (2 * i + 1) := by
      exact_mod_cast (hi ▸ mul_pos a1 hK : (0 : ℝ) < (2 * p * (2 * i + 1) : ℝ))
    have e2 : 0 < 2 * (2 * j + 1) := by
      exact_mod_cast (hj ▸ mul_pos a2 hK : (0 : ℝ) < (2 * (2 * j + 1) : ℝ))
    have e3 : 2 * p * (2 * i + 1) + 2 * (2 * j + 1) < 4 * (k + p) + 1 := by
      have : (2 * p * (2 * i + 1) + 2 * (2 * j + 1) : ℝ) < K := by
        rw [← hi, ← hj]
        nlinarith
      rw [hKdef] at this
      exact_mod_cast this
    have e4 : 0 < 2 * i + 1 := pos_of_mul_pos_right e1 (by omega)
    obtain rfl : i = 0 := by
      by_contra hi0
      have : 3 ≤ 2 * i + 1 := by omega
      nlinarith
    refine ⟨j.toNat, Finset.mem_range.2 ?_, ?_⟩
    · have e5 : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have : (j.toNat : ℤ) < N := by
        rw [e5, hNe]
        omega
      exact_mod_cast this
    · have e5 : ((j.toNat : ℕ) : ℝ) = j := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j)
      refine Complex.ext ?_ ?_
      · show 2 * p / K = a.re
        rw [div_eq_iff hK.ne', hi]
        simp
      · show 2 * (2 * (j.toNat : ℝ) + 1) / K = a.im
        rw [e5, div_eq_iff hK.ne', hj]

end FloerAnalysis.FramedUnknot
