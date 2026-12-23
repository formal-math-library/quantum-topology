/-
The first Chern class of the triangles between two coordinate circles and one of rational slope.
-/
import Canon.Lemmas.FurtherTheory.PositiveFraming.ChernSquare
import Canon.Lemmas.FurtherNotions.ChernSquare.LensTriangle
import Canon.Lemmas.FurtherNotions.ChernSquare.StraightTranslate

/-!
# The first Chern class of the triangles of a lens space

For coprime positive `p` and `q` the triple of the circles `y = 0`, `x = 0`, `p x + q y = π / 2` on
the torus of two angles joins three lens spaces.  Next to the basepoint there are `p + q` triangles
`ψ₀, …` that avoid it, and the first Chern class of `ψᵢ` takes the value `2 i + 1 - p - q` on the
generator of the periodic domains that is nowhere positive.  The generator has the square `-p q`, so
the square of the class is `-(2 i + 1 - p - q)² / (p q)`.

## Main definitions

* `FurtherNotions.ChernSquare.slopeTriangle`: the classes of triangles.

## Main results

* `FurtherNotions.ChernSquare.hasTriangleChernPairing_slope`,
  `FurtherNotions.ChernSquare.hasTriangleChernPairing_slope_iff`: the values of the Chern class.
* `FurtherNotions.ChernSquare.hasTriangleChernSquare_slope_iff`: its square.
-/

open scoped Real
open Set HeegaardFloer HeegaardFloer.AngleTorus

noncomputable section

namespace FurtherNotions.ChernSquare

open FloerAnalysis FloerAnalysis.FramedUnknot

variable {p q : ℕ}

/-- The class of the triangle with the number `N`. -/
def slopeTriangle (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) (N : ℤ) :
    TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
      (torus (range ∘ slopeCurve p q)) (SymmetricProductSpace.mk fun _ => proj 0)
      (SymmetricProductSpace.mk fun _ => proj ((height N / q : ℝ) * Complex.I))
      (SymmetricProductSpace.mk fun _ => proj (height N / p : ℝ)) :=
  (isStraightTriangle_slope hp hq h N).triangleClass

/-- The height of the next triangle with the same corners. -/
theorem height_add_mul (hp : 0 < p) (hq : 0 < q) (N : ℤ) :
    height (N + p * q) / p = height N / p + q * (2 * π) ∧
      height (N + p * q) / q = height N / q + p * (2 * π) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have h := height_add N (p * q)
  push_cast at h
  rw [h]
  constructor <;> field_simp

/-- The next triangle with the same corners. -/
theorem isStraightTriangle_slope_next (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) (N : ℤ) :
    IsStraightTriangle (range (curveA 0)) (range (curveB 0)) (range (slopeCurve p q 0)) (proj 0)
      (proj ((height N / q : ℝ) * Complex.I)) (proj (height N / p : ℝ)) 0
      (height (N + p * q) / p : ℝ) ((height (N + p * q) / q : ℝ) * Complex.I) := by
  obtain ⟨e1, e2⟩ := height_add_mul hp hq N
  have h1 : proj (height (N + p * q) / p : ℝ) = proj (height N / p : ℝ) :=
    Prod.ext (Circle.exp_eq_exp.2 ⟨q, by simpa using e1⟩) rfl
  have h2 : proj ((height (N + p * q) / q : ℝ) * Complex.I) =
      proj ((height N / q : ℝ) * Complex.I) :=
    Prod.ext (by simp [proj, AngleTorus.mk]) (Circle.exp_eq_exp.2 ⟨p, by simpa using e2⟩)
  exact h1 ▸ h2 ▸ isStraightTriangle_slope hp hq h (N + p * q)

/-- **The next triangle is a translate** by minus the periodic domain. -/
theorem isTranslatedBy_slope (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) (N : ℤ) :
    IsTranslatedBy (slopeTriangle hp hq h N) (isStraightTriangle_slope_next hp hq h N).triangleClass
      (-slopeDomain p q) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  obtain ⟨e1, e2⟩ := height_add_mul hp hq N
  have hA : LensDiagram.IsStraight (curveA 0) 1 := ⟨0, fun θ => Prod.ext
    (congrArg Circle.exp (by simp)) (show (1 : Circle) = _ by simp [proj, AngleTorus.mk])⟩
  have hB : LensDiagram.IsStraight (curveB 0) Complex.I := ⟨0, fun θ => Prod.ext
    (show (1 : Circle) = _ by simp [proj, AngleTorus.mk]) (congrArg Circle.exp (by simp))⟩
  have hside : ∀ x : ℝ, ((x / q : ℝ) * Complex.I - (x / p : ℝ) : ℂ) =
      (x / (p * q)) • (-(q : ℂ) + p * Complex.I) := fun x => by
    have hp'' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hq'' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  have h3 : height N / (p * q) + (1 : ℤ) * (2 * π) = height (N + p * q) / (p * q) := by
    rw [← div_div, ← div_div, e1]
    field_simp
    push_cast
    ring
  obtain ⟨R, hR, k, hk⟩ := exists_isTranslatedBy (isPointedTriple_slope hp hq h) hA hB
    (isStraight_slopeCurve p q) (isStraightTriangle_slope hp hq h N)
    (isStraightTriangle_slope_next hp hq h N) (la := height N / p) (lb := height N / q)
    (lc := height N / (p * q)) (ma := q) (mb := -p) (mc := 1) (by simp) (by simp)
    (hside _) (by rw [e1]; simp) (by rw [e2]; simp)
    ((hside _).trans (by rw [← h3]))
  refine ⟨k, fun x hx => ?_⟩
  obtain ⟨n, hn, hn'⟩ := hk x hx
  refine ⟨n, hn, ?_⟩
  rwa [eq_mul_slopeDomain hp hq h hR x hx, neg_one_mul] at hn'

/-- **The first triangles avoid the basepoint.** -/
theorem hasShiftedIndex_slope (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {i : ℕ}
    (hi : i < p + q) : HasShiftedIndex (slopePoint p q) (slopeTriangle hp hq h i) 0 :=
  ⟨0, 0, (isStraightTriangle_slope hp hq h i).isTriangleIndex_zero,
    isTriangleMultiplicity_slope hp hq h i.cast_nonneg (isStraightTriangle_slope hp hq h i) ∅
      fun x => by
        simp only [Finset.notMem_empty, false_iff, boxValue]
        omega, rfl⟩

/-- The numbers `μ - 2 n_z` of the next triangles. -/
theorem hasShiftedIndex_slope_next (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {i : ℕ}
    (hi : i < p + q) : HasShiftedIndex (slopePoint p q)
      (isStraightTriangle_slope_next hp hq h i).triangleClass (-((p - 1) * (q - 1) + 2 * i)) := by
  refine ⟨0, _, (isStraightTriangle_slope_next hp hq h i).isTriangleIndex_zero,
    isTriangleMultiplicity_slope hp hq h (by positivity) _ (boxPoints p q (p * q + i))
      fun x => ?_, ?_⟩
  · rw [mem_boxPoints, show (i : ℤ) + p * q = ((p * q + i : ℕ) : ℤ) by push_cast; ring,
      Nat.cast_le, and_iff_right_iff_imp]
    intro hx
    simp only [boxValue] at hx
    constructor <;> by_contra h0 <;> nlinarith
  · rw [← two_mul_card_boxPoints hp hq h hi]
    ring

/-- **The value of the first Chern class** of the triangle `ψᵢ` on the generator of the periodic
domains that is nowhere positive. -/
theorem hasTriangleChernPairing_slope (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {i : ℕ}
    (hi : i < p + q) : HasTriangleChernPairing (slopePoint p q) (slopeTriangle hp hq h i)
      (slopeDomain p q) (2 * i + 1 - p - q) := by
  have hb := hasPeriodicBoundary_slopeDomain hp hq h
  have hb' := hb.combination (-1) 0 hb
  rw [show (-1 : ℤ) • slopeDomain p q + (0 : ℤ) • slopeDomain p q = -slopeDomain p q by simp] at hb'
  have hk : HasIntersectionPairing curveA curveB (slopeCurve p q) (slopePoint p q)
      (-slopeDomain p q) (-slopeDomain p q) (-(p * q)) :=
    ⟨_, _, _, _, _, _, hb', hb', by simp [algebraicIntersection_slopeCurve hp hq h]⟩
  obtain ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, f₁, f₂, e⟩ :=
    (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos one_pos
      (isPointedTriple_slope hp hq h)).hasTriangleChernPairing (isTranslatedBy_slope hp hq h i) hk
      (hasShiftedIndex_slope hp hq h hi) (hasShiftedIndex_slope_next hp hq h hi)
  rw [neg_neg] at t₂
  exact ⟨ψ₂, ψ₁, F₂, F₁, t₂, t₁, f₂, f₁, by linarith⟩

/-- The first Chern class of the triangle `ψᵢ` has no other value on the generator. -/
theorem hasTriangleChernPairing_slope_iff (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {i : ℕ}
    (hi : i < p + q) (l : ℤ) : HasTriangleChernPairing (slopePoint p q) (slopeTriangle hp hq h i)
      (slopeDomain p q) l ↔ l = 2 * i + 1 - p - q := by
  obtain ⟨L, -, -, hL⟩ := (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos one_pos
    (isPointedTriple_slope hp hq h)).exists_pairing (slopeTriangle hp hq h i)
  have hP := (hasIntersectionPairing_slopeDomain hp hq h).isTriplyPeriodicDomain.1
  rw [hL _ hP, ← (hL _ hP _).1 (hasTriangleChernPairing_slope hp hq h hi)]

/-- **The square of the first Chern class** of the triangle `ψᵢ`. -/
theorem hasTriangleChernSquare_slope_iff (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {i : ℕ}
    (hi : i < p + q) (r : ℚ) :
    HasTriangleChernSquare (slopePoint p q) (slopeTriangle hp hq h i) r ↔
      r = -(2 * i + 1 - p - q) ^ 2 / (p * q) := by
  rw [(isPointedTriple_slope hp hq h).hasTriangleChernSquare_iff one_pos
    (hasIntersectionPairing_slopeDomain hp hq h) (by simp [hp.ne', hq.ne']) (fun T hT => ?_)
    (hasTriangleChernPairing_slope hp hq h hi)]
  · push_cast
    rw [div_neg, neg_div]
  · obtain ⟨ja, jb, jc, hT⟩ := hT
    exact ⟨1, -jc 0, one_ne_zero, fun x hx => by rw [eq_mul_slopeDomain hp hq h hT x hx, one_mul]⟩

end FurtherNotions.ChernSquare
