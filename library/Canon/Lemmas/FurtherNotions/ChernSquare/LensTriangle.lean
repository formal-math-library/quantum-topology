/-
Straight triangles between two coordinate circles and one of rational slope.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.UnknotTriangle
import Canon.Lemmas.FurtherNotions.ChernSquare.LatticeCount
import Canon.Lemmas.FurtherNotions.ChernSquare.SlopeTriple

/-!
# Triangles with a side of rational slope

Between the circles `y = 0`, `x = 0` and `p x + q y = π / 2` of the torus of two angles there is a
straight triangle at the origin for every integer `N`, on whose third side `p x + q y` is
`2 π N + π / 2`.  For `N` at least zero it lies over the basepoint as often as
`p (m + 1) + q (n + 1)` is at most `N`.

## Main results

* `FurtherNotions.ChernSquare.isStraightTriangle_slope`: the triangles.
* `FurtherNotions.ChernSquare.isTriangleMultiplicity_slope`: the multiplicities at the basepoint.
-/

open scoped Real
open Set HeegaardFloer HeegaardFloer.AngleTorus

noncomputable section

namespace FurtherNotions.ChernSquare

open FloerAnalysis FloerAnalysis.FramedUnknot

variable {p q : ℕ}

/-- **The straight triangles** between the circles. -/
theorem isStraightTriangle_slope (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) (N : ℤ) :
    IsStraightTriangle (range (curveA 0)) (range (curveB 0)) (range (slopeCurve p q 0)) (proj 0)
      (proj ((height N / q : ℝ) * Complex.I)) (proj (height N / p : ℝ)) 0 (height N / p : ℝ)
      ((height N / q : ℝ) * Complex.I) where
  first t := proj_mem_curveA.2 (by simp)
  second t := proj_mem_curveB.2 (by simp)
  third t := (proj_mem_slopeCurve hq h).2 (Circle.exp_eq_one.2 ⟨N, by
    have hp' : (p : ℝ) ≠ 0 := by positivity
    have hq' : (q : ℝ) ≠ 0 := by positivity
    simp
    rw [height]
    field_simp
    ring⟩)
  proj_left := rfl
  proj_top := by rw [zero_add]
  proj_right := by rw [zero_add]
  pos := by
    have h := height_ne_zero N
    have e : ((starRingEnd ℂ) ((height N / p : ℝ) : ℂ) * ((height N / q : ℝ) * Complex.I)).im =
        height N ^ 2 / (p * q) := by
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
      simp
      ring
    rw [e]
    positivity

/-- The points of the frame over the basepoint. -/
theorem proj_framePoint_eq_slopePoint (hp : 0 < p) (hq : 0 < q) (N : ℤ) (a : ℂ) :
    proj (StraightTriangle.framePoint 0 (height N / p : ℝ) ((height N / q : ℝ) * Complex.I) a) =
        slopePoint p q ↔
      ∃ i j : ℤ, a.re * (4 * N + 1) * (p + q) = p * (4 * i * (p + q) - 2) ∧
        a.im * (4 * N + 1) * (p + q) = q * (4 * j * (p + q) - 2) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hπ := Real.pi_ne_zero
  have h1 : (StraightTriangle.framePoint 0 (height N / p : ℝ)
      ((height N / q : ℝ) * Complex.I) a).re = a.re * (4 * N + 1) * (π / 2) / p := by
    simp [StraightTriangle.framePoint, height]
    ring
  have h2 : (StraightTriangle.framePoint 0 (height N / p : ℝ)
      ((height N / q : ℝ) * Complex.I) a).im = a.im * (4 * N + 1) * (π / 2) / q := by
    simp [StraightTriangle.framePoint, height]
    ring
  have key : ∀ {r s : ℝ}, 0 < s → ∀ i : ℤ,
      r * (π / 2) / s = -(π / (p + q)) + i * (2 * π) ↔ r * (p + q) = s * (4 * i * (p + q) - 2) := by
    intro r s hs i
    field_simp
    constructor <;> intro e <;> linarith
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    rw [h1] at hi
    rw [h2] at hj
    exact ⟨i, j, (key hp' i).1 hi, (key hq' j).1 hj⟩
  · rintro ⟨i, j, hi, hj⟩
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨i, h1.trans ((key hp' i).2 hi)⟩)
      (Circle.exp_eq_exp.2 ⟨j, h2.trans ((key hq' j).2 hj)⟩)

/-- **The multiplicity of a triangle at the basepoint** is a number of lattice points. -/
theorem isTriangleMultiplicity_slope (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) {N : ℤ}
    (hN₀ : 0 ≤ N) {x y t : AngleTorus}
    (hT : IsStraightTriangle (range (curveA 0)) (range (curveB 0)) (range (slopeCurve p q 0)) x y t
      0 (height N / p : ℝ) ((height N / q : ℝ) * Complex.I))
    (S : Finset (ℕ × ℕ)) (hS : ∀ x, x ∈ S ↔ (boxValue p q x : ℤ) ≤ N) :
    IsTriangleMultiplicity (slopePoint p q) hT.triangleClass S.card := by
  classical
  lift N to ℕ using hN₀
  simp only [Nat.cast_le] at hS
  obtain ⟨zA, zB, zC⟩ := slopePoint_notMem hp hq h
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hN : (0 : ℝ) < 4 * (N : ℤ) + 1 := by positivity
  set D : ℝ := (4 * (N : ℤ) + 1) * (p + q) with hD
  have hD0 : 0 < D := by positivity
  let f : ℕ × ℕ → ℂ := fun x => ⟨p * (4 * (x.1 + 1) * (p + q) - 2) / D,
    q * (4 * (x.2 + 1) * (p + q) - 2) / D⟩
  have hf : Function.Injective f := fun x y e => by
    have e1 : (f x).re = (f y).re := congrArg Complex.re e
    have e2 : (f x).im = (f y).im := congrArg Complex.im e
    simp only [f, div_left_inj' hD0.ne', mul_right_inj' hp'.ne', mul_right_inj' hq'.ne',
      sub_left_inj, mul_left_inj' (add_pos hp' hq').ne', mul_right_inj' (four_ne_zero' ℝ),
      add_left_inj, Nat.cast_inj] at e1 e2
    exact Prod.ext e1 e2
  rw [← Finset.card_image_of_injective S hf]
  refine hT.isTriangleMultiplicity_card
    (by rintro ((h' | h') | h'); exacts [zA h', zB h', zC h']) _ fun a => ?_
  rw [proj_framePoint_eq_slopePoint hp hq, Finset.mem_image]
  have hpq : (2 : ℝ) ≤ p + q := by exact_mod_cast (by omega : 2 ≤ p + q)
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (p * (x.1 + 1) + q * (x.2 + 1) : ℝ) ≤ N := by
      have := (hS x).1 hx
      simp only [boxValue] at this
      exact_mod_cast (by linarith : p * (x.1 + 1) + q * (x.2 + 1) ≤ N)
    have key : ∀ n : ℕ, 0 < 4 * ((n : ℝ) + 1) * (p + q) - 2 := fun n => by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    refine ⟨div_pos (mul_pos hp' (key _)) hD0, div_pos (mul_pos hq' (key _)) hD0, ?_,
      x.1 + 1, x.2 + 1, ?_, ?_⟩
    · rw [← add_div, div_lt_one hD0, hD]
      have : (p * (4 * (x.1 + 1) * (p + q) - 2) + q * (4 * (x.2 + 1) * (p + q) - 2) : ℝ) =
          (4 * (p * (x.1 + 1) + q * (x.2 + 1)) - 2) * (p + q) := by ring
      rw [this]
      refine mul_lt_mul_of_pos_right ?_ (by linarith)
      push_cast
      linarith
    · rw [mul_assoc, ← hD, div_mul_cancel₀ _ hD0.ne']
      push_cast
      ring
    · rw [mul_assoc, ← hD, div_mul_cancel₀ _ hD0.ne']
      push_cast
      ring
  · rintro ⟨a1, a2, a3, i, j, hi, hj⟩
    rw [mul_assoc, ← hD] at hi hj
    have key : ∀ {r s : ℝ}, 0 < r → 0 < s → ∀ {i : ℤ}, r * D = s * (4 * i * (p + q) - 2) →
        ∃ m : ℕ, i = m + 1 := fun {r s} hr hs {i} e => by
      have h1 : 0 < 4 * (i : ℝ) * (p + q) - 2 :=
        pos_of_mul_pos_right (e ▸ mul_pos hr hD0 : 0 < s * (4 * i * (p + q) - 2)) hs.le
      have h2 : (0 : ℝ) < i := by
        by_contra h0
        nlinarith
      have h3 : 0 < i := by exact_mod_cast h2
      exact ⟨(i - 1).toNat, by omega⟩
    obtain ⟨m, rfl⟩ := key a1 hp' hi
    obtain ⟨n, rfl⟩ := key a2 hq' hj
    push_cast at hi hj
    refine ⟨(m, n), (hS _).2 ?_, Complex.ext ?_ ?_⟩
    · have h1 : (4 * (p * (m + 1) + q * (n + 1)) - 2 : ℝ) * (p + q) < (4 * N + 1) * (p + q) := by
        have := mul_lt_mul_of_pos_right a3 hD0
        rw [one_mul, add_mul, hi, hj] at this
        rw [hD] at this
        push_cast at this
        linarith
      have h2 := lt_of_mul_lt_mul_right h1 (by linarith)
      have h3 : 4 * (p * (m + 1) + q * (n + 1)) < 4 * N + 3 := by
        exact_mod_cast (by linarith : (4 * (p * (m + 1) + q * (n + 1)) : ℝ) < 4 * N + 3)
      simp only [boxValue]
      linarith [show p * (m + 1) + q * (n + 1) ≤ N by omega]
    · exact (div_eq_iff hD0.ne').2 hi.symm
    · exact (div_eq_iff hD0.ne').2 hj.symm

end FurtherNotions.ChernSquare
