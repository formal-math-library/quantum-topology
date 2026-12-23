import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-crossing diagrams of the unknot

This file constructs plane diagrams with one component and one crossing. In the plane the curve
is the figure eight `r ↦ (sin 2πr cos 2πr, sin 2πr)`, and its height is `b cos 2πr`. It passes
over the origin at `r = 0`, at height `b`, and at `r = 1/2`, at height `-b`. Changing the sign of
`b` thus switches the crossing and leaves the plane curve alone.

## Main definitions

* `Khovanov.PlaneDiagram.kink b hb`: the one-kink diagram whose height factor is `b ≠ 0`.
-/

noncomputable section

namespace Khovanov.PlaneDiagram

open Set Real

/-- The space curve `r ↦ ((sin 2πr cos 2πr, sin 2πr), b cos 2πr)`, which lies over the figure
eight and has height factor `b`. -/
def kinkMap (b r : ℝ) :
    (ℝ × ℝ) × ℝ :=
  ⟨⟨sin (2 * π * r) * cos (2 * π * r), sin (2 * π * r)⟩,
    b * cos (2 * π * r)⟩

/-- The map `r ↦ 2πr` has derivative `2π` everywhere. -/
theorem hasDerivAt_two_pi_mul (w : ℝ) :
    HasDerivAt (fun z => 2 * π * z) (2 * π) w :=
  ((hasDerivAt_id' w).const_mul (2 * π)).congr_deriv (by ring)

/-- The velocity of the plane projection of the kinked curve. -/
theorem deriv_kinkMap_fst (b w : ℝ) :
    deriv (fun z => (kinkMap b z).1) w =
      (2 * π * (cos (2 * π * w) ^ 2 - sin (2 * π * w) ^ 2),
        2 * π * cos (2 * π * w)) := by
  have lin := hasDerivAt_two_pi_mul w
  have vel :
      HasDerivAt (fun z => (kinkMap b z).1)
        (cos (2 * π * w) * (2 * π) * cos (2 * π * w) +
            sin (2 * π * w) * (-sin (2 * π * w) * (2 * π)),
          cos (2 * π * w) * (2 * π)) w :=
    (lin.sin.mul lin.cos).prodMk lin.sin
  rw [vel.deriv]
  exact congrArg₂ Prod.mk (by ring) (by ring)

variable {a x y : ℝ}

/-- Two parameters whose angles `2πx` and `2πy` agree in sine and cosine differ by an integer. -/
theorem exists_int_of_sin_eq_of_cos_eq
    (hsin : sin (2 * π * x) = sin (2 * π * y))
    (hcos : cos (2 * π * x) = cos (2 * π * y)) :
    ∃ m : ℤ, y = x + m := by
  have unit : cos (2 * π * y - 2 * π * x) = 1 :=
    calc
      cos (2 * π * y - 2 * π * x)
          = cos (2 * π * y) * cos (2 * π * x) + sin (2 * π * y) * sin (2 * π * x) :=
        Real.cos_sub _ _
      _ = sin (2 * π * y) ^ 2 + cos (2 * π * y) ^ 2 := by
        linear_combination cos (2 * π * y) * hcos + sin (2 * π * y) * hsin
      _ = 1 := sin_sq_add_cos_sq _
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp unit
  have hprod : 2 * π * (y - (x + m)) = 0 := by
    linear_combination (-1 : ℝ) * hm
  exact ⟨m, sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left Real.two_pi_pos.ne')⟩

/-- If distinct points of the kinked curve lie over the same point of the plane, then their
angles are `0` and `π` in some order. -/
theorem kinkMap_double
    (hxy : (kinkMap a x).1 = (kinkMap a y).1)
    (hdist : kinkMap a x ≠ kinkMap a y) :
    sin (2 * π * x) = 0 ∧
      sin (2 * π * y) = 0 ∧
      cos (2 * π * y) = -cos (2 * π * x) ∧
      (cos (2 * π * x) = 1 ∨
        cos (2 * π * x) = -1) := by
  have hprod : sin (2 * π * x) * cos (2 * π * x) = sin (2 * π * y) * cos (2 * π * y) :=
    congrArg Prod.fst hxy
  have hsin : sin (2 * π * x) = sin (2 * π * y) := congrArg Prod.snd hxy
  have hcos : cos (2 * π * x) ≠ cos (2 * π * y) := fun same =>
    hdist (Prod.ext hxy (congrArg (fun z : ℝ => a * z) same))
  have sx : sin (2 * π * x) = 0 := by
    by_contra hnz
    have hcancel : sin (2 * π * x) * cos (2 * π * x) = sin (2 * π * x) * cos (2 * π * y) := by
      linear_combination hprod - cos (2 * π * y) * hsin
    exact hcos (mul_left_cancel₀ hnz hcancel)
  have sy : sin (2 * π * y) = 0 := by rw [← hsin, sx]
  have cx := Real.sin_eq_zero_iff_cos_eq.mp sx
  have cy := Real.sin_eq_zero_iff_cos_eq.mp sy
  refine ⟨sx, sy, ?_, cx⟩
  rcases cx with p | p <;> rcases cy with q | q
  · exact (hcos (p.trans q.symm)).elim
  · linarith
  · linarith
  · exact (hcos (p.trans q.symm)).elim

/-- The one-component unknot diagram traced by the kinked curve with height factor `b ≠ 0`. Its
only crossing lies at the origin. -/
def kink (b : ℝ) (hb : b ≠ 0) :
    PlaneDiagram where
  n := 1
  toFun _ := kinkMap b
  smooth _ := by unfold kinkMap; fun_prop
  periodic _ w := by
    have step : 2 * π * (w + 1) = 2 * π * w + 2 * π := by ring
    simp only [kinkMap, step, sin_add_two_pi, cos_add_two_pi]
  eq _ _ _ _ same := by
    refine ⟨Subsingleton.elim _ _, exists_int_of_sin_eq_of_cos_eq ?_ ?_⟩
    · exact congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) same
    · exact mul_left_cancel₀ hb (congrArg Prod.snd same)
  deriv_ne_zero _ w := by
    intro hzero
    have hpair := (deriv_kinkMap_fst b w).symm.trans hzero
    have hfst : 2 * π * (cos (2 * π * w) ^ 2 - sin (2 * π * w) ^ 2) = 0 :=
      congrArg Prod.fst hpair
    have hsnd : 2 * π * cos (2 * π * w) = 0 := congrArg Prod.snd hpair
    have cw := (mul_eq_zero.mp hsnd).resolve_left Real.two_pi_pos.ne'
    have hsub := (mul_eq_zero.mp hfst).resolve_left Real.two_pi_pos.ne'
    have hsum := sin_sq_add_cos_sq (2 * π * w)
    rw [cw] at hsub hsum
    linarith
  no_triple _ _ _ v w z hvw hvz := by
    by_contra hall
    push Not at hall
    obtain ⟨dvw, dvz, dwz⟩ := hall
    obtain ⟨-, sw, cw, -⟩ := kinkMap_double hvw dvw
    obtain ⟨-, sz, cz, -⟩ := kinkMap_double hvz dvz
    refine dwz ?_
    simp only [kinkMap, sw, sz, cw, cz]
  transverse _ _ v w hvw dvw := by
    obtain ⟨sv, sw, cw, cv⟩ := kinkMap_double hvw dvw
    change
      (deriv (fun z => (kinkMap b z).1) v).1 * (deriv (fun z => (kinkMap b z).1) w).2 -
        (deriv (fun z => (kinkMap b z).1) v).2 * (deriv (fun z => (kinkMap b z).1) w).1 ≠ 0
    rw [deriv_kinkMap_fst b v, deriv_kinkMap_fst b w]
    change
      2 * π * (cos (2 * π * v) ^ 2 - sin (2 * π * v) ^ 2) * (2 * π * cos (2 * π * w)) -
        2 * π * cos (2 * π * v) * (2 * π * (cos (2 * π * w) ^ 2 - sin (2 * π * w) ^ 2)) ≠ 0
    rw [sv, sw, cw]
    rcases cv with p | p <;> rw [p] <;> intro hzero <;> nlinarith [mul_pos pi_pos pi_pos]
  finite := by
    refine Set.Finite.subset (Set.finite_singleton ((0, 0) : ℝ × ℝ)) ?_
    rintro _ ⟨_, _, v, w, rfl, hw, dvw⟩
    have hvw : (kinkMap b v).1 = (kinkMap b w).1 := hw.symm
    have sv := (kinkMap_double hvw dvw).1
    change (kinkMap b v).1 = ((0, 0) : ℝ × ℝ)
    simp only [kinkMap, sv, zero_mul]

/-- The kinked curve lies over the origin at the parameters `0` and `1/2`, where its heights are
`b` and `-b`. -/
theorem kinkMap_zero_half (b : ℝ) :
    kinkMap b 0 = (((0, 0) : ℝ × ℝ), b) ∧
      kinkMap b (1 / 2) = (((0, 0) : ℝ × ℝ), -b) := by
  have half : 2 * π * (1 / 2 : ℝ) = π := by ring
  refine ⟨?_, ?_⟩
  · rw [kinkMap, mul_zero, sin_zero, cos_zero, zero_mul, mul_one]
  · rw [kinkMap, half, sin_pi, cos_pi, zero_mul, mul_neg_one]

/-- The kinked diagram crosses itself at the origin and nowhere else. -/
theorem kink_crossings (b : ℝ) (hb : b ≠ 0) :
    (kink b hb).crossings = {((0, 0) : ℝ × ℝ)} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, _, v, w, rfl, hw, dvw⟩
    have hvw : (kinkMap b v).1 = (kinkMap b w).1 := hw.symm
    have sv := (kinkMap_double hvw dvw).1
    change (kinkMap b v).1 = ((0, 0) : ℝ × ℝ)
    simp only [kinkMap, sv, zero_mul]
  · rintro _ rfl
    obtain ⟨atZero, atHalf⟩ := kinkMap_zero_half b
    refine ⟨(0 : Fin 1), (0 : Fin 1), 0, 1 / 2,
      congrArg Prod.fst atZero, congrArg Prod.fst atHalf, ?_⟩
    intro meet
    have same : kinkMap b 0 = kinkMap b (1 / 2) := meet
    have hflip : b = -b := congrArg Prod.snd ((atZero.symm.trans same).trans atHalf)
    refine hb ?_
    linarith

/-- Over a crossing the two strands have heights `a cos 2πx` and `a cos 2πy`, and the two cosines
are different. -/
theorem kink_cos_ne
    (hxy : (kinkMap a x).1 = (kinkMap a y).1)
    (hdist : kinkMap a x ≠ kinkMap a y) :
    cos (2 * π * x) ≠ cos (2 * π * y) := by
  obtain ⟨-, -, cy, cx⟩ := kinkMap_double hxy hdist
  rw [cy]
  rcases cx with p | p <;> rw [p] <;> norm_num

/-- Every double point of the plane projection of the kinked curve is the origin. -/
theorem kinkMap_fst_eq_zero
    (hxy : (kinkMap a x).1 = (kinkMap a y).1)
    (hdist : kinkMap a x ≠ kinkMap a y) :
    (kinkMap a x).1 = ((0, 0) : ℝ × ℝ) := by
  simp only [kinkMap, (kinkMap_double hxy hdist).1, zero_mul]

end Khovanov.PlaneDiagram
