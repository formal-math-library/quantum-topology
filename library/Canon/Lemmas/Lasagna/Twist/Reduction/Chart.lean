/-
The chart of space over a crossing of two plane curves.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.LevelSurface
import Canon.Lemmas.Lasagna.Twist.Winding.PlanePicture
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.CornerChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The chart over a crossing

Two plane curves `u` and `v` which span a chart of the plane near a crossing give a chart of
space whose image is the vertical cylinder over a small square of that chart: the imaginary part
of the first coordinate runs along `u`, the last coordinate along `v`, and the height is that of
the branch over `v` moved by a multiple of the real part of the first coordinate.

## Main definitions

* `Lasagna.Winding.squash ε`: a diffeomorphism of the line onto `(-ε, ε)`.
* `Lasagna.Winding.squashedBump`: the bump of the height read through `squash 1`.
* `Lasagna.Winding.crossingChart`: the chart.

## Main results

* `Lasagna.Winding.crossingChart_injective`, `Lasagna.Winding.fderiv_crossingChart_injective`:
  it is an injective immersion.
-/

open Set Filter Topology Lasagna.LevelSheet Diagram
open scoped ContDiff Real

noncomputable section

namespace Lasagna.Winding

/-- A diffeomorphism of the line onto `(-ε, ε)`. -/
def squash (ε y : ℝ) : ℝ := ε * (2 / π) * Real.arctan y

theorem contDiff_squash (ε : ℝ) : ContDiff ℝ ∞ (squash ε) :=
  contDiff_const.mul Real.contDiff_arctan

theorem hasDerivAt_squash (ε y : ℝ) :
    HasDerivAt (squash ε) (ε * (2 / π) * (1 / (1 + y ^ 2))) y :=
  (Real.hasDerivAt_arctan y).const_mul _

theorem deriv_squash_pos {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    0 < ε * (2 / π) * (1 / (1 + y ^ 2)) := by
  positivity

theorem squash_zero (ε : ℝ) : squash ε 0 = 0 := by simp [squash]

theorem abs_squash_lt {ε : ℝ} (hε : 0 < ε) (y : ℝ) : |squash ε y| < ε := by
  have h1 := Real.arctan_lt_pi_div_two y
  have h2 := Real.neg_pi_div_two_lt_arctan y
  have h3 : |Real.arctan y| < π / 2 := abs_lt.2 ⟨h2, h1⟩
  rw [squash, abs_mul, abs_of_pos (by positivity : 0 < ε * (2 / π))]
  calc ε * (2 / π) * |Real.arctan y| < ε * (2 / π) * (π / 2) :=
        mul_lt_mul_of_pos_left h3 (by positivity)
    _ = ε := by field_simp

theorem squash_injective {ε : ℝ} (hε : 0 < ε) : Function.Injective (squash ε) := fun a b h =>
  Real.arctan_injective (mul_left_cancel₀ (by positivity : ε * (2 / π) ≠ 0) h)

theorem exists_squash_eq {ε a : ℝ} (hε : 0 < ε) (ha : |a| < ε) : ∃ y, squash ε y = a := by
  refine ⟨Real.tan (π / 2 * (a / ε)), ?_⟩
  have h : |π / 2 * (a / ε)| < π / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2), abs_div, abs_of_pos hε]
    calc π / 2 * (|a| / ε) < π / 2 * 1 :=
          mul_lt_mul_of_pos_left ((div_lt_one hε).2 ha) (by positivity)
      _ = π / 2 := mul_one _
  rw [squash, Real.arctan_tan (abs_lt.1 h).1 (abs_lt.1 h).2]
  field_simp

/-- The bump of the height read through `squash 1`. -/
def squashedBump (w : ℝ) : ℝ := if |w| < 1 then heightBump (Real.tan (π / 2 * w)) else 0

theorem squashedBump_squash {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    squashedBump (squash ε y / ε) = heightBump y := by
  have h : |squash ε y / ε| < 1 := by
    rw [abs_div, abs_of_pos hε, div_lt_one hε]
    exact abs_squash_lt hε y
  have e : π / 2 * (squash ε y / ε) = Real.arctan y := by
    rw [squash]
    field_simp
  rw [squashedBump, if_pos h, e, Real.tan_arctan]

theorem squashedBump_zero : squashedBump 0 = 1 := by
  rw [squashedBump, if_pos (by norm_num), mul_zero, Real.tan_zero, heightBump_eq (by norm_num)]
  norm_num

theorem squashedBump_eq_zero {w : ℝ} (h : 1 / 2 ≤ |w|) : squashedBump w = 0 := by
  rw [squashedBump]
  split
  · rename_i hw
    apply heightBump_eq_zero
    have h1 : |π / 2 * w| < π / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
      calc π / 2 * |w| < π / 2 * 1 := mul_lt_mul_of_pos_left hw (by positivity)
        _ = π / 2 := mul_one _
    have hmem : ∀ {a : ℝ}, |a| < π / 2 → a ∈ Ioo (-(π / 2)) (π / 2) := fun ha => abs_lt.1 ha
    have hq : |π / 4| < π / 2 := by
      rw [abs_of_pos (by positivity)]
      linarith [Real.pi_pos]
    rcases le_abs'.1 h with h2 | h2
    · have h3 : Real.tan (π / 2 * w) ≤ Real.tan (-(π / 4)) :=
        Real.strictMonoOn_tan.monotoneOn (hmem h1) (hmem (by rwa [abs_neg]))
          (by nlinarith [Real.pi_pos])
      rw [Real.tan_neg, Real.tan_pi_div_four] at h3
      exact le_abs'.2 (Or.inl h3)
    · have h3 : Real.tan (π / 4) ≤ Real.tan (π / 2 * w) :=
        Real.strictMonoOn_tan.monotoneOn (hmem hq) (hmem h1) (by nlinarith [Real.pi_pos])
      rw [Real.tan_pi_div_four] at h3
      exact le_abs'.2 (Or.inr h3)
  · rfl

theorem contDiff_squashedBump : ContDiff ℝ ∞ squashedBump := by
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases lt_or_ge |w| 1 with hw | hw
  · have hev : squashedBump =ᶠ[𝓝 w] fun a => heightBump (Real.tan (π / 2 * a)) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hw] with a ha
      rw [squashedBump, if_pos ha]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hcos : Real.cos (π / 2 * w) ≠ 0 := by
      have h1 : |π / 2 * w| < π / 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
        calc π / 2 * |w| < π / 2 * 1 := mul_lt_mul_of_pos_left hw (by positivity)
          _ = π / 2 := mul_one _
      exact (Real.cos_pos_of_mem_Ioo (abs_lt.1 h1)).ne'
    exact contDiff_heightBump.contDiffAt.comp w
      ((Real.contDiffAt_tan.2 hcos).comp w (contDiffAt_const.mul contDiffAt_id))
  · have hev : squashedBump =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show (1 / 2 : ℝ) < |w| by linarith)] with a ha
      exact squashedBump_eq_zero (le_of_lt ha)
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The point over `a` in the plane at the height `h`. -/
def raisePoint : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.1 0, p.1 1, p.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

theorem raisePoint_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    raisePoint p = !₂[p.1 0, p.1 1, p.2] := rfl

theorem vertProj_raisePoint (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    vertProj (raisePoint p) = p.1 := by
  ext i
  fin_cases i <;> simp [vertProj, raisePoint_apply]

theorem raisePoint_vertProj (z : EuclideanSpace ℝ (Fin 3)) :
    raisePoint (vertProj z, z 2) = z := by
  ext i
  fin_cases i <;> simp [vertProj, raisePoint_apply]

theorem raisePoint_injective : Function.Injective raisePoint := fun p q h => by
  have h2 : (raisePoint p) 2 = (raisePoint q) 2 := by rw [h]
  exact Prod.ext (by rw [← vertProj_raisePoint p, h, vertProj_raisePoint])
    (by simpa [raisePoint_apply] using h2)

/-- The chart over a crossing at `x` of the curves `u` and `v`, with `g` the height over `v` and
`l` the scale of the height. -/
def crossingChart (u v : ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (g : ℝ → ℝ) (ε l : ℝ) (p : Slice) : EuclideanSpace ℝ (Fin 3) :=
  raisePoint (u (squash ε p.1.im) + v (squash ε p.2) - x, g (squash ε p.2) + l * (p.1.re - 1))

variable {u v : ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} {g : ℝ → ℝ}
  {ε l : ℝ}

theorem contDiff_crossingChart (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (crossingChart u v x g ε l) := by
  have him : ContDiff ℝ ∞ fun p : Slice => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hre : ContDiff ℝ ∞ fun p : Slice => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hsn : ContDiff ℝ ∞ fun p : Slice => squash ε p.2 :=
    (contDiff_squash ε).comp contDiff_snd
  exact raisePoint.contDiff.comp ((((hu.comp ((contDiff_squash ε).comp him)).add
    (hv.comp hsn)).sub contDiff_const).prodMk ((hg.comp hsn).add
      (contDiff_const.mul (hre.sub contDiff_const))))

theorem crossingChart_injective (h : PlaneCurve.IsChart u v ε) (hε : 0 < ε) (hl : l ≠ 0) :
    Function.Injective (crossingChart u v x g ε l) := by
  intro p q hpq
  obtain ⟨h1, h2⟩ := Prod.mk.inj (raisePoint_injective hpq)
  rw [sub_left_inj] at h1
  obtain ⟨e1, e2⟩ := h _ _ _ _ (abs_squash_lt hε _).le (abs_squash_lt hε _).le
    (abs_squash_lt hε _).le (abs_squash_lt hε _).le h1
  rw [e2, add_right_inj, mul_right_inj' hl, sub_left_inj] at h2
  exact Prod.ext (Complex.ext h2 (squash_injective hε e1)) (squash_injective hε e2)

/-- The differential of the chart. -/
theorem fderiv_crossingChart_apply (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hg : ContDiff ℝ ∞ g) (p w : Slice) :
    fderiv ℝ (crossingChart u v x g ε l) p w = raisePoint
      ((w.1.im * (ε * (2 / π) * (1 / (1 + p.1.im ^ 2)))) • deriv u (squash ε p.1.im) +
        (w.2 * (ε * (2 / π) * (1 / (1 + p.2 ^ 2)))) • deriv v (squash ε p.2),
        w.2 * (ε * (2 / π) * (1 / (1 + p.2 ^ 2))) * deriv g (squash ε p.2) + l * w.1.re) := by
  have him : HasFDerivAt (fun p : Slice => p.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have hre : HasFDerivAt (fun p : Slice => p.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have hsn : HasFDerivAt (fun p : Slice => p.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
  have h1 := ((hu.differentiable (by simp) _).hasDerivAt.scomp p.1.im
    (hasDerivAt_squash ε p.1.im)).hasFDerivAt.comp p him
  have h2 := ((hv.differentiable (by simp) _).hasDerivAt.scomp p.2
    (hasDerivAt_squash ε p.2)).hasFDerivAt.comp p hsn
  have h3 := ((hg.differentiable (by simp) _).hasDerivAt.scomp p.2
    (hasDerivAt_squash ε p.2)).hasFDerivAt.comp p hsn
  have h := raisePoint.hasFDerivAt.comp p
    (((h1.add h2).sub_const x).prodMk (h3.add ((hre.sub_const 1).const_mul l)))
  erw [h.fderiv]
  simp [smul_smul, mul_assoc]

theorem fderiv_crossingChart_injective (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hg : ContDiff ℝ ∞ g) (hli : ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
      LinearIndependent ℝ ![deriv u a, deriv v b]) (hε : 0 < ε) (hl : l ≠ 0) (p : Slice) :
    Function.Injective (fderiv ℝ (crossingChart u v x g ε l) p) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [fderiv_crossingChart_apply hu hv hg, ← map_zero raisePoint] at hw
  obtain ⟨h1, h2⟩ := Prod.mk.inj (raisePoint_injective hw)
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1
    (hli _ _ (abs_squash_lt hε _).le (abs_squash_lt hε _).le) _ _ h1
  have e1 : w.1.im = 0 :=
    (mul_eq_zero.1 ha).resolve_right (deriv_squash_pos hε _).ne'
  have e2 : w.2 = 0 := (mul_eq_zero.1 hb).resolve_right (deriv_squash_pos hε _).ne'
  rw [e2, zero_mul, zero_mul, zero_add] at h2
  exact Prod.ext (Complex.ext ((mul_eq_zero.1 h2).resolve_left hl) e1) e2

/-- The chart covers the cylinder over the open square. -/
theorem mem_range_crossingChart (hε : 0 < ε) (hl : l ≠ 0) {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ range (crossingChart u v x g ε l) ↔
      ∃ a b, |a| < ε ∧ |b| < ε ∧ vertProj z = u a + v b - x := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, abs_squash_lt hε _, abs_squash_lt hε _, vertProj_raisePoint _⟩
  · rintro ⟨a, b, ha, hb, hz⟩
    obtain ⟨y, rfl⟩ := exists_squash_eq hε ha
    obtain ⟨r, rfl⟩ := exists_squash_eq hε hb
    refine ⟨(⟨(z 2 - g (squash ε r)) / l + 1, y⟩, r), ?_⟩
    conv_rhs => rw [← raisePoint_vertProj z, hz]
    rw [crossingChart]
    congr 2
    simp
    field_simp
    ring

end Lasagna.Winding

end
