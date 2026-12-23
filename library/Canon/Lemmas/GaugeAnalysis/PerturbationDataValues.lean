/-
Values separating cylinder data and gradients from near variants.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.InstantonFloer.ModelTubes
import Canon.Lemmas.InstantonFloer.StereographicDegree
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.TorusFrame
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# What cylinder data are not

The loops of cylinder data close up after one period, and those through one point of the closed disc
share their base point up to the rim; the function of the holonomies need be invariant only under a
common conjugation; the density is non-negative and vanishes near the rim.  A function with a
corner has no gradient.

* `GaugeAnalysis.not_cylinderData_halfTube`, `GaugeAnalysis.not_cylinderData_rimShift`: on the loops.
* `GaugeAnalysis.exists_cylinderData_not_separately_invariant`: on the function of the holonomies.
* `GaugeAnalysis.not_cylinderData_signedDensity`, `GaugeAnalysis.not_cylinderData_rimDensity`: on the
  densities.
* `GaugeAnalysis.not_isGradient_abs`: on gradients.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory
open InstantonFloer.Closed
open SingularInstanton (imUnit)

noncomputable section

namespace GaugeAnalysis

/-- The loops round the first circle run at half speed: after the time `2π` they are half way. -/
def halfTube (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Manifold.FlatTorus 3 := tube (τ / 2) y

/-- The point `(1, 0)` on the rim of the disc. -/
def rimPoint : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- A density of integral one which is negative near `(5/8, 0)`. -/
def signedDensity (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * discDensity y - discDensity (y - EuclideanSpace.single 0 (1 / 4))

/-- No data contain loops which close only after two periods. -/
theorem not_cylinderData_halfTube (D : CylinderData (Manifold.FlatTorus 3)) (j : Fin D.l) :
    D.q j ≠ halfTube := by
  intro h
  have h1 : D.q j (0 + 2 * Real.pi) 0 = D.q j 0 0 := D.periodic_q j 0 0
  rw [h, halfTube, halfTube, zero_add, mul_div_cancel_left₀ _ two_ne_zero, zero_div] at h1
  refine shiftedTube_zero_ne ?_
  rw [shiftedTube, discBump.one_of_mem_closedBall (by simp [discBump]), mul_one, zero_add]
  exact h1

/-- No data contain two families of loops whose base points differ only near the rim. -/
theorem not_cylinderData_rimShift (D : CylinderData (Manifold.FlatTorus 3)) (j j' : Fin D.l) :
    ¬ (D.q j = (fun τ y => shiftedTube τ (y - rimPoint)) ∧
      D.q j' = fun τ y => tube τ (y - rimPoint)) := by
  rintro ⟨h, h'⟩
  obtain ⟨η, hη, hb⟩ := D.base_q
  have h1 := hb j j' 0 rimPoint (by simpa using hη.le) (by simp [rimPoint])
  simp only [h, h', sub_self] at h1
  exact shiftedTube_zero_ne h1

/-- The function of the holonomies of two loops need not be invariant when they are conjugated
separately. -/
theorem exists_cylinderData_not_separately_invariant :
    ∃ (D : CylinderData (Manifold.FlatTorus 3)) (g w : Fin D.l → ℍ[ℝ]),
      (∀ j, ‖g j‖ = 1) ∧ D.h (fun j => g j * w j * star (g j)) ≠ D.h w := by
  have hre : ∀ (g v : ℍ[ℝ]), ‖g‖ = 1 → (g * v * star g).re = v.re := fun g v hg => by
    have hg' : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
    simp
    linear_combination v.re * hg'
  let D : CylinderData (Manifold.FlatTorus 3) :=
    { l := 2
      q := fun _ => tube
      h := fun w => (w 0 * w 1).re
      μ := discDensity
      contMDiff_q := fun _ => contMDiff_tube_comp contDiff_id
      periodic_q := fun _ y τ => tube_add_two_pi τ y
      immersion_q := fun _ τ y _ => injective_mfderiv_tube τ y
      base_q := ⟨1, one_pos, fun _ _ _ _ _ _ => rfl⟩
      contDiff_h := (LinearMap.toContinuousLinearMap
        ({ toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          ℍ[ℝ] →ₗ[ℝ] ℝ)).contDiff.comp
        ((contDiff_apply ℝ ℍ[ℝ] 0).mul (contDiff_apply ℝ ℍ[ℝ] 1))
      invariant_h := fun g w hg => by
        have hs : star g * g = 1 := by
          rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hg]; simp
        have hp : g * w 0 * star g * (g * w 1 * star g) = g * (w 0 * w 1) * star g := by
          simp only [mul_assoc]
          rw [← mul_assoc (star g) g, hs, one_mul]
        rw [hp, hre g _ hg]
      contDiff_μ := ContDiffBump.contDiff_normed _
      nonneg_μ := fun y => ContDiffBump.nonneg_normed _ y
      support_μ := ⟨1 / 2, by norm_num, fun y hy => Function.notMem_support.1 fun h => by
        rw [discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
        exact absurd h hy.not_gt⟩
      integral_μ := ContDiffBump.integral_normed _ }
  refine ⟨D, ![1, imUnit 1], ![imUnit 0, imUnit 0], fun j => ?_, ?_⟩
  · fin_cases j
    · simp
    · exact SingularInstanton.norm_imUnit 1
  · change ((1 : ℍ[ℝ]) * imUnit 0 * star 1 * (imUnit 1 * imUnit 0 * star (imUnit 1))).re ≠
      (imUnit 0 * imUnit 0).re
    simp [imUnit_re, imUnit_imI, imUnit_imJ, imUnit_imK]
    norm_num

/-- The density is continuous, supported in the ball of radius one half and positive inside. -/
theorem discDensity_facts :
    (∀ y : EuclideanSpace ℝ (Fin 2), 1 / 2 ≤ ‖y‖ → discDensity y = 0) ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ < 1 / 2 → 0 < discDensity y := by
  refine ⟨fun y hy => Function.notMem_support.1 fun h => ?_, fun y hy => ?_⟩
  · rw [discDensity, ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h
    exact absurd h hy.not_gt
  · refine (ContDiffBump.nonneg_normed _ y).lt_of_ne' (Function.mem_support.1 ?_)
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff]
    exact hy

/-- The signed density is smooth, of integral one and vanishes near the rim and outside. -/
theorem signedDensity_facts : ContDiff ℝ ∞ signedDensity ∧ (∫ y, signedDensity y = 1) ∧
    ∀ y, 3 / 4 ≤ ‖y‖ → signedDensity y = 0 := by
  have hs : ContDiff ℝ ∞ discDensity := ContDiffBump.contDiff_normed _
  have hi : Integrable discDensity := ContDiffBump.integrable_normed _
  have h1 : ∫ y, discDensity y = 1 := ContDiffBump.integral_normed _
  refine ⟨(contDiff_const.mul hs).sub (hs.comp (contDiff_id.sub contDiff_const)), ?_,
    fun y hy => ?_⟩
  · unfold signedDensity
    rw [integral_sub (hi.const_mul 2) (hi.comp_sub_right _), integral_const_mul,
      integral_sub_right_eq_self discDensity, h1]
    norm_num
  · have hn : ‖(EuclideanSpace.single 0 (1 / 4) : EuclideanSpace ℝ (Fin 2))‖ = 1 / 4 := by simp
    have h2 := norm_sub_norm_le y (EuclideanSpace.single 0 (1 / 4))
    rw [hn] at h2
    rw [signedDensity, discDensity_facts.1 y (by linarith), discDensity_facts.1 _ (by linarith)]
    norm_num

/-- No data have a density which takes a negative value. -/
theorem not_cylinderData_signedDensity (D : CylinderData (Manifold.FlatTorus 3)) :
    D.μ ≠ signedDensity := by
  intro h
  have h1 := D.nonneg_μ (EuclideanSpace.single 0 (5 / 8))
  rw [h, signedDensity, discDensity_facts.1 _ (by simp; norm_num)] at h1
  have h2 := discDensity_facts.2 (EuclideanSpace.single 0 (5 / 8) -
    EuclideanSpace.single 0 (1 / 4)) (by rw [← PiLp.single_sub]; simp; norm_num)
  linarith

/-- No data have a density which does not vanish on the rim. -/
theorem not_cylinderData_rimDensity (D : CylinderData (Manifold.FlatTorus 3)) :
    D.μ ≠ fun y => discDensity (y - rimPoint) := by
  intro h
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  have h1 := hμ rimPoint (by simpa [rimPoint] using hr.le)
  simp only [h, sub_self] at h1
  exact (discDensity_facts.2 0 (by simp)).ne' h1

/-- The modulus of the pairing with `(i, 0, 0)` has no gradient at zero, though its junk derivative
along every line vanishes there. -/
theorem not_isGradient_abs (ν : Form (Manifold.FlatTorus 3)) :
    ¬ IsGradient torusModel (fun B =>
      |l2Inner torusModel (fun a _ => ![imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)) B|)
      0 ν := by
  rintro ⟨-, h⟩
  have hb : IsConnection (fun a _ => ![imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3)) := fun a =>
    ⟨contMDiff_const, fun _ => by fin_cases a <;> simp [imUnit_re]⟩
  have h1 := (h _ hb fun _ => .of_compactSpace _).differentiableAt
  have hl : ∀ s : ℝ, l2Inner torusModel
      (fun a _ => ![imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3))
      (0 + s • (fun a _ => ![imUnit 0, 0, 0] a : Form (Manifold.FlatTorus 3))) = s := fun s => by
    simp [l2Inner, Fin.sum_univ_three, real_inner_smul_right,
      Manifold.FlatTorus.frameVolume_torusFrame_eq_haar, torusModel,
      SingularInstanton.norm_imUnit]
  simp only [hl] at h1
  exact not_differentiableAt_abs_zero h1

end GaugeAnalysis

end
