/-
Coordinates at a saddle of a bend in which its surface is the wall of a neck.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Neck
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The saddle of a bend

The function `x³ / 3 - x + y² - w²`, whose zero set is the surface of a bend, has a saddle at the
point `(1, 0, 0)`. On the half space `-1 < x` it is the function of a neck in other coordinates,
each of which depends on one of the old coordinates only.

## Main definitions

* `bendMorse`: the coordinates.

## Main results

* `neck_bendMorse`: the function in these coordinates.
* `fderiv_bendMorse`: their differential.
-/

open Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The first coordinate at the saddle, which depends on the first coordinate of the bend. -/
def bendLine (x : ℝ) : ℝ := (x - 1) * √((x + 2) / 2)

/-- The derivative of the first coordinate. -/
theorem hasDerivAt_bendLine {x : ℝ} (hx : -2 < x) :
    HasDerivAt bendLine (3 * (x + 1) / (4 * √((x + 2) / 2))) x := by
  have h0 : 0 < (x + 2) / 2 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => (x + 2) / 2) (1 / 2) x :=
    ((hasDerivAt_id x).add_const 2).div_const 2
  refine (((hasDerivAt_id x).sub_const 1).mul (h1.sqrt h0.ne')).congr_deriv ?_
  have h3 : √((x + 2) / 2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have h4 : √((x + 2) / 2) ^ 2 = (x + 2) / 2 := Real.sq_sqrt h0.le
  simp only [id]
  field_simp
  rw [h4]
  ring

/-- The slope of the first coordinate is positive. -/
theorem bendLine_slope_pos {x : ℝ} (hx : -1 < x) : 0 < 3 * (x + 1) / (4 * √((x + 2) / 2)) := by
  have h1 : 0 < √((x + 2) / 2) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < x + 1 := by linarith
  positivity

theorem continuous_bendLine : Continuous bendLine := by
  unfold bendLine
  fun_prop

theorem strictMonoOn_bendLine : StrictMonoOn bendLine (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_bendLine.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  have hx' : -1 < x := hx
  rw [(hasDerivAt_bendLine (by linarith)).deriv]
  exact bendLine_slope_pos hx'

theorem bendLine_neg_one : bendLine (-1) = -√2 := by
  have h : (2 : ℝ) * √(1 / 2) = √2 := by
    rw [show (2 : ℝ) * √(1 / 2) = √(2 ^ 2 * (1 / 2)) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    norm_num
  unfold bendLine
  norm_num at h ⊢
  linarith

/-- The values of the first coordinate. -/
theorem exists_bendLine_eq {a : ℝ} (ha : -√2 < a) : ∃ x, -1 < x ∧ bendLine x = a := by
  have h1 : a ≤ bendLine (|a| + 2) := by
    have : 1 ≤ √((|a| + 2 + 2) / 2) := Real.one_le_sqrt.2 (by linarith [abs_nonneg a])
    unfold bendLine
    nlinarith [le_abs_self a, abs_nonneg a]
  obtain ⟨x, hx, hxa⟩ := intermediate_value_Icc (by linarith [abs_nonneg a])
    continuous_bendLine.continuousOn (⟨by rw [bendLine_neg_one]; exact ha.le, h1⟩ :
      a ∈ Icc (bendLine (-1)) (bendLine (|a| + 2)))
  refine ⟨x, hx.1.lt_of_ne ?_, hxa⟩
  rintro rfl
  exact ha.ne (bendLine_neg_one.symm.trans hxa)

/-- The three coordinates at the saddle. -/
def bendMorseMap (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[bendLine (p 0), √(3 / 2) * p 1, √(3 / 2) * p 2]

theorem contDiffAt_bendMorseMap {p : EuclideanSpace ℝ (Fin 3)} (hp : -2 < p 0) :
    ContDiffAt ℝ ∞ bendMorseMap p := by
  have h0 : (p 0 + 2) / 2 ≠ 0 := by
    have : 0 < (p 0 + 2) / 2 := by linarith
    exact this.ne'
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · have h1 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => (p 0 + 2) / 2) p := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p 0 - 1) p := by fun_prop
    exact h2.mul (h1.sqrt h0)
  · have h1 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => √(3 / 2) * p 1) p := by fun_prop
    exact h1
  · have h1 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => √(3 / 2) * p 2) p := by fun_prop
    exact h1

theorem fderiv_bendMorseMap {p : EuclideanSpace ℝ (Fin 3)} (hp : -2 < p 0)
    (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ bendMorseMap p v =
      !₂[3 * (p 0 + 1) / (4 * √((p 0 + 2) / 2)) * v 0, √(3 / 2) * v 1, √(3 / 2) * v 2] := by
  have h0 := (contDiffAt_bendMorseMap hp).differentiableAt (by simp)
  have hi : ∀ i : Fin 3, HasFDerivAt (fun q => bendMorseMap q i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ bendMorseMap p))
      p := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p h0.hasFDerivAt
  have hc : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  refine PiLp.ext fun i => ?_
  fin_cases i
  · have h1 := (hasDerivAt_bendLine hp).comp_hasFDerivAt p (hc 0)
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hi 0).unique h1)
    simpa using h2
  · have h1 := (hc 1).const_mul √(3 / 2)
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hi 1).unique h1)
    simpa using h2
  · have h1 := (hc 2).const_mul √(3 / 2)
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) ((hi 2).unique h1)
    simpa using h2

/-- The three coordinates are a chart of the half space. -/
theorem exists_bendMorse : ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), φ.source = {p | -1 < p 0} ∧ φ.target = {q | -√2 < q 0} ∧
    ⇑φ = bendMorseMap ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  have h32 : √(3 / 2) ≠ (0 : ℝ) := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hle : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ {p | -1 < p 0} → p 0 ∈ Ici (-1 : ℝ) :=
    fun p hp => (show -1 < p 0 from hp).le
  have hinj : InjOn bendMorseMap {p | -1 < p 0} := fun p hp q hq h => by
    have hi : ∀ i, bendMorseMap p i = bendMorseMap q i := fun i => by rw [h]
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact strictMonoOn_bendLine.injOn (hle p hp) (hle q hq) (hi 0)
    · exact mul_left_cancel₀ h32 (hi 1)
    · exact mul_left_cancel₀ h32 (hi 2)
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 3) | -1 < p 0} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := Manifold.exists_openPartialHomeomorph_of_injOn (n := ∞)
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (f := bendMorseMap) hopen hinj fun p hp => by
      have hp' : -1 < p 0 := hp
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_ ?_
      · filter_upwards [hopen.mem_nhds hp] with q hq
        have hq' : -1 < q 0 := hq
        exact (contDiffAt_bendMorseMap (by linarith)).contMDiffAt
      · rw [mfderiv_eq_fderiv]
        let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
          (fderiv ℝ bendMorseMap p).toLinearMap
        have hi : Function.Injective L := by
          refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
          have hv' : fderiv ℝ bendMorseMap p v = 0 := hv
          rw [fderiv_bendMorseMap (by linarith)] at hv'
          have hi : ∀ i, _ = (0 : EuclideanSpace ℝ (Fin 3)) i := fun i => congrArg (· i) hv'
          refine PiLp.ext fun i => ?_
          fin_cases i
          · exact (mul_eq_zero.1 (hi 0)).resolve_left (bendLine_slope_pos hp').ne'
          · exact (mul_eq_zero.1 (hi 1)).resolve_left h32
          · exact (mul_eq_zero.1 (hi 2)).resolve_left h32
        have hs : Function.Surjective L := LinearMap.injective_iff_surjective.1 hi
        exact ⟨hi, hs⟩
  refine ⟨φ, h1, h2.trans (Subset.antisymm ?_ fun q hq => ?_), h3, contMDiffOn_iff_contDiffOn.1 h4,
    contMDiffOn_iff_contDiffOn.1 h5⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact bendLine_neg_one.symm.trans_lt (strictMonoOn_bendLine self_mem_Ici (hle p hp) hp)
  · obtain ⟨x, hx, hxq⟩ := exists_bendLine_eq hq
    refine ⟨!₂[x, (√(3 / 2))⁻¹ * q 1, (√(3 / 2))⁻¹ * q 2], hx, PiLp.ext fun i => ?_⟩
    fin_cases i
    · exact hxq
    · exact mul_inv_cancel_left₀ h32 _
    · exact mul_inv_cancel_left₀ h32 _

/-- **Coordinates at the saddle of a bend** in which its surface is the wall of a neck. -/
def bendMorse : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  exists_bendMorse.choose

theorem bendMorse_source : bendMorse.source = {p | -1 < p 0} :=
  exists_bendMorse.choose_spec.1

theorem bendMorse_target : bendMorse.target = {q | -√2 < q 0} :=
  exists_bendMorse.choose_spec.2.1

theorem bendMorse_apply (p : EuclideanSpace ℝ (Fin 3)) :
    bendMorse p = !₂[bendLine (p 0), √(3 / 2) * p 1, √(3 / 2) * p 2] :=
  congrFun exists_bendMorse.choose_spec.2.2.1 p

theorem contDiffOn_bendMorse : ContDiffOn ℝ ∞ bendMorse bendMorse.source :=
  exists_bendMorse.choose_spec.2.2.2.1

theorem contDiffOn_bendMorse_symm : ContDiffOn ℝ ∞ bendMorse.symm bendMorse.target :=
  exists_bendMorse.choose_spec.2.2.2.2

/-- The differential of the coordinates. -/
theorem fderiv_bendMorse {p : EuclideanSpace ℝ (Fin 3)} (hp : -2 < p 0)
    (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ bendMorse p v =
      !₂[3 * (p 0 + 1) / (4 * √((p 0 + 2) / 2)) * v 0, √(3 / 2) * v 1, √(3 / 2) * v 2] := by
  rw [show ⇑bendMorse = bendMorseMap from exists_bendMorse.choose_spec.2.2.1]
  exact fderiv_bendMorseMap hp v

/-- **The surface of the bend is the wall of the neck** in these coordinates. -/
theorem neck_bendMorse {p : EuclideanSpace ℝ (Fin 3)} (hp : -2 ≤ p 0) :
    neck (bendMorse p) = 3 / 2 * (p 0 ^ 3 / 3 - p 0 + p 1 ^ 2 - p 2 ^ 2) := by
  have h1 : √((p 0 + 2) / 2) ^ 2 = (p 0 + 2) / 2 := Real.sq_sqrt (by linarith)
  have h2 : √(3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [neck, bendMorse_apply, bendLine, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_pow, h1, h2]
  ring

end FurtherProofs.KuperbergFramed

end
