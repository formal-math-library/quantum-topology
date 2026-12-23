/-
The Lagrangian S¹ × ℝ² in ℂ³.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Chain

/-!
# The Lagrangian `S¹ × ℝ²` in `ℂ³`

## Main definition

* `SkeinCount.FlatPair.tube`: the Lagrangian, as a map of the thickened punctured plane.

## Main results

* `SkeinCount.FlatPair.isLagrangianEmbedding_tube`: it is a Lagrangian.
* `SkeinCount.FlatPair.exists_det_mfderiv_tube`: its phase turns once round the circle.
-/

open Manifold Set SkeinCount.ToricDisc SkeinsOnBranes
open scoped ComplexConjugate ContDiff InnerProductSpace

noncomputable section

namespace SkeinCount.FlatPair

/-- The point `(y / |y|, log |y|, x₂)` of `ℂ³`, where `y` is the horizontal part of `x`. -/
def tubeFormula (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![horizontal x / ‖horizontal x‖, Real.log ‖horizontal x‖, x 2]

/-- The Lagrangian `S¹ × ℝ²`, as a map of the thickened punctured plane. -/
def tube (m : thickening punctured) : Fin 3 → ℂ := tubeFormula m.1

/-- The formula is smooth away from the axis. -/
theorem contDiffAt_tubeFormula {x : EuclideanSpace ℝ (Fin 3)} (hx : horizontal x ≠ 0) :
    ContDiffAt ℝ ∞ tubeFormula x := by
  have h2 : ContDiffAt ℝ ∞ (fun y => ‖horizontal y‖) x := horizontal.contDiff.contDiffAt.norm ℝ hx
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · simp only [tubeFormula, div_eq_mul_inv]
    exact horizontal.contDiff.contDiffAt.mul
      ((contDiffAt_inv ℝ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx))).comp x
        (Complex.ofRealCLM.contDiff.contDiffAt.comp x h2))
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (h2.log (norm_ne_zero_iff.2 hx))
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt

/-- The derivative of the formula. -/
theorem fderiv_tubeFormula {x v : EuclideanSpace ℝ (Fin 3)} (hx : horizontal x ≠ 0) {q : ℂ}
    (hq : horizontal v = q * horizontal x) : fderiv ℝ tubeFormula x v =
      ![horizontal x / ‖horizontal x‖ * (q.im * Complex.I), q.re, v 2] := by
  set y := horizontal x with hy
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hn' : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have e2 : HasDerivAt (fun t : ℝ => tubeFormula (x + t • v)) (fderiv ℝ tubeFormula x v) 0 :=
    ((contDiffAt_tubeFormula hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)
  refine e2.unique (hasDerivAt_pi.2 fun k => ?_)
  have k1 : HasDerivAt (fun t : ℝ => horizontal (x + t • v)) (q * y) 0 :=
    hq ▸ (horizontal.hasFDerivAt (x := x)).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have e0 : horizontal (x + (0 : ℝ) • v) = y := by simp [hy]
  have k2 : HasDerivAt (fun t : ℝ => ‖horizontal (x + t • v)‖) (‖y‖ * q.re) 0 := by
    have h3 := k1.norm_sq.sqrt (by rw [e0]; exact pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _), e0] at h3
    refine h3.congr_deriv ?_
    have h4 : ⟪y, q * y⟫_ℝ = ‖y‖ ^ 2 * q.re := by
      rw [Complex.inner, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
        Complex.re_ofReal_mul]
    rw [h4]
    field_simp
  fin_cases k
  · refine (k1.div k2.ofReal_comp (by rwa [e0])).congr_deriv ?_
    rw [e0]
    simp
    field_simp
    linear_combination -Complex.re_add_im q
  · refine (k2.log (by rwa [e0])).ofReal_comp.congr_deriv ?_
    rw [e0, mul_div_cancel_left₀ _ hn]
    rfl
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      (x := x)).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp) |>.ofReal_comp

/-- The derivative of the Lagrangian. -/
theorem mfderiv_tube (m : thickening punctured) {v : EuclideanSpace ℝ (Fin 3)} {q : ℂ}
    (hq : horizontal v = q * horizontal m.1) :
    (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tube m v : Fin 3 → ℂ) =
      ![horizontal m.1 / ‖horizontal m.1‖ * (q.im * Complex.I), q.re, v 2] := by
  have h0 := mem_thickening_punctured.1 m.2
  have h := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, Fin 3 → ℂ)) m (g := tubeFormula)
    (f := (Subtype.val : thickening punctured → EuclideanSpace ℝ (Fin 3)))
    ((contDiffAt_tubeFormula h0).differentiableAt (by simp)).mdifferentiableAt
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).trans (fderiv_tubeFormula h0 hq)

/-- The point of three-space of a point of the Lagrangian. -/
def untube (b : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (b 1).re * (b 0).re, Real.exp (b 1).re * (b 0).im, (b 2).re]

/-- A point of three-space can be read off from its point of the Lagrangian. -/
theorem untube_tubeFormula {x : EuclideanSpace ℝ (Fin 3)} (hx : horizontal x ≠ 0) :
    untube (tubeFormula x) = x := by
  have h0 : 0 < ‖horizontal x‖ := norm_pos_iff.2 hx
  have h3 : (‖horizontal x‖ : ℂ) * (horizontal x / ‖horizontal x‖) = horizontal x :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 h0.ne')
  have h1 : (tubeFormula x 1).re = Real.log ‖horizontal x‖ := rfl
  have h2 : tubeFormula x 0 = horizontal x / ‖horizontal x‖ := rfl
  rw [untube, h1, h2, Real.exp_log h0, ← Complex.re_ofReal_mul, ← Complex.im_ofReal_mul, h3,
    horizontal_apply]
  ext k
  fin_cases k <;> rfl

/-- **The tube is a Lagrangian.** -/
theorem isLagrangianEmbedding_tube : Flat.symplectic.IsLagrangianEmbedding (𝓡 3) tube := by
  have h0 (m : thickening punctured) := mem_thickening_punctured.1 m.2
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ tube := fun m =>
    (contDiffAt_tubeFormula (h0 m)).contMDiffAt.comp m contMDiff_subtype_val.contMDiffAt
  have hq (m : thickening punctured) (v) :=
    mfderiv_tube m (div_mul_cancel₀ (horizontal v) (h0 m)).symm
  refine ⟨⟨.of_comp hs.continuous (g := untube) ?_ ?_, hs, fun m => ?_⟩, ?_, fun m v w => ?_⟩
  · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k
    all_goals simp; fun_prop
  · have h : untube ∘ tube = Subtype.val := funext fun m => untube_tubeFormula (h0 m)
    exact h ▸ Topology.IsEmbedding.subtypeVal
  · refine (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 3)) hv => ?_
    have h := (hq m v).symm.trans hv
    have h1 : (horizontal v / horizontal m.1).re = 0 := Complex.ofReal_eq_zero.1 (congrFun h 1)
    have h2 : v 2 = 0 := Complex.ofReal_eq_zero.1 (congrFun h 2)
    have h3 : (horizontal v / horizontal m.1).im = 0 := by
      have h4 : horizontal m.1 / ‖horizontal m.1‖ *
        ((horizontal v / horizontal m.1).im * Complex.I) = 0 := congrFun h 0
      simpa [h0 m] using h4
    have h5 : horizontal v = 0 := by
      rw [← div_mul_cancel₀ (horizontal v) (h0 m),
        Complex.ext (z := horizontal v / horizontal m.1) (w := 0) h1 h3, zero_mul]
    rw [horizontal_apply] at h5
    refine PiLp.ext fun k => ?_
    fin_cases k
    exacts [congrArg Complex.re h5, congrArg Complex.im h5, h2]
  · exact Flat.isLagrangian.2.1
  · refine (congrArg₂ (fun a b => Flat.form ![a, b]) (hq m v) (hq m w)).trans ?_
    rw [Flat.form_apply, Fin.sum_univ_three]
    simp
    ring

/-- The determinant of tangent vectors of the tube has the phase of `i y`. -/
theorem exists_det_mfderiv_tube (m : thickening punctured) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ∃ r : ℝ, Matrix.det (Matrix.of fun k => (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tube m (v k) :
      Fin 3 → ℂ)) = r * (horizontal m.1 / ‖horizontal m.1‖ * Complex.I) := by
  have hq (k) := mfderiv_tube m
    (div_mul_cancel₀ (horizontal (v k)) (mem_thickening_punctured.1 m.2)).symm
  let q (k) : ℂ := horizontal (v k) / horizontal m.1
  refine ⟨Matrix.det (Matrix.of fun k => ![(q k).im, (q k).re, v k 2]), ?_⟩
  simp only [hq]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [q]
  ring

end SkeinCount.FlatPair
