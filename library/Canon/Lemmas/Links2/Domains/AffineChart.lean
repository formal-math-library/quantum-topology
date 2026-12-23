/-
Affine crossing charts of the plane.
-/
import Canon.FloerAnalysis.Domain

/-!
# Affine crossing charts

Two lines of the plane that cross at a point are the axes of an affine chart.

## Main result

* `Published2.Domains.exists_affineChart`: an affine crossing chart, with its determinant and the
  middles of its quarters.
-/

noncomputable section

open Set Metric Complex

open FloerAnalysis (quadrantPoint)

namespace Published2.Domains

/-- The real linear map that carries `1` to `u` and `i` to `v`. -/
def frameMap (u v : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight u + imCLM.smulRight v

theorem frameMap_apply (u v z : ℂ) : frameMap u v z = z.re * u + z.im * v := by
  simp [frameMap]

theorem det_frameMap (u v : ℂ) : (frameMap u v).det = u.re * v.im - v.re * u.im := by
  show LinearMap.det ((frameMap u v : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, frameMap_apply]

/-- If two sets are, near the point `p`, the lines in the directions `u` and `v`, then they have an
affine crossing chart at `p`, which keeps the orientation when `u` and `v` are a positive frame. -/
theorem exists_affineChart {A B : Set ℂ} {p u v : ℂ} (hd : u.re * v.im - v.re * u.im ≠ 0)
    (hAB : ∀ s t : ℝ, |s| < 1 → |t| < 1 →
      (p + (s * u + t * v) ∈ A ↔ t = 0) ∧ (p + (s * u + t * v) ∈ B ↔ s = 0)) :
    ∃ χ : OpenPartialHomeomorph (univ : Set ℂ) ℂ, Manifold3.IsCrossingChart univ A B p χ ∧
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (χ.symm z : ℂ)) L 0 ∧
        L.det = u.re * v.im - v.re * u.im) ∧
      quadrantPoint χ 0 = p + ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) ∧
      quadrantPoint χ 1 = p + ((-1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v) ∧
      quadrantPoint χ 2 = p + ((-1 / 2 : ℝ) * u + (-1 / 2 : ℝ) * v) ∧
      quadrantPoint χ 3 = p + ((1 / 2 : ℝ) * u + (-1 / 2 : ℝ) * v) := by
  have hd' : (frameMap u v).det ≠ 0 := by rwa [det_frameMap]
  set e := (frameMap u v).toContinuousLinearEquivOfDetNeZero hd' with he
  set χ : OpenPartialHomeomorph (univ : Set ℂ) ℂ :=
    ((Homeomorph.Set.univ ℂ).trans ((Homeomorph.subRight p).trans
      e.symm.toHomeomorph)).toOpenPartialHomeomorph.trans
        (OpenPartialHomeomorph.ofSet (ball 0 1) isOpen_ball) with hχ
  have hsymm (z : ℂ) : (χ.symm z : ℂ) = p + (z.re * u + z.im * v) := by
    rw [← frameMap_apply, add_comm]
    rfl
  refine ⟨χ, ⟨by simp [hχ], by rw [hsymm]; simp, fun z hz => ?_⟩,
    ⟨frameMap u v, ?_, det_frameMap u v⟩, ?_⟩
  · rw [mem_ball_zero_iff] at hz
    rw [hsymm]
    exact hAB _ _ ((abs_re_le_norm z).trans_lt hz) ((abs_im_le_norm z).trans_lt hz)
  · refine ((frameMap u v).hasFDerivAt.const_add p).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact (hsymm z).trans (congrArg (p + ·) (frameMap_apply u v z).symm)
  · have I3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    unfold quadrantPoint
    simp only [hsymm, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_zero, pow_one,
      I_sq, I3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end Published2.Domains
