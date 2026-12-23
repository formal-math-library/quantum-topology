/-
The values of a function along parallel circles as paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FieldOrder

/-!
# Paths along parallel lines

A smooth function on `ℝ × Y` gives a path for every point: its values along the segment of the
length `ℓ` in the first variable.

## Main definition

* `FurtherProofs.InstantonKnot.linePath ℓ g`: the paths.

## Main results

* `FurtherProofs.InstantonKnot.turn_linePath`: the transport along the path.
* `FurtherProofs.InstantonKnot.enorm_iteratedFDeriv_linePath_le`: the derivatives.
-/

open scoped ContDiff Quaternion ENNReal NNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type*} [NormedAddCommGroup Y] {ℓ : ℝ} {g h : ℝ × Y → ℍ[ℝ]}

/-- The values of a function along the segment of the length `ℓ` from a point, as a path. -/
def linePath (ℓ : ℝ) (g : ℝ × Y → ℍ[ℝ]) (v : ℝ × Y) : PathSpace :=
  PathSpace.ofFun fun s => ℓ • g (v.1 + ℓ * s, v.2)

private theorem continuous_segment (hg : Continuous g) (v : ℝ × Y) :
    Continuous fun s => ℓ • g (v.1 + ℓ * s, v.2) := by fun_prop

theorem linePath_fun_add (hg : Continuous g) (hh : Continuous h) (v : ℝ × Y) :
    linePath ℓ (g + h) v = linePath ℓ g v + linePath ℓ h v := by
  refine Eq.trans ?_ (PathSpace.ofFun_add (continuous_segment hg v) (continuous_segment hh v))
  exact congrArg PathSpace.ofFun (funext fun s => smul_add _ _ _)

theorem linePath_fun_smul (c : ℝ) (hg : Continuous g) (v : ℝ × Y) :
    linePath ℓ (c • g) v = c • linePath ℓ g v := by
  refine Eq.trans ?_ (PathSpace.ofFun_smul c (continuous_segment hg v))
  exact congrArg PathSpace.ofFun (funext fun s => smul_comm ℓ c (g (v.1 + ℓ * s, v.2)))

/-- The paths of a periodic function are periodic. -/
theorem linePath_add {t : ℝ} (h : ∀ v, g (v + (t, 0)) = g v) (v : ℝ × Y) :
    linePath ℓ g (v + (t, 0)) = linePath ℓ g v := by
  refine congrArg PathSpace.ofFun (funext fun s => ?_)
  rw [← h (v.1 + ℓ * s, v.2)]
  exact congrArg (fun w => ℓ • g w) (Prod.ext (add_right_comm _ _ _) rfl)

/-- **The transport along the path.** -/
theorem turn_linePath (hg : Continuous g) {v : ℝ × Y} (hre : ∀ s, (g (v.1 + s, v.2)).re = 0) :
    (linePath ℓ g v).turn = PropertyP.transport (fun s => g (v.1 + s, v.2)) ℓ := by
  have h1 : PropertyP.IsImaginaryPath fun s => g (v.1 + s, v.2) := ⟨by fun_prop, hre⟩
  have h2 : PropertyP.IsImaginaryPath fun s => ℓ • g (v.1 + ℓ * s, v.2) :=
    ⟨continuous_segment hg v, fun s => by rw [Quaternion.re_smul, hre, smul_zero]⟩
  have h3 := h2.transportMap_apply (β := (linePath ℓ g v).toMap) (fun s => by
    rw [linePath, PathSpace.ofFun_eq (continuous_segment hg v)]
    rfl) 1
  exact h3.trans ((PathSpace.transport_comp_mul h1 ℓ 1).trans (by rw [mul_one]))

variable [NormedSpace ℝ Y]

private theorem contDiff_segment (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z : (ℝ × Y) × ℝ => ℓ • g (z.1.1 + ℓ * z.2, z.1.2) := by fun_prop

theorem contDiff_linePath (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (linePath ℓ g) :=
  PathSpace.contDiff_ofFun (contDiff_segment hg)

/-- **The derivatives of the paths** are bounded by integrals of the derivatives. -/
theorem enorm_iteratedFDeriv_linePath_le (hℓ : 0 < ℓ) (hg : ContDiff ℝ ∞ g) (m : ℕ) (v : ℝ × Y) :
    ‖iteratedFDeriv ℝ m (linePath ℓ g) v‖ₑ ≤
      ∫⁻ s in Icc 0 ℓ, ‖iteratedFDeriv ℝ m g (v.1 + s, v.2)‖ₑ := by
  refine (PathSpace.enorm_iteratedFDeriv_ofFun_le (contDiff_segment hg) m v).trans_eq ?_
  have h1 (s : ℝ) : ‖iteratedFDeriv ℝ m (fun v : ℝ × Y => ℓ • g (v.1 + ℓ * s, v.2)) v‖ₑ =
      ENNReal.ofReal ℓ * ‖iteratedFDeriv ℝ m g (v.1 + ℓ * s, v.2)‖ₑ := by
    have h2 : (fun v : ℝ × Y => ℓ • g (v.1 + ℓ * s, v.2)) =
        fun v => ℓ • (fun v => g (v + (ℓ * s, 0))) v := by
      funext v
      exact congrArg (fun w => ℓ • g w) (Prod.ext rfl (add_zero _).symm)
    have h3 : ContDiff ℝ ∞ fun v => g (v + (ℓ * s, 0)) := hg.comp (contDiff_id.add contDiff_const)
    rw [h2, iteratedFDeriv_const_smul_apply' (h3.of_le (mod_cast le_top)).contDiffAt, enorm_smul,
      iteratedFDeriv_comp_add_right, Real.enorm_of_nonneg hℓ.le,
      show v + (ℓ * s, 0) = (v.1 + ℓ * s, v.2) from Prod.ext rfl (add_zero _)]
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_mul_le (fun s => ‖iteratedFDeriv ℝ m g (v.1 + s, v.2)‖ₑ) hℓ, ← mul_assoc,
    ← ENNReal.ofReal_mul hℓ.le, mul_inv_cancel₀ hℓ.ne', ENNReal.ofReal_one, one_mul]

end FurtherProofs.InstantonKnot
