/-
Transports along smooth families of paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SmoothPaths

/-!
# Transports along smooth families of paths

The transport along a path of imaginary quaternions is smooth in the time and in the parameters of
the path.

## Main result

* `FurtherProofs.InstantonKnot.PathSpace.contDiff_transport`.
-/

open scoped ContDiff Quaternion unitInterval

noncomputable section

namespace FurtherProofs.InstantonKnot.PathSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : ℝ × Y → ℍ[ℝ]}

/-- A transport over an interval is one over the unit interval. -/
theorem transport_eq_ofFun (hb : Continuous b) (h0 : ∀ z, (b z).re = 0) (z : ℝ × Y) :
    PropertyP.transport (fun s => b (s, z.2)) z.1 =
      transport (ofFun fun s => z.1 • b (z.1 * s, z.2)) 1 := by
  have h3 : Continuous fun s => z.1 • b (z.1 * s, z.2) :=
    (hb.comp (f := fun s => (z.1 * s, z.2)) (by fun_prop)).const_smul z.1
  have h4 : PropertyP.IsImaginaryPath fun s => b (s, z.2) :=
    ⟨hb.comp (Continuous.prodMk_left z.2), fun s => h0 _⟩
  have h5 : PropertyP.IsImaginaryPath fun s => z.1 • b (z.1 * s, z.2) :=
    ⟨h3, fun s => by rw [Quaternion.re_smul, h0, smul_zero]⟩
  refine Eq.symm ((h5.transportMap_apply
    (β := (ofFun fun s => z.1 • b (z.1 * s, z.2)).toMap) (fun s => ?_) 1).trans
      ((transport_comp_mul h4 z.1 1).trans (by rw [mul_one])))
  rw [ofFun_eq h3]
  rfl

/-- The paths over the unit interval are a smooth family. -/
theorem contDiff_smul_comp_mul (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun z : (ℝ × Y) × ℝ => z.1.1 • b (z.1.1 * z.2, z.1.2) :=
  (contDiff_fst.comp contDiff_fst).smul
    (hb.comp (f := fun z : (ℝ × Y) × ℝ => (z.1.1 * z.2, z.1.2)) (by fun_prop))

/-- **The transport along a smooth family of paths is smooth.** -/
theorem contDiff_transport (hb : ContDiff ℝ ∞ b) (h0 : ∀ z, (b z).re = 0) :
    ContDiff ℝ ∞ fun z : ℝ × Y => PropertyP.transport (fun s => b (s, z.2)) z.1 := by
  have h2 : ContDiff ℝ ∞ transport :=
    contDiff_infty.2 fun n => (hasBoundedDerivs_transport n).contDiff
  exact (congrArg (ContDiff ℝ ∞) (funext fun z => (transport_eq_ofFun hb.continuous h0 z).symm)).mp
    (((ContinuousMap.evalCLM ℝ (1 : I) : C(I, ℍ[ℝ]) →L[ℝ] ℍ[ℝ]).contDiff.comp h2).comp
      (contDiff_ofFun (contDiff_smul_comp_mul hb)))

end FurtherProofs.InstantonKnot.PathSpace
