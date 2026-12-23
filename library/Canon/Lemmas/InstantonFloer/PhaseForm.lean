/-
A one-form on the flat torus with one Fourier mode.
-/
import Canon.InstantonFloer.UnitQuaternion
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.Manifold.TorusCoefficients

/-!
# A one-form with one Fourier mode

* `InstantonFloer.Closed.phaseForm u`: the form `(0, cos (2π q₀) u, sin (2π q₀) u)`, with exterior
  derivative `-2π` times itself under the Hodge star of the coordinate frame.
-/

open scoped Manifold ContDiff Quaternion
open Manifold.FlatTorus (proj torusPhase)

noncomputable section

namespace InstantonFloer.Closed

/-- The form `(0, cos (2π q₀) u, sin (2π q₀) u)`. -/
def phaseForm (u : ℍ[ℝ]) : Form (Manifold.FlatTorus 3) :=
  ![0, fun q => Complex.reCLM.smulRight u (torusPhase ![1, 0, 0] q),
    fun q => Complex.imCLM.smulRight u (torusPhase ![1, 0, 0] q)]

/-- The derivatives of the components along the coordinates. -/
theorem deriv_phaseForm (u : ℍ[ℝ]) (a b : Fin 3) (q : Manifold.FlatTorus 3) :
    torusModel.deriv a (phaseForm u b) q =
      if a = 0 then (2 * Real.pi) • (![0, -phaseForm u 2, phaseForm u 1] : Form _) b q else 0 := by
  fin_cases b
  · simp only [phaseForm, Fin.zero_eta, Matrix.cons_val_zero]
    rw [show (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) = fun _ => (0 : ℍ[ℝ]) from rfl,
      torusModel_deriv_const]
    simp
  all_goals
    change Manifold.frameDeriv Manifold.FlatTorus.torusFrame a
      (fun x => (_ : ℂ →L[ℝ] ℍ[ℝ]) (torusPhase ![1, 0, 0] x)) q = _
    rw [Manifold.FlatTorus.frameDeriv_torusFrame_clm_comp _
      ((Manifold.FlatTorus.contDiff_torusPhase _).of_le (by simp)),
      Manifold.FlatTorus.frameDeriv_torusPhase]
    fin_cases a <;> simp [phaseForm, mul_smul, mul_assoc]

/-- The components have imaginary values. -/
theorem re_phaseForm {u : ℍ[ℝ]} (hu : u.re = 0) (a : Fin 3) (q : Manifold.FlatTorus 3) :
    (phaseForm u a q).re = 0 := by
  fin_cases a <;> simp [phaseForm, hu]

/-- The form is smooth. -/
theorem isConnection_phaseForm {u : ℍ[ℝ]} (hu : u.re = 0) : IsConnection (phaseForm u) := by
  refine fun a => ⟨?_, re_phaseForm hu a⟩
  fin_cases a
  · exact contMDiff_const
  all_goals
    exact (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
      ((ContinuousLinearMap.contDiff _).comp (Manifold.FlatTorus.contDiff_torusPhase _))

end InstantonFloer.Closed
