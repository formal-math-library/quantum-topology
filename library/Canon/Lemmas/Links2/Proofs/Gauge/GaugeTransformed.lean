/-
Gauge transforms of matrix-valued one-forms on three-space.
-/
import Canon.Gauge.LieGaugeTransform
import Canon.Lemmas.Gauge.LieGaugeTransform
import Canon.Lemmas.Links2.Proofs.Gauge.GaugeTransformation
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Gauge

/-!
# Gauge transforms of matrix-valued one-forms on three-space

For a function `g` and a one-form `a` on three-space with values in the complex matrices,
`Canon.gaugeTransformed g a` is the one-form `gᴴ a g + gᴴ dg`.  If `g` is smooth with invertible
values, it is a smooth function with values in the Lie group of invertible matrices, whose Lie
algebra consists of all matrices, and `LieGroup.gaugeTransform` is `g⁻¹ a g + g⁻¹ dg`.  The two
formulas agree for all `a` exactly when the values of `g` are unitary.

## Main results

* `Published2.Links.Gauge.gaugeTransform_eq_gaugeTransformed_iff`: the two one-forms agree exactly
  for functions with unitary values.
* `Published2.Links.Gauge.exists_gaugeTransform_eq_gaugeTransformed`: every smooth function with
  unitary values is one with values in the Lie group.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

variable {n : ℕ}

/-- In the Lie group of invertible matrices the gauge transformation by `g` is
`g⁻¹ a g + g⁻¹ dg`. -/
theorem gaugeTransform_units
    (γ : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ;
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ), (Matrix (Fin n) (Fin n) ℂ)ˣ⟯)
    (a : ∀ t : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) t →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (t v : Fin 3 → ℝ) :
    (LieGroup.gaugeTransform 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, Fin 3 → ℝ) a γ t v :
      Matrix (Fin n) (Fin n) ℂ) =
        (γ t)⁻¹.val * a t v * (γ t).val +
          (γ t)⁻¹.val * Canon.matrixDeriv (fun t => (γ t).val) t v := by
  have hd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) γ t :=
    γ.contMDiff.mdifferentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun t => (γ t : Matrix (Fin n) (Fin n) ℂ)) t :=
    mdifferentiableAt_iff_differentiableAt.1
      ((Units.hasMFDerivAt_val (𝕜 := ℝ) (γ t)).mdifferentiableAt.comp t hd)
  have e1 : @id (Matrix (Fin n) (Fin n) ℂ) (mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (fun h : (Matrix (Fin n) (Fin n) ℂ)ˣ => (γ t)⁻¹ * h * γ t) 1
        (a t v)) = (γ t)⁻¹.val * a t v * (γ t).val :=
    Units.mfderiv_mul_mul_apply (𝕜 := ℝ) (γ t)⁻¹ (γ t) 1 (a t v)
  have e2 : @id (Matrix (Fin n) (Fin n) ℂ) (mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (fun h : (Matrix (Fin n) (Fin n) ℂ)ˣ => (γ t)⁻¹ * h) (γ t)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) γ t v)) =
      (γ t)⁻¹.val * Canon.matrixDeriv (fun t => (γ t).val) t v := by
    refine (Units.mfderiv_mul_left_apply (𝕜 := ℝ) (γ t)⁻¹ (γ t) _).trans ?_
    refine congrArg (fun r => (γ t)⁻¹.val * r) ?_
    refine (Units.mfderiv_val_comp_apply hd v).trans ?_
    rw [mfderiv_eq_fderiv]
    refine Matrix.ext fun i j => ?_
    exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L v) ((entry i j).hasFDerivAt.comp t
      hg.hasFDerivAt).fderiv).symm
  exact congrArg₂ (fun a b : Matrix (Fin n) (Fin n) ℂ => a + b) e1 e2

/-- **Gauge transforms on three-space.**  Let `γ` be a smooth function on three-space with values in
the Lie group of invertible matrices.  The formula of the proofs is the gauge transformation by `γ`,
for every one-form, exactly when the values of `γ` are unitary. -/
theorem gaugeTransform_eq_gaugeTransformed_iff
    (γ : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ;
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ), (Matrix (Fin n) (Fin n) ℂ)ˣ⟯) :
    (∀ (a : ∀ t : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) t →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (t v : Fin 3 → ℝ), (LieGroup.gaugeTransform 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
        𝓘(ℝ, Fin 3 → ℝ) a γ t v : Matrix (Fin n) (Fin n) ℂ) =
          Canon.gaugeTransformed (fun t => γ t) (fun t v => a t v) t v) ↔
      ∀ t, (γ t : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  constructor
  · intro h t
    -- the values of the forms `A dx₀` on the first basis vector
    have key (A : Matrix (Fin n) (Fin n) ℂ) :
        (γ t)⁻¹.val * A * (γ t).val +
            (γ t)⁻¹.val * Canon.matrixDeriv (fun t => (γ t).val) t (Pi.single 0 1) =
          (γ t).valᴴ * A * (γ t).val + Canon.pureGauge (fun t => (γ t).val) t (Pi.single 0 1) := by
      let a : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight A
      have hA : a (Pi.single 0 1) = A := by simp [a]
      have h1 := (gaugeTransform_units γ (fun _ => a) t (Pi.single 0 1)).symm.trans
        (h (fun _ => a) t (Pi.single 0 1))
      rw [← hA]
      exact h1
    have h0 := key 0
    have h1 := key 1
    rw [mul_zero, mul_zero, zero_mul, zero_add, zero_add] at h0
    rw [← h0, add_left_inj, mul_one, mul_one, Units.inv_mul] at h1
    exact Matrix.mem_unitaryGroup_iff'.2 h1.symm
  · intro hu a t v
    have hi : (γ t)⁻¹.val = (γ t : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
      Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.1 (hu t))
    rw [gaugeTransform_units, hi]
    rfl

/-- A smooth function on three-space with values in the unitary matrices is a smooth function with
values in the Lie group of invertible matrices, so that the formula of the proofs is the gauge
transformation by it. -/
theorem exists_gaugeTransform_eq_gaugeTransformed {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hg : ContDiff ℝ ∞ g) (hu : ∀ t, g t ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ γ : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ;
        𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ), (Matrix (Fin n) (Fin n) ℂ)ˣ⟯,
      (∀ t, (γ t : Matrix (Fin n) (Fin n) ℂ) = g t) ∧
      ∀ (a : ∀ t : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) t →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
        (t v : Fin 3 → ℝ), (LieGroup.gaugeTransform 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
          𝓘(ℝ, Fin 3 → ℝ) a γ t v : Matrix (Fin n) (Fin n) ℂ) =
            Canon.gaugeTransformed g (fun t v => a t v) t v := by
  let γ : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ;
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ), (Matrix (Fin n) (Fin n) ℂ)ˣ⟯ :=
    ⟨fun t => ⟨g t, (g t)ᴴ, Matrix.mem_unitaryGroup_iff.1 (hu t),
      Matrix.mem_unitaryGroup_iff'.1 (hu t)⟩,
      ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hg.contMDiff⟩
  exact ⟨γ, fun _ => rfl, (gaugeTransform_eq_gaugeTransformed_iff γ).2 hu⟩

end Published2.Links.Gauge
