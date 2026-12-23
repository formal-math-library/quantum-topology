/-
The action of smooth maps to SL(n, ℂ) on connections is the gauge transformation of a Lie group.
-/
import Canon.Gauge.LieGaugeTransform
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge
import Canon.Lemmas.Gauge.LieGaugeTransform

/-!
# The action of gauge transformations with values in `SL(n, ℂ)`

`Gauge.GaugeTransformation.act g A` is the connection `g⁻¹ A g + g⁻¹ dg` of matrices, for a smooth
map `g` to `SL(n, ℂ)`.  It agrees with the gauge transformation `LieGroup.gaugeTransform` of `A` by
`g`, where `g` is regarded as a smooth map to the Lie group of invertible matrices, whose Lie
algebra consists of all matrices.  This holds for all `g` and all connections `A` of `SL(n, ℂ)`.

## Main results

* `Published2.Links.Gauge.gaugeTransform_eq_act`: the two connections agree.
* `Published2.Links.Gauge.exists_contMDiffMap`: every `g` is a smooth map to the Lie group.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A gauge transformation with values in `SL(n, ℂ)` is a smooth map to the Lie group of
invertible matrices. -/
theorem exists_contMDiffMap
    (g : Gauge.GaugeTransformation I M (Gauge.specialLinearMker n)) :
    ∃ γ : C^∞⟮I, M; 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ), (Matrix (Fin n) (Fin n) ℂ)ˣ⟯,
      ∀ x, (γ x : Matrix (Fin n) (Fin n) ℂ) = g x :=
  ⟨⟨fun x ↦ ⟨g x, (g x).adjugate, g.mul_adjugate_self x, g.adjugate_mul_self x⟩,
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val g.smooth'⟩, fun _ ↦ rfl⟩

/-- **The action of gauge transformations.**  For a smooth map `g` to `SL(n, ℂ)` and a connection
`A`, the connection `g⁻¹ A g + g⁻¹ dg` is the gauge transformation of `A` by `g` in the Lie group
of invertible matrices. -/
theorem gaugeTransform_eq_act (g : Gauge.GaugeTransformation I M (Gauge.specialLinearMker n))
    (A : Gauge.Connection I M (Gauge.specialLinearMker n))
    {γ : C^∞⟮I, M; 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ), (Matrix (Fin n) (Fin n) ℂ)ˣ⟯}
    (hγ : ∀ x, (γ x : Matrix (Fin n) (Fin n) ℂ) = g x)
    {A' : ∀ x : M, TangentSpace I x →L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ x v, A' x v = A x ![v]) (x : M) (v : TangentSpace I x) :
    (LieGroup.gaugeTransform 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) I A' γ x v :
      Matrix (Fin n) (Fin n) ℂ) = g.act A x ![v] := by
  have hd : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) γ x :=
    γ.contMDiff.mdifferentiableAt (by simp)
  have hinv : (((γ x)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      (g x).adjugate :=
    (Units.eq_inv_of_mul_eq_one_left (by rw [hγ]; exact g.mul_adjugate_self x)).symm
  have e1 : @id (Matrix (Fin n) (Fin n) ℂ) (mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (fun h : (Matrix (Fin n) (Fin n) ℂ)ˣ ↦ (γ x)⁻¹ * h * γ x) 1
        (A' x v)) = (g x).adjugate * (A x ![v] * g x) := by
    refine (Units.mfderiv_mul_mul_apply (𝕜 := ℝ) (γ x)⁻¹ (γ x) 1 (A' x v)).trans ?_
    rw [hinv, hγ, hA]
    exact mul_assoc (g x).adjugate (A x ![v]) (g x)
  have e2 : @id (Matrix (Fin n) (Fin n) ℂ) (mfderiv 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (fun h : (Matrix (Fin n) (Fin n) ℂ)ˣ ↦ (γ x)⁻¹ * h) (γ x)
        (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) γ x v)) =
      (g x).adjugate * g.differentialForm x ![v] := by
    refine (Units.mfderiv_mul_left_apply (𝕜 := ℝ) (γ x)⁻¹ (γ x) _).trans ?_
    rw [hinv, g.differentialForm_apply]
    refine congrArg (fun r ↦ (g x).adjugate * r) ?_
    refine (Units.mfderiv_val_comp_apply hd v).trans ?_
    rw [show (fun y ↦ (γ y : Matrix (Fin n) (Fin n) ℂ)) = g.toFun from funext hγ]
    rfl
  rw [Gauge.GaugeTransformation.act_apply, mul_add]
  exact congrArg₂ (fun a b : Matrix (Fin n) (Fin n) ℂ ↦ a + b) e1 e2

end Published2.Links.Gauge
