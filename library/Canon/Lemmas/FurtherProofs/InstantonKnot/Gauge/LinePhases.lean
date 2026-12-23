/-
Automorphisms of the bundle of a line which turn the line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NormalLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform

/-!
# Phases on the bundle of a line

A function with values in the circle turns a complex line.  This gives an automorphism of the bundle
of quaternion algebras of the line.  Its square is the conjugation by a section of norm one.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.isCovered_phase`: the automorphism.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.phase_mem_gaugeGroup`: the section.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.apply_lineTurn_mul_self`: the square.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m n : ℕ} {T : MetricFrame I M n} {P : M → Matrix (Fin m) (Fin m) ℂ}
  {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : M → Circle}

section

variable (h : F.IsLineBy P U)
include h

theorem apply_one (x : M) : U x 1 = 1 := by
  have h1 := h.map_mul x 1 1
  rw [mul_one] at h1
  exact (mul_eq_left₀ (by simp)).1 h1.symm

/-- The square of the automorphism is a conjugation. -/
theorem apply_lineTurn_mul_self (x : M) (p : ℍ[ℝ]) : U x (lineTurn (c x * c x) p) =
    U x (ofPair (c x) 0) * U x p * (U x (ofPair (c x) 0))⁻¹ := by
  have h1 := normSq_circle (c x)
  have h2 : U x (ofPair (c x) 0) * U x (ofPair (conj (c x : ℂ)) 0) = 1 := by
    rw [← h.map_mul, ← h.apply_one x]
    refine congrArg (U x) ?_
    ext <;> simp
    · linear_combination h1
    · ring
  rw [← eq_inv_of_mul_eq_one_right h2, ← h.map_mul, ← h.map_mul]
  refine congrArg (U x) ?_
  ext <;> simp [lineTurn_apply]
  · linear_combination -p.re * h1
  · linear_combination -p.imI * h1
  all_goals ring

variable (hc : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (c x : ℂ))
include hc

private theorem isSmooth_phase : F.IsSmooth fun x => U x (ofPair (c x) 0) := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  have h1 := Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp x hc.contMDiffAt
  have h2 := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x hc.contMDiffAt
  refine (MetricBundle.IsSmoothAt.add (.smul h1 (isSmooth_one.isSmoothAt x))
    (.smul h2 (h.isSmooth_I.isSmoothAt x))).congr_of_eventuallyEq (.of_forall fun y => ?_)
  show U y (ofPair (c y) 0) = (c y : ℂ).re • (1 : ℍ[ℝ]) + (c y : ℂ).im • U y (ofPair Complex.I 0)
  rw [← h.apply_one y, ← map_smul, ← map_smul, ← map_add]
  exact congrArg (U y) (by ext <;> simp)

/-- The phase as a section of norm one. -/
theorem phase_mem_gaugeGroup : (fun x => U x (ofPair (c x) 0)) ∈ F.gaugeGroup := by
  refine ⟨h.isSmooth_phase hc, fun x => (LinearIsometryEquiv.norm_map _ _).trans ?_⟩
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simpa [sq] using normSq_circle (c x)

/-- The line may be turned. -/
theorem trans_lineTurn : F.IsLineBy P fun x => (lineTurn (c x)).trans (U x) := by
  refine ⟨h.exists_projectsOnto, fun x p q => ?_, ?_, fun a => ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply, lineTurn_mul, h.map_mul]
  · simpa only [LinearIsometryEquiv.trans_apply, lineTurn_ofPair, mul_zero] using h.isSmooth_I
  · refine Eq.subst (motive := F.IsSmooth) (funext fun x => ?_)
      (isSmooth_mul (h.isSmooth_phase hc) (h.isSmooth_vector a))
    rw [← h.map_mul]
    exact congrArg (U x) (by ext <;> simp [lineTurn_ofPair])

/-- The automorphism which turns the line. -/
theorem isCovered_phase : F.IsCovered F.toMetricBundle (.refl M) fun x =>
    (U x).symm.trans ((lineTurn (c x)).trans (U x)) := by
  have h1 : ContMDiffOn I I ∞ (OpenPartialHomeomorph.refl M)
    (OpenPartialHomeomorph.refl M).source := contMDiffOn_id
  exact (isCovered (j := .refl M) h (h.trans_lineTurn hc) h1 fun _ _ => rfl :)

end

end FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy
