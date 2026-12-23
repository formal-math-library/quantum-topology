/-
The remainder of the Weitzenböck formula of the frame model is the scalar curvature.
-/
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ScalarCurvature.Basic

/-!
# The Weitzenböck formula with the scalar curvature

In the frame model the remainder of the integrated square of the Dirac operator is a quarter of
the scalar curvature times the square of the norm of the spinor: the terms of first order cancel
because the Levi-Civita connection has no torsion, and of the curvature only the trace enters.

## Main definitions and results

* `SeibergWitten.sum_inner_spinorRemainder`: the remainder.
* `SeibergWitten.integral_weitzenbock`: the formula on a closed three-manifold.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

/-- The terms of first order of the remainder cancel for the spin connection of a frame with the
structure constants `c`. -/
theorem sum_squareRemainder_first_order {c : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hc : ∀ i j k, c i j k = -c j i k) {Γ : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hΓ : ∀ i j k, Γ i j k = (c i j k - c j k i + c k i j) / 2) {S : Fin 3 → ℍ[ℝ]}
    (hS : ∀ i, S i = ⟨0, Γ i 1 2, Γ i 2 0, Γ i 0 1⟩) {δ : Fin 3 → ℝ}
    (hδ : ∀ i, δ i = ∑ j, c j i j) (f : ℍ[ℝ]) (W : Fin 3 → ℍ[ℝ]) :
    ∑ k : Fin 3, (cliffordCLM k f (∑ m, c (k + 1) (k + 2) m • W m)
        + (1 / 2) * (cliffordCLM k (S (k + 2) * f) (W (k + 1))
            + cliffordCLM k f (S (k + 2) * W (k + 1))
            - cliffordCLM k (S (k + 1) * f) (W (k + 2))
            - cliffordCLM k f (S (k + 1) * W (k + 2)))
        + (δ (k + 1) * cliffordCLM k f (W (k + 2))
            - δ (k + 2) * cliffordCLM k f (W (k + 1)))) = 0 := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have d : ∀ i k, c i i k = 0 := fun i k => self_eq_neg.1 (hc i i k)
  have h0 : ∀ i, (S i).re = 0 := fun i => by rw [hS]
  have h1 : ∀ i, (S i).imI = Γ i 1 2 := fun i => by rw [hS]
  have h2 : ∀ i, (S i).imJ = Γ i 2 0 := fun i => by rw [hS]
  have h3 : ∀ i, (S i).imK = Γ i 0 1 := fun i => by rw [hS]
  simp only [Fin.sum_univ_three, zero_add, e11, e12, e21, e22, cliffordCLM_apply,
    Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, imQ_re,
    imQ_imI, imQ_imJ, imQ_imK, h0, h1, h2, h3, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, hδ, hΓ, d, Fin.sum_univ_three, smul_eq_mul, hc 1 0,
    hc 2 1, hc 0 2]
  simp
  ring

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The curvature of the spin connection is smooth. -/
theorem contMDiff_spinCurvature (he : IsLocalFrameOn I E ∞ e univ) (k : Fin 3) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (spinCurvature he k) := by
  have hS : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (spinCoeff he i) := fun i => contMDiff_spinCoeff i
  have hd : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i (spinCoeff he j)) := fun i j =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hS j)
  have hm : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => spinCoeff he i x * spinCoeff he j x :=
    fun i j => contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hS i) (hS j)
  have hc : ∀ (c : ℝ) {f : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => c • f x := fun c _ hf =>
    (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf
  exact (hc _ (((hd _ _).sub (hd _ _)).sub (ContMDiff.sum fun m _ =>
    (contMDiff_structureFunction he (k + 1) (k + 2) m).smul (hS m)))).add
      (hc _ ((hm _ _).sub (hm _ _)))

/-- The scalar curvature is smooth. -/
theorem contMDiff_quarterScalar (he : IsLocalFrameOn I E ∞ e univ) :
    ContMDiff I 𝓘(ℝ) ∞ (quarterScalar he) :=
  (ContMDiff.sum fun k _ => (innerSL ℝ (imQ (Pi.single k 1))).contMDiff.comp
    (contMDiff_spinCurvature he k)).neg

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- **The remainder of the Weitzenböck formula** is a quarter of the scalar curvature times the
square of the norm of the spinor. -/
theorem sum_inner_spinorRemainder (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (x : M) (ψ : ℍ[ℝ]) (V : Fin 3 → ℍ[ℝ]) :
    ∑ k, ⟪ψ, spinorRemainder he u k x (ψ, V)⟫ = quarterScalar he x * ‖ψ‖ ^ 2 := by
  have h1 := sum_squareRemainder_first_order (c := fun i j m => structureFunction he i j m x)
    (fun i j k => structureFunction_swap he i j k x)
    (Γ := fun i j k => frameLeviCivitaCoeff he i j k x) (fun i j k => rfl)
    (S := fun i => spinCoeff he i x) (fun i => rfl) (δ := fun i => frameDivergence he i x)
    (fun i => rfl) ψ V
  have h2 : ∀ k, cliffordCLM k ψ (spinCurvature he k x * ψ) =
      -⟪imQ (Pi.single k 1), spinCurvature he k x⟫ * ‖ψ‖ ^ 2 := fun k => by
    rw [cliffordCLM_apply, ← mul_assoc, inner_mul_self_left]
    congr 1
    simp only [Quaternion.inner_def]
    fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  simp only [spinorRemainder, baseRemainder_eq_zero hdir hn, map_zero,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero,
    inner_squareRemainder]
  rw [quarterScalar, ← Finset.sum_neg_distrib, Finset.sum_mul,
    ← Finset.sum_congr rfl fun k _ => h2 k, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [spinCurvature]
    exact sub_eq_iff_eq_add.2 (add_right_comm _ _ _)

end Fields

end SeibergWitten

end
