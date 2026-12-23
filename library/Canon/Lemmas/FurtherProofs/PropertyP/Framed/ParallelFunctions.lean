/-
Regular critical points have no parallel functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm

/-!
# Parallel functions at regular critical points

The linearised equation at a parallel function is zero.  So there are no parallel functions at the
regular critical points of a perturbation of the Chern-Simons function.

## Main result

* `FurtherProofs.PropertyP.SliceTerm.IsRegular.eq_zero_of_covDeriv_eq_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {S : SliceTerm he q}
  {A : Fin 3 → N → ℍ[ℝ]}

/-- **Parallel functions** at regular critical points are zero. -/
theorem SliceTerm.IsRegular.eq_zero_of_covDeriv_eq_zero (h : S.IsRegular A)
    (hA : IsConnection I q A) {φ : N → ℍ[ℝ]} (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hφ0 : ∀ x, (φ x).re = 0) (hφq : IsTwisted q φ) (hφA : ∀ i x, covDeriv e A φ i x = 0) :
    φ = 0 := by
  have h0 : IsConnection I q (0 : Fin 3 → N → ℍ[ℝ]) :=
    fun _ => ⟨contMDiff_const, fun _ => rfl, fun _ _ => by simp⟩
  have hc : ∀ i x, frameDeriv e i (0 : N → ℍ[ℝ]) x = 0 := fun i x => frameDeriv_fun_const e i 0 x
  refine (h φ 0 hφ hφ0 hφq h0 (fun x => by simp [covDivergence, hc, Ring.lie_def])
    fun i x => ?_).1
  have h1 := S.deriv_smul 0 hA h0
  rw [zero_smul, zero_smul] at h1
  rw [hφA, h1]
  simp [covExtDeriv, extDeriv, hc, Ring.lie_def]

end FurtherProofs.PropertyP
