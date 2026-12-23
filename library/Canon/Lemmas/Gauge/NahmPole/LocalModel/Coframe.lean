/-
Orthonormal coframes of charts and the coefficients of the linearisation.
-/
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Matrix.SmoothSqrt

/-!
# Orthonormal coframes in oriented charts

The square root of the Gram matrix is a smooth orthonormal coframe of positive determinant on the
whole of an oriented chart, and the coefficients of the divergence are smooth up to the boundary.

## Main results

* `KapustinWitten.exists_coframe`: the coframe.
* `KapustinWitten.contDiffOn_divCoeff`: the coefficients of the divergence.
-/

open Set
open scoped Manifold ContDiff Bundle Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {o : Manifold.Orientation (𝓡∂ 4) W}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))

/-- An oriented chart has a smooth orthonormal coframe of positive determinant. -/
theorem exists_coframe (hφ : IsOrientedChart o φ) :
    ∃ e : Coord → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ a b, ContDiffOn ℝ ∞ (fun z => e z a b) (domain φ)) ∧
        ∀ z ∈ domain φ, 0 < (e z).det ∧ (e z)ᵀ * e z = gram g φ z := by
  obtain ⟨P, hP, hPG⟩ := Matrix.exists_contMDiffOn_sqrt (I := 𝓘(ℝ, Coord))
    (fun a b => contMDiffOn_iff_contDiffOn.2 (contDiffOn_gram g hφ.1 a b))
    fun z hz => posDef_gram g hφ hz
  refine ⟨P, fun a b => contMDiffOn_iff_contDiffOn.1 (hP a b),
    fun z hz => ⟨(hPG z hz).1.det_pos, ?_⟩⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (hPG z hz).1.isHermitian.eq, (hPG z hz).2]

/-- The coefficients of the divergence are smooth up to the boundary. -/
theorem contDiffOn_divCoeff (hφ : IsOrientedChart o φ) (ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => divCoeff (gram g φ) (domain φ) z ν) (domain φ) := by
  refine ((contDiffOn_sqrt_det g hφ).inv fun z hz =>
    (Real.sqrt_pos.2 (posDef_gram g hφ hz).det_pos).ne').mul (ContDiffOn.sum fun μ _ => ?_)
  exact (((contDiffOn_sqrt_det g hφ).mul (contDiffOn_gram_inv g hφ μ ν)).fderivWithin
    (uniqueDiffOn_domain φ) le_rfl).clm_apply contDiffOn_const

end KapustinWitten

end
