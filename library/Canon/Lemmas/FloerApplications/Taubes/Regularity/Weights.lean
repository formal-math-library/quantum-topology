/-
Heights and sizes at the ends of a holomorphic curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndSpeed

/-!
# Weights at the ends

At a puncture of a holomorphic curve an exponential of the height decays like one of the coordinate
of the end.  A function that is small compared with the curve is small with its derivatives along
the vector field on the surface.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_isBigO_heightWeight`
* `FarFloer.Taubes.IsTransverseFrame.exists_jetSize_le`
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- Exponentials of the height decay at the punctures. -/
theorem IsTransverseFrame.exists_isBigO_heightWeight [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) {δ : ℝ} (hδ : 0 < δ) {p : v.Domain}
    (hp : p ∈ v.punctures) : ∃ δ' > 0,
      heightWeight v δ =O[𝓝[≠] p] fun z => Real.exp (-δ' * |(endCoordinate v p (σ p) z).re|) := by
  obtain ⟨ψ, -, hψ, -⟩ := hv.exists_turns
  obtain ⟨C, m, hC, -⟩ := hψ.exists_isEnd p hp
  obtain ⟨T, c, _, _, hT, -, h⟩ :=
    exists_end_estimates hα hn J.2 hv.isCurve hv.isSurfaceField hp hC
  refine ⟨δ * T, mul_pos hδ hT, .of_bound (Real.exp (δ * c)) (h.mono fun z hz => ?_)⟩
  rw [heightWeight, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, ← Real.exp_add,
    Real.exp_le_exp]
  have h1 := (abs_sub_abs_le_abs_sub (T * (endCoordinate v p (σ p) z).re) (v.map z).1).trans
    ((abs_sub_comm _ _).trans_le hz.1)
  rw [abs_mul, abs_of_pos hT] at h1
  nlinarith

/-- **Small functions** have small derivatives along the vector field. -/
theorem IsTransverseFrame.exists_jetSize_le [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : IsTransverseFrame α J.1 v σ l e X T A) :
    ∃ C : ℝ, ∀ (b : v.Domain → ℝ) (h : v.Domain → ℂ), IsSmallFunction α J.1 v b h →
      ∀ z ∈ immersedPart v, jetSize X h z ≤ C * b z := by
  obtain ⟨ψ, -, hψ, -⟩ := hv.exists_turns
  obtain ⟨K, hK⟩ := exists_metricLength_curveDeriv_le hα hn J.2 hv.isCurve hv.isSurfaceField
    fun p hp => (hψ.exists_isEnd p hp).imp fun _ h => h.imp fun _ h => h.1
  refine ⟨1 + K + K, fun b h hb z hz => ?_⟩
  have h0 : 0 ≤ b z := (norm_nonneg _).trans (hb.norm_le z hz)
  have h1 : metricLength α J.1 (v.map z).2 (curveDeriv v z (I * X z)) =
      metricLength α J.1 (v.map z).2 (curveDeriv v z (X z)) :=
    (congrArg _ (complexStructure_curveDeriv (isStableStructure_of_isContactForm hα J.2)
      (hv.isCurve.2.2.2.2.2.1 z hz.1) (X z)).symm).trans
        (congrArg Real.sqrt (metricForm_complexStructure hα J.2 _ _ _))
  have h2 := mul_le_mul_of_nonneg_left (hK z hz.1) h0
  rw [add_mul, add_mul, one_mul, mul_comm K]
  exact add_le_add (add_le_add (hb.norm_le z hz) ((hb.norm_mfderiv_le z (X z) hz).trans h2))
    ((hb.norm_mfderiv_le z (I * X z) hz).trans (h1 ▸ h2))

end FarFloer.Taubes
