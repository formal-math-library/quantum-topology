/-
Pairs whose gradient tends to zero subconverge to a solution modulo gauge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.OrbitEstimate
import Canon.Lemmas.SeibergWitten.Compactness.SmoothCoulomb
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.UniformBound

/-!
# Pairs whose gradient tends to zero

The gradient of the Chern-Simons-Dirac functional, perturbed by an exact form, satisfies the
condition of Palais and Smale modulo gauge: pairs whose gradient tends to zero in `L²` have gauge
transforms with co-closed one-form which subconverge in `L²_1` to a smooth pair, and the gradient
vanishes at the limit.

## Main result

* `FurtherProofs.MonopoleKnot.exists_subseq_gaugeField_tendsto`.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold MeasureTheory SeibergWitten Filter
open MonopoleFloer (IsSmoothField gradient gaugeGroup gaugeField fieldNorm)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {ξ : Y → Fin 3 → ℝ}

/-- The pair with the spinor doubled of a gauge transform, for the conjugate of `γ`. -/
theorem doubledPair_gaugeField {γ : Y → ℂ} (hγ : γ ∈ gaugeGroup Y) (x : MonopoleFloer.Field Y)
    (y : Y) : doubledPair (gaugeField he u (fun z => (γ z)⁻¹) x) y =
      (spinorSMul (direction he u y) (γ y)⁻¹ (doubledPair x y).1,
        fun i => (doubledPair x y).2 i + 2 * ((γ y)⁻¹ * frameDeriv e i γ y).im) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [doubledPair, gaugeField, spinorSMul_smul]
  · have h1 : frameDeriv e k (fun z => (γ z)⁻¹) y = conj (frameDeriv e k γ y) := by
      simp only [inv_eq_conj hγ]
      exact frameDeriv_clm_apply e k (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (hγ.1.mdifferentiableAt (by simp))
    simp only [doubledPair, gaugeField, h1]
    rw [← Complex.conj_conj ((γ y)⁻¹)⁻¹, ← map_mul, Complex.conj_im, inv_inv,
      ← inv_eq_conj hγ]
    ring

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]

/-- **Pairs whose gradient tends to zero** subconverge modulo gauge to a pair where the gradient
vanishes. -/
theorem exists_subseq_gaugeField_tendsto
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    {x : ℕ → MonopoleFloer.Field Y} (hx : ∀ n, IsSmoothField (x n))
    (h : Tendsto (fun n => fieldNorm e 0 (gradient he u (exactPerturbation he ξ) (x n))) atTop
      (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → Y → ℂ) (x₀ : MonopoleFloer.Field Y) (hx₀ : IsSmoothField x₀)
      (hy : ∀ n, IsSmoothField (gaugeField he u (g n) (x (φ n)))), StrictMono φ ∧
      (∀ n, g n ∈ gaugeGroup Y) ∧ gradient he u (exactPerturbation he ξ) x₀ = 0 ∧
      (∀ n, pairJet he (hy n) - pairJet he hx₀ ∈ coclosedSlice he) ∧
      Tendsto (fun n => pairJet he (hy n)) atTop (𝓝 (pairJet he hx₀)) := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hη := memLp_pi_iff.1 (memLp_exactForm (he := he) hξ)
  obtain ⟨Q, D, -, -, hF⟩ := exists_monopoleMap (by simp) he hu.1 hu.2
  obtain ⟨F, hF0, -, -⟩ := hF _ (memLp_exactForm (he := he) hξ)
  obtain ⟨B, hB⟩ := h.bddAbove_range
  obtain ⟨C, hC⟩ := exists_contMDiff_gauge_norm_le (by simp) hu hη (fun c => (hF0 c).1) (2 * B)
  choose γ v hv hγ hγ1 hγv hco hle using fun n => hC _ (contMDiff_doubledPair (hx n))
    ((norm_value_le (hx n) hn hξ (hF0 _).1).trans (by linarith [hB (mem_range_self n)]))
  have hγg : ∀ n, γ n ∈ gaugeGroup Y := fun n => ⟨hγ n, hγ1 n⟩
  have hy : ∀ n, IsSmoothField (gaugeField he u (fun z => (γ n z)⁻¹) (x n)) := fun n =>
    isSmoothField_gaugeField hn (inv_mem_gaugeGroup (hγg n)) (hx n)
  have hJ : ∀ n, FrameHodge.smoothJet he (hv n) = pairJet he (hy n) := fun n => by
    refine eq_pairJet _ ((FrameHodge.coeFn_smoothJet he (hv n)).mono fun p hp => ?_)
    rw [hp, hγv, doubledPair_gaugeField (hγg n)]
  simp only [hJ] at hco hle
  have hlim : Tendsto (fun n => F (pairJet he (hy n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => norm_value_le (hy n) hn hξ (hF0 _).1) ?_
    simp only [gradient_gaugeField (isTame_exactPerturbation hξ) hu.2 hn
      (inv_mem_gaugeGroup (hγg _)) (hx _), fieldNorm_zero_turnField hu.2
      (inv_mem_gaugeGroup (hγg _))]
    simpa using h.const_mul 2
  obtain ⟨φ, c₀, hφ, hc, hF0c⟩ := exists_subseq_tendsto_of_coclosed (by simp) hu hη
    (fun c => (hF0 c).1) hle hco hlim
  have hc₀ : c₀ ∈ coclosedSlice he :=
    (isClosed_coclosedSlice he).mem_of_tendsto hc (.of_forall fun n => hco (φ n))
  obtain ⟨w, hw, hcw, hw0⟩ := exists_contMDiff_solution_of_isMonopole (by simp) he hu
    (η := frameTwoForm he (exactForm he ξ)) (fun i j => by
      simp only [frameTwoForm_apply]
      exact ContMDiff.sum fun k _ =>
        (contMDiff_pi_space.1 (contMDiff_exactForm hξ) k).mul contMDiff_const)
    ((hF0 c₀).2.2 hF0c) hc₀
  obtain ⟨x₀, hx₀, rfl⟩ := exists_eq_doubledPair hw
  obtain rfl : c₀ = pairJet he hx₀ := eq_pairJet _ (hcw.mono fun p hp => by rw [hp])
  refine ⟨φ, fun n z => (γ (φ n) z)⁻¹, x₀, hx₀, fun n => hy (φ n), hφ,
    fun n => inv_mem_gaugeGroup (hγg _), doubledPair_injective (funext fun p => ?_),
    fun n => sub_mem (hco (φ n)) hc₀, hc⟩
  rw [doubledPair_zero]
  exact neg_eq_zero.1 ((seibergWittenAt_exactForm hx₀ p).symm.trans (hw0 p))

end FurtherProofs.MonopoleKnot
