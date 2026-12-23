/-
Transport of limit states with energies in a gapped interval.
-/
import Canon.Lemmas.Quantum.Lattice.LimitGroundState

/-!
# Limit states of a gapped interval of energies

The spectral projection of a closed interval with a gap below it is the difference of two spectral
projections of half-lines with a gap above them, so the spectral flow carries it along, and a limit
of the flows of finite volumes carries the limit states with energy in the interval at one parameter
bijectively onto those at another.

* `FurtherTheorems.SpectralFlow.spectralProjection_eq_cfc`: projections as functional calculus.
* `FurtherTheorems.SpectralFlow.spectralProjection_Icc_eq_sub`: the projection of the interval.
* `FurtherTheorems.SpectralFlow.bijOn_limitStates_Icc`: the transport of the limit states.
-/

open Filter Topology Set MeasureTheory
open Quantum.SpectralFlow Quantum.Lattice LatticeDynamics

namespace FurtherTheorems.SpectralFlow

section Projection

variable {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
  (hH : IsSelfAdjoint H)
include hH

/-- The spectral projection of a set is the functional calculus by its indicator. -/
theorem spectralProjection_eq_cfc (S : Set ℝ) :
    spectralProjection H S = cfc (S.indicator (1 : ℝ → ℝ)) H := by
  have hfin := finite_spectrum_real H
  have hproj : IsStarProjection (cfc (S.indicator (1 : ℝ → ℝ)) H) := by
    refine ⟨?_, cfc_predicate _ _⟩
    rw [IsIdempotentElem, ← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _)]
    exact cfc_congr fun x _ => by by_cases h : x ∈ S <;> simp [h]
  refine ContinuousLinearMap.IsStarProjection.ext isStarProjection_starProjection hproj ?_
  rw [spectralProjection, Submodule.range_starProjection]
  refine le_antisymm (iSup₂_le fun x hx v hv => ⟨v, ?_⟩) ?_
  · rw [ContinuousLinearMap.coe_coe,
      cfc_apply_eigenvector hH _ (Module.End.mem_eigenspace_iff.1 hv), indicator_of_mem hx,
      Pi.one_apply, Complex.ofReal_one, one_smul]
  · rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, cfc_eq_sum_pointProjection hfin, sum_apply]
    refine Submodule.sum_mem _ fun y _ => ?_
    rw [smul_apply]
    by_cases hy : y ∈ S
    · exact Submodule.smul_of_tower_mem _ _ (Submodule.mem_iSup_of_mem y
        (Submodule.mem_iSup_of_mem hy (Module.End.mem_eigenspace_iff.2
          (apply_pointProjection_apply hH y v))))
    · rw [indicator_of_notMem hy, zero_smul]
      exact zero_mem _

/-- The spectral projection of an interval with a gap below it. -/
theorem spectralProjection_Icc_eq_sub {a b γ : ℝ} (hab : a ≤ b) (hγ : 0 < γ)
    (hgap : Disjoint (spectrum ℝ H) (Ioo (a - γ) a)) :
    spectralProjection H (Icc a b) = gapProjection H b - gapProjection H (a - γ) := by
  have hfin := finite_spectrum_real H
  rw [spectralProjection_eq_cfc hH, gapProjection, gapProjection,
    ← cfc_sub _ _ H (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun x hx => ?_
  rcases lt_or_ge x a with h | h
  · have h1 : x ≤ a - γ := le_of_not_gt fun h' => disjoint_left.1 hgap hx ⟨h', h⟩
    rw [indicator_of_notMem fun h' => (h'.1.trans_lt h).false, indicator_of_mem (mem_Iic.2 h1),
      indicator_of_mem (mem_Iic.2 (h.le.trans hab)), sub_self]
  · rw [indicator_of_notMem (s := Iic (a - γ)) fun h' => by
      have := mem_Iic.1 h'; linarith]
    by_cases hb : x ≤ b
    · simp [h, hb]
    · simp [hb]

end Projection

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- **Transport of limit states by the spectral flow.** A limit of the flows of finite-volume paths
with a gap `γ` around the interval `[a, b]` carries the limit states with energy in the interval at
`0` bijectively onto those at `s`. -/
theorem bijOn_limitStates_Icc (hι : IsQuasiLocalAlgebra d ι)
    {Φ : ℝ → ∀ X : Finset V, VolumeOp d X} {Λ : ℕ → Finset V} {W : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hWi : Integrable W) (hWF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω)
    {H' : ∀ n, ℝ → VolumeOp d (Λ n)} {a b : ℕ → ℝ → ℝ}
    (hsa : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (volumeHamiltonian (Φ r) (Λ n)))
    (hsa' : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H' n r))
    (hder : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => volumeHamiltonian (Φ r) (Λ n)) (H' n r) (Icc 0 1) r)
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 1)) (hb : ∀ n, ContinuousOn (b n) (Icc 0 1))
    (hab : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, a n r ≤ b n r)
    (hbelow : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1,
      Disjoint (spectrum ℝ (volumeHamiltonian (Φ r) (Λ n))) (Ioo (a n r - γ) (a n r)))
    (habove : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1,
      Disjoint (spectrum ℝ (volumeHamiltonian (Φ r) (Λ n))) (Ioo (b n r) (b n r + γ)))
    {U : ∀ n, ℝ → VolumeOp d (Λ n)}
    (hU : ∀ n, IsPropagator (fun r => generator W (volumeHamiltonian (Φ r) (Λ n)) (H' n r)) 0 (U n))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (α : A ≃⋆ₐ[ℂ] A)
    (hα : ∀ e, Tendsto (fun n => star (ι (Λ n) (U n s)) * e * ι (Λ n) (U n s)) atTop (𝓝 (α e))) :
    BijOn (fun ω : A →ₗ[ℂ] ℂ => ω ∘ₗ α.toAlgEquiv.toLinearMap)
      (limitStates hι (Φ 0) Λ fun n => Icc (a n 0) (b n 0))
      (limitStates hι (Φ s) Λ fun n => Icc (a n s) (b n s)) := by
  have hUu : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, U n r ∈ unitary (VolumeOp d (Λ n)) :=
    fun n => (hU n).mem_unitary
  refine bijOn_comp_limitStates hι (fun _ => rfl) (fun _ => rfl) (u := fun n => ι (Λ n) (U n s))
    (fun n => Unitary.map_mem _ (hUu n s hs)) (fun n => ?_) α hα
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hkey : ∀ μ : ℝ → ℝ, ContinuousOn μ (Icc 0 1) → (∀ r ∈ Icc (0 : ℝ) 1,
      Disjoint (spectrum ℝ (volumeHamiltonian (Φ r) (Λ n))) (Ioo (μ r) (μ r + γ))) →
      gapProjection (volumeHamiltonian (Φ s) (Λ n)) (μ s) * U n s =
        U n s * gapProjection (volumeHamiltonian (Φ 0) (Λ n)) (μ 0) := fun μ hμ hgap => by
    have h := spectralFlow_conj_gapProjection hWi hγ
      (fun ω hω => by
        rw [← hWF ω hω]
        refine integral_congr_ae (.of_forall fun t => ?_)
        dsimp only
        push_cast
        ring_nf)
      (hsa n) (hsa' n) (fun r _ => finite_spectrum_real _)
      (fun r hr => disjoint_iff_inter_eq_empty.1 (hgap r hr)) hμ (hder n) (hUu n)
      (fun r hr => ((hU n).hasDerivWithinAt r hr).congr_deriv (by
        simp only [generatorField, generator_eq_smearedEvolution, neg_smul])) h0 hs
    rwa [(hU n).apply_self, star_one, mul_one] at h
  have hlow := hkey (fun r => a n r - γ) ((ha n).sub continuousOn_const) fun r hr => by
    rw [sub_add_cancel]
    exact hbelow n r hr
  rw [← map_mul, ← map_mul,
    spectralProjection_Icc_eq_sub (hsa n s hs) (hab n s hs) hγ (hbelow n s hs),
    spectralProjection_Icc_eq_sub (hsa n 0 h0) (hab n 0 h0) hγ (hbelow n 0 h0), sub_mul, mul_sub,
    hkey (b n) (hb n) (habove n), hlow]

end FurtherTheorems.SpectralFlow
