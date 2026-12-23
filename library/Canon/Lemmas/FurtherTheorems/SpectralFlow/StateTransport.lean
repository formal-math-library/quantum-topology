/-
The spectral flow of a weight carries the limit states of a gapped interval along.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.ClampedPropagator
import Canon.Lemmas.FurtherTheorems.SpectralFlow.IntervalStates
import Canon.Lemmas.FurtherTheorems.SpectralFlow.QuasiLocalFlow
import Canon.Lemmas.Quantum.Lattice.FilterTransform
import Canon.Lemmas.Quantum.Lattice.FlowConvergence

/-!
# Transport of the limit states by the spectral flow of a weight

* `FurtherTheorems.SpectralFlow.limitStates_eq_image`: the limits of states with energy in a gapped
  interval at one parameter are those at `0`, composed with the limit of the spectral flows.
-/

open Set Filter MeasureTheory Quantum.Lattice Quantum.SpectralFlow
open LatticeDynamics hiding volumeHamiltonian
open scoped CStarAlgebra Topology

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ℝ → ∀ X : Finset V, VolumeOp d X}

/-- The generator of a continuous self-adjoint path is continuous. -/
theorem continuousOn_generator {B : Type*} [CStarAlgebra B] {H H' : ℝ → B}
    (hH : ContinuousOn H (Icc 0 1)) (hsa : ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H r))
    (hH' : ContinuousOn H' (Icc 0 1)) {W : ℝ → ℝ} (hW : Integrable W) :
    ContinuousOn (fun r => generator W (H r) (H' r)) (Icc 0 1) := by
  simp only [generator_eq_smearedEvolution]
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_smearedEvolution hW hH.domRestrict
    (fun r => hsa r r.2) hH'.domRestrict)

/-- The derivative of the Hamiltonian of a volume along a path. -/
theorem hasDerivWithinAt_volumeHamiltonian (hd : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1))
    (Λ : Finset V) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => volumeHamiltonian (Φ r) Λ)
      (volumeHamiltonian (derivInteraction Φ r) Λ) (Icc 0 1) r := by
  simp only [volumeHamiltonian, ← includeHom_apply]
  exact HasDerivWithinAt.fun_sum fun X _ => hasDerivWithinAt_map hd _ _ hr

/-- The Hamiltonian of a volume is continuous along a continuous path. -/
theorem continuousOn_volumeHamiltonian (hc : ∀ X, ContinuousOn (fun s => Φ s X) (Icc 0 1))
    (Λ : Finset V) : ContinuousOn (fun r => volumeHamiltonian (Φ r) Λ) (Icc 0 1) := by
  simp only [volumeHamiltonian, ← includeHom_apply]
  exact continuousOn_finsetSum _ fun X _ => (map_continuous _).comp_continuousOn (hc _)

/-- **Transport of the limit states.** -/
theorem limitStates_eq_image (hι : IsQuasiLocalAlgebra d ι)
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hd : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) {Λ : ℕ → Finset V} {l u : ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 1)) (hu : ContinuousOn u (Icc 0 1)) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
      (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n)) ∩ Icc (l s) (u s)).Nonempty ∧
      ∀ e ∈ spectrum ℝ (volumeHamiltonian (Φ s) (Λ n)),
        e ∈ Icc (l s) (u s) ∨ e ≤ l s - γ ∨ u s + γ ≤ e)
    {w : ℝ → ℝ} (hw : IsWeight γ w) (hfw : Integrable (Quantum.SpectralFlow.filter w)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {α : A ≃⋆ₐ[ℂ] A}
    (hα : ∀ a, Tendsto (fun n => flow (Quantum.SpectralFlow.filter w)
      (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) 0 s a) atTop (𝓝 (α a))) :
    limitStates hι (Φ s) Λ (fun _ => Icc (l s) (u s)) =
      (fun ω : A →ₗ[ℂ] ℂ => ω ∘ₗ α.toAlgEquiv.toLinearMap) ''
        limitStates hι (Φ 0) Λ (fun _ => Icc (l 0) (u 0)) := by
  set W : ℝ → ℝ := -Quantum.SpectralFlow.filter w with hW
  have hWi : Integrable W := hfw.neg
  set H' : ∀ n, ℝ → VolumeOp d (Λ n) := fun n r => volumeHamiltonian (derivInteraction Φ r) (Λ n)
  have hH : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (volumeHamiltonian (Φ r) (Λ n)) :=
    fun n r hr => isSelfAdjoint_volumeHamiltonian _ (hsa r hr)
  have hH' : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H' n r) := fun n r hr =>
    isSelfAdjoint_volumeHamiltonian _ (isSelfAdjoint_derivInteraction hsa hd hr)
  have hder : ∀ n, ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => volumeHamiltonian (Φ r) (Λ n)) (H' n r) (Icc 0 1) r :=
    fun n r hr => hasDerivWithinAt_volumeHamiltonian hd (Λ n) hr
  choose U hU using fun n => exists_isPropagator_extend (continuousOn_generator
      (continuousOn_volumeHamiltonian (fun X => (hd X).continuousOn) (Λ n)) (hH n)
      (continuousOn_volumeHamiltonian (continuousOn_derivInteraction hd) (Λ n)) hWi) fun r hr => by
    rw [generator_eq_smearedEvolution]
    exact isSelfAdjoint_smearedEvolution W (hH n r hr) (hH' n r hr)
  have hU0 := fun n => (hU n).2.2.2.2.2.1 0 (left_mem_Icc.2 zero_le_one)
  have hlu : ∀ r ∈ Icc (0 : ℝ) 1, l r ≤ u r := fun r hr =>
    let ⟨_, _, he⟩ := (hgap 0 r hr).1
    he.1.trans he.2
  refine (bijOn_limitStates_Icc hι hγ hWi (fun ω hω => ?_) hH hH' hder (fun _ => hl) (fun _ => hu)
    (fun n => hlu) (fun n r hr => ?_) (fun n r hr => ?_) hU0 hs α fun a => ?_).image_eq.symm
  · refine hw.integral_neg_filter_mul_exp hfw hω ?_
    rintro rfl
    rw [abs_zero] at hω
    exact (hω.trans_lt' hγ).false
  · refine disjoint_left.2 fun e he h => ?_
    rcases (hgap n r hr).2 e he with h' | h' | h'
    · exact (h'.1.trans_lt h.2).false
    · exact (h'.trans_lt h.1).false
    · linarith [h.2, hlu r hr]
  · refine disjoint_left.2 fun e he h => ?_
    rcases (hgap n r hr).2 e he with h' | h' | h'
    · exact (h'.2.trans_lt h.1).false
    · linarith [h.1, hlu r hr]
    · exact (h'.trans_lt h.2).false
  · refine (hα a).congr fun n => ?_
    rw [← neg_neg (Quantum.SpectralFlow.filter w)]
    refine flow_neg_eq_conj ((hU0 n).map (ι (Λ n))) (fun r hr => ?_) hs a
    have h : HasDerivWithinAt (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n)))
        (ι (Λ n) (H' n r)) (Icc 0 1) r :=
      (({ (ι (Λ n)).toAlgHom.toLinearMap.restrictScalars ℝ with cont := map_continuous (ι (Λ n)) } :
        VolumeOp d (Λ n) →L[ℝ] A).hasFDerivAt).comp_hasDerivWithinAt r (hder n r hr)
    rw [h.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr), generator_eq_smearedEvolution,
      generator_eq_smearedEvolution, map_smearedEvolution _ hWi (hH n r hr)]

end FurtherTheorems.SpectralFlow
