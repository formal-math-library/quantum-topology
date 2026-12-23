import Canon.Bridge.Proofs.Heegaard.Tunnel.KeptBranches
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Morse.Rechart.Strict

/-!
# The index of a linear zero of a pseudo-gradient

A pseudo-gradient increases its function only weakly to second order, which already determines
the index of a linear zero: it is the index of the critical point.

## Main results

* `FurtherProofs.DInvariant.HandleCalculus.index_eq_of_chartHessian`: the index is that of the
  second derivative;
* `FurtherProofs.DInvariant.HandleCalculus.exists_index_eq`: for a Morse function it is the index
  of the critical point. -/

noncomputable section

open Set Filter Function Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.HandleCalculus

open _root_.HandleCalculus

open Rechart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i j : ℕ}

/-- The zeros of a pseudo-gradient are critical points. -/
theorem isCriticalPoint_of_field_eq_zero (hX : IsPseudoGradient f X) (hp : X p = 0) :
    IsCriticalPoint (𝓡 n) f p := by
  by_contra hc
  have := hX.pos p hc
  rw [hp, map_zero] at this
  exact lt_irrefl _ this

/-- A linear zero of a pseudo-gradient has the index of the second derivative of the function. -/
theorem index_eq_of_chartHessian (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hX : IsPseudoGradient f X)
    (hp : IsLinearZero X p i) (hj : j ≤ n)
    {A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ v, chartHessian (𝓡 n) f p v v = 2 * morseForm j (A v)) : i = j := by
  obtain ⟨hi, e, he, hpe, he0, hlin⟩ := hp
  have hc : IsLinearChart X p i e := ⟨he, hpe, he0, hlin⟩
  have hX0 : X p = 0 := IsLinearZero.field_eq_zero ⟨hi, e, he, hpe, he0, hlin⟩
  have hcrit := isCriticalPoint_of_field_eq_zero hX hX0
  have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target := he0 ▸ e.map_source hpe
  have h0 : fderiv ℝ (f ∘ e.symm) 0 = 0 := by
    rw [← he0]
    exact (fderiv_comp_symm_eq_zero_iff he hf hpe).1 hcrit
  obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas he hpe
    (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hcrit
  refine index_eq_of_apply_linField_nonneg (H := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0) hi hj
    (A := T.symm.trans A) (fun v => ?_) fun u => ?_
  · have h1 := hT (T.symm v) (T.symm v)
    rw [T.apply_symm_apply, he0] at h1
    exact h1.symm.trans (hA _)
  · have := le_apply_linField (contDiffAt_comp_symm hf he h0t) h0 (i := i) (c := 0) ?_ u
    · simpa using this
    filter_upwards [e.open_target.eventually_mem h0t] with y hy
    have hd := differential_apply_eq_fderiv hc hf (e.map_target hy)
    rw [e.right_inv hy] at hd
    rw [zero_mul, ← hd]
    by_cases hcy : IsCriticalPoint (𝓡 n) f (e.symm y)
    · rw [hX.eq_zero _ hcy, map_zero]
    · exact (hX.pos _ hcy).le

/-- A linear zero of a pseudo-gradient of a Morse function has the index of the critical
point. -/
theorem exists_index_eq (hf : IsMorseFunction (𝓡 n) f) (hX : IsPseudoGradient f X)
    (hp : IsLinearZero X p i) :
    ∃ (k : ℕ) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)), k ≤ n ∧ i = k ∧
      ∀ v, chartHessian (𝓡 n) f p v v = 2 * morseForm k (A v) := by
  have hcrit := isCriticalPoint_of_field_eq_zero hX hp.field_eq_zero
  obtain ⟨k, a, ha⟩ := exists_isAdaptedChart hf hcrit
  obtain ⟨S, hS⟩ := exists_chartHessian_eq_of_mem_maximalAtlas ha.mem_atlas ha.mem_source
    (hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hcrit
  have hk : ∀ v, chartHessian (𝓡 n) f p v v = 2 * morseForm k (S v) := fun v => by
    rw [hS, ha.map_center, ha.hessian]
  exact ⟨k, S, ha.le, index_eq_of_chartHessian hf.1 hX hp ha.le hk, hk⟩

end FurtherProofs.DInvariant.HandleCalculus

end
