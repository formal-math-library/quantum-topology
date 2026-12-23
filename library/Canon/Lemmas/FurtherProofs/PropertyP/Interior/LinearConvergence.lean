/-
Solutions of linear equations of Dirac type which converge in the mean converge uniformly.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame

/-!
# Convergence of solutions of linear equations

On an open set let `u n` be solutions of linear equations of Dirac type whose coefficients of order
zero converge uniformly on compact sets.  If `u n` tends in the mean to a solution `l` of the
limiting equation, then it does so uniformly on compact sets.

## Main result

* `FurtherProofs.PropertyP.IsDiracSymbol.eventually_norm_sub_le`.
-/

open MeasureTheory Filter Topology Set Manifold
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {O K : Set M} {D : Type*} {𝓕 : Filter D}

/-- **Solutions of linear equations which converge in the mean** converge uniformly on compact
sets. -/
theorem IsDiracSymbol.eventually_norm_sub_le (hγ : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O) {B : M → V →L[ℝ] W} (hB : ContinuousOn B O)
    {l : M → V} (hl : ContMDiffOn I 𝓘(ℝ, V) 1 l O)
    (hl0 : ∀ x ∈ O, ∑ i, γ i (frameDeriv e i l x) + B x (l x) = 0) {b : D → M → V →L[ℝ] W}
    (hb : ∀ K, IsCompact K → K ⊆ O → ∀ ε > 0, ∀ᶠ n in 𝓕, ∀ x ∈ K, ‖b n x - B x‖ ≤ ε)
    {u : D → M → V} (hu : ∀ᶠ n in 𝓕, ContMDiffOn I 𝓘(ℝ, V) 1 (u n) O ∧
      ∀ x ∈ O, ∑ i, γ i (frameDeriv e i (u n) x) + b n x (u n x) = 0) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ⊤) (h : Tendsto (fun n => eLpNorm (u n - l) p ((frameVolume e).restrict O)) 𝓕 (𝓝 0))
    (hK : IsCompact K) (hKO : K ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓕, ∀ x ∈ K, ‖u n x - l x‖ ≤ ε := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨Q, hQ, hKQ, hQO⟩ := exists_compact_between hK hO hKO
  obtain ⟨C₁, hC₁⟩ := hQ.exists_bound_of_continuousOn (hB.mono hQO)
  obtain ⟨C₂, hC₂⟩ := hQ.exists_bound_of_continuousOn (hl.continuousOn.mono hQO)
  obtain ⟨C, hC⟩ := hγ.exists_enorm_le_eLpNorm he hK isOpen_interior hKQ
    (B := |C₁| + 1) (by positivity) hp1 hp
  set δ : ℝ≥0 := ε.toNNReal / (2 * (C + 1)) with hδ
  have hε' : 0 < ε.toNNReal := Real.toNNReal_pos.2 hε
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hu, hb Q hQ hQO (min 1 (δ / (|C₂| + 1))) (by positivity),
    h.eventually_le_const (ENNReal.coe_pos.2 hδ0)] with n h1 h2 h3 x hx
  have hQO' := interior_subset.trans hQO
  have h4 := hC (u n - l) ((h1.1.sub hl).mono hQO') δ (fun y hy => ?_) x hx
  · have h5 : ‖(u n - l) x‖ₑ ≤ ε.toNNReal := by
      refine h4.trans ((mul_le_mul_right (add_le_add le_rfl ((eLpNorm_mono_measure _
        (Measure.restrict_mono hQO' le_rfl)).trans h3)) _).trans ?_)
      rw [← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← two_mul]
      calc C * (2 * δ) ≤ 2 * (C + 1) * δ := by
            rw [mul_left_comm, mul_assoc]
            gcongr
            exact le_self_add
        _ = ε.toNNReal := mul_div_cancel₀ _ (by positivity)
    rw [enorm_eq_nnnorm, ENNReal.coe_le_coe] at h5
    exact (Real.le_toNNReal_iff_coe_le hε.le).1 h5
  · have hyQ := interior_subset hy
    have hyO := hQO hyQ
    have hd : ∀ i, frameDeriv e i (u n - l) y = frameDeriv e i (u n) y - frameDeriv e i l y :=
      fun i => DFunLike.congr_fun (mfderiv_sub
        ((h1.1.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt one_ne_zero)
        ((hl.contMDiffAt (hO.mem_nhds hyO)).mdifferentiableAt one_ne_zero)) (e i y)
    have h5 : ∑ i, γ i (frameDeriv e i (u n - l) y) =
        -(b n y ((u n - l) y) + (b n y - B y) (l y)) := by
      simp only [hd, map_sub, Finset.sum_sub_distrib, Pi.sub_apply, sub_apply]
      rw [eq_neg_of_add_eq_zero_left (h1.2 y hyO), eq_neg_of_add_eq_zero_left (hl0 y hyO)]
      abel
    have h6 := h2 y hyQ
    have h7 : ‖b n y‖ ≤ |C₁| + 1 := by
      have h8 := norm_le_insert' (b n y) (B y)
      linarith [hC₁ y hyQ, le_abs_self C₁, min_le_left 1 (δ / (|C₂| + 1))]
    have h8 : ‖(b n y - B y) (l y)‖ ≤ δ := by
      refine ((b n y - B y).le_of_opNorm_le (h6.trans (min_le_right _ _)) (l y)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      gcongr
      linarith [hC₂ y hyQ, le_abs_self C₂]
    rw [h5, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add ((b n y).le_of_opNorm_le h7 _) h8)

end FurtherProofs.PropertyP
