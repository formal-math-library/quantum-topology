/-
Spectral flow between connections of a closed manifold and the gaps of the Hessian at its ends.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathFlow
import Canon.Lemmas.GaugeAnalysis.ClosedHessianGap

/-!
# The spectral flow with a shift inside the gaps at the ends

A number that shifts the Hessians along a path of connections can be moved without changing the
spectral flow, as long as it meets no eigenvalue at the two ends.  Beside zero both ends have a gap
in the spectrum, so all small positive numbers give one flow.

## Main results

* `FurtherNotions.InstantonFlow.isSpectralFlow_of_eigenCount_uIcc`: a shift moved beside the spectra of
  the ends.
* `FurtherNotions.InstantonFlow.isSpectralFlow_iff_of_lt_abs`: the shifts up to a common gap.
* `FurtherNotions.InstantonFlow.eventually_lt_abs_eigenvalue`: small positive numbers lie in the gaps.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherNotions.InstantonFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- The operators shifted by a continuous function of a parameter, along a path of connections, are
continuous for relative bounds. -/
theorem eventually_norm_shiftedEnd_sub_le_of_continuous {A A' : Form M} {B : ℝ → Form M}
    (hB : IsPath A A' B) {c : ℝ → ℝ} (hc : Continuous c) (p : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 p, ∀ v,
      ‖shiftedEnd P π (c q.1) (hB.2.2.1 q.2) v - shiftedEnd P π (c p.1) (hB.2.2.1 p.2) v‖ ≤
        ε * (‖v‖ + ‖shiftedEnd P π (c p.1) (hB.2.2.1 p.2) v‖) := by
  have hpath := (continuous_snd.tendsto p).eventually (eventually_norm_shiftedEnd_sub_le P π
    (c p.1) hB.2.2.1 (continuous_of_isPath hB) p.2 (half_pos hε))
  have hshift := ((hc.comp continuous_fst).tendsto p).eventually
    (Metric.ball_mem_nhds (c p.1) (half_pos hε))
  filter_upwards [hpath, hshift] with q hq hq' v
  have hsplit : shiftedEnd P π (c q.1) (hB.2.2.1 q.2) v - shiftedEnd P π (c p.1) (hB.2.2.1 p.2) v =
      (shiftedEnd P π (c p.1) (hB.2.2.1 q.2) v - shiftedEnd P π (c p.1) (hB.2.2.1 p.2) v) -
        (c q.1 - c p.1) • v := by
    simp only [shiftedEnd, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_smul]
    abel
  have hsmall : ‖(c q.1 - c p.1) • v‖ ≤
      ε / 2 * (‖v‖ + ‖shiftedEnd P π (c p.1) (hB.2.2.1 p.2) v‖) := by
    rw [norm_smul]
    exact mul_le_mul (mem_ball_iff_norm.1 hq').le (le_add_of_nonneg_right (norm_nonneg _))
      (norm_nonneg _) (half_pos hε).le
  rw [hsplit]
  linarith [norm_sub_le (shiftedEnd P π (c p.1) (hB.2.2.1 q.2) v -
    shiftedEnd P π (c p.1) (hB.2.2.1 p.2) v) ((c q.1 - c p.1) • v), hq v]

/-- **The shift can be moved beside the spectra of the ends**: if no number between `δ` and `δ'` is
an eigenvalue of the Hessian at an end of the path, the flow for `δ` is the flow for `δ'`. -/
theorem isSpectralFlow_of_eigenCount_uIcc {A A' : Form M} {B : ℝ → Form M} (hB : IsPath A A' B)
    {δ δ' : ℝ} (hA : ∀ c ∈ uIcc δ δ', SpectralFlow.eigenCount (shiftedHessian P π c A) {0} = 0)
    (hA' : ∀ c ∈ uIcc δ δ', SpectralFlow.eigenCount (shiftedHessian P π c A') {0} = 0) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ' (B t)) 0 1 n := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, AffineMap.lineMap δ δ' u ∈ uIcc δ δ' := fun u hu =>
    segment_eq_uIcc δ δ' ▸ segment_eq_image_lineMap ℝ δ δ' ▸ mem_image_of_mem _ hu
  have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
  have key := SpectralFlow.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) zero_le_one toPair
    toPair_injective (D := fun u t => shiftedHessian P π (AffineMap.lineMap δ δ' u) (B t))
    (fun u _ t _ => eigenspace_shiftedHessian P π _ (hB.2.2.1 t))
    (fun u _ t _ => regularOperator_shiftedEnd P π _ (hB.2.2.1 t))
    (fun u _ t _ _ hε => (eventually_norm_shiftedEnd_sub_le_of_continuous P π hB
      AffineMap.lineMap_continuous (u, t) hε).filter_mono nhdsWithin_le_nhds)
    (fun u hu => ?_) h0 (right_mem_Icc.2 zero_le_one) (n := n)
  · simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, h, true_imp_iff]
      using key
  · simp only [hB.1, hB.2.1, hA _ (hmem u hu), hA _ (hmem 0 h0), hA' _ (hmem u hu),
      hA' _ (hmem 0 h0), and_self]

omit [T2Space M] in
/-- **A positive number up to a gap is no eigenvalue**: if the non-zero eigenvalues of the Hessian
at a connection are greater than `δ` in absolute value, the Hessian less `c` is injective there for
`0 < c ≤ δ`. -/
theorem eigenCount_shiftedHessian_of_lt_abs {A : Form M} (hA : IsConnection A) {δ c : ℝ}
    (hδ : ∀ μ : ℝ, μ ≠ 0 → (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ|)
    (hc : 0 < c) (hle : c ≤ δ) :
    SpectralFlow.eigenCount (shiftedHessian P π c A) {0} = 0 := by
  have hbot : SpectralFlow.eigenspace ((shiftedEnd P π c hA).toPMap ⊤) 0 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => by_contra fun hne => ?_
    rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul] at hv
    have heigen := toPair_shiftedEnd P π c hA v
    rw [hv, map_zero, eq_comm, sub_eq_zero] at heigen
    have hlt := hδ c hc.ne' ⟨toPair v, isSmoothPair_toPair v,
      fun h0 => hne (toPair_injective (h0.trans (map_zero _).symm)), heigen⟩
    exact hle.not_gt (abs_of_pos hc ▸ hlt)
  rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton,
    eigenspace_shiftedHessian P π c hA, hbot, Submodule.map_bot, finrank_bot]

/-- **The shifts up to a common gap give one flow** along a path from the trivial connection: `δ` is
below the non-zero eigenvalues of the Hessian at both ends. -/
theorem isSpectralFlow_iff_of_lt_abs {α : Form M} {B : ℝ → Form M} (hB : IsPath 0 α B) {δ c : ℝ}
    (hδ : ∀ (A : Form M) (μ : ℝ), A = 0 ∨ A = α → μ ≠ 0 →
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ|)
    (hc : 0 < c) (hle : c ≤ δ) {n : ℤ} :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n ↔
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π c (B t)) 0 1 n := by
  have hinj : ∀ {A : Form M}, IsConnection A → (A = 0 ∨ A = α) → ∀ d ∈ Icc c δ,
      SpectralFlow.eigenCount (shiftedHessian P π d A) {0} = 0 := fun {A} hA hend d hd =>
    eigenCount_shiftedHessian_of_lt_abs P π hA (fun μ => hδ A μ hend) (hc.trans_le hd.1) hd.2
  have h0 := hinj (hB.1 ▸ hB.2.2.1 0) (.inl rfl)
  have h1 := hinj (hB.2.1 ▸ hB.2.2.1 1) (.inr rfl)
  exact ⟨isSpectralFlow_of_eigenCount_uIcc P π hB (uIcc_of_ge hle ▸ h0) (uIcc_of_ge hle ▸ h1),
    isSpectralFlow_of_eigenCount_uIcc P π hB (uIcc_of_le hle ▸ h0) (uIcc_of_le hle ▸ h1)⟩

/-- **Small positive numbers are below the non-zero eigenvalues** of the Hessian at the trivial
connection and at a given one. -/
theorem eventually_lt_abs_eigenvalue {α : Form M} (hα : IsConnection α) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ (A : Form M) (μ : ℝ), A = 0 ∨ A = α → μ ≠ 0 →
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ| := by
  obtain ⟨δ₀, hδ₀, hzero⟩ :=
    GaugeAnalysis.InstantonClosed.exists_pos_lt_abs_eigenvalue P π isConnection_trivial
  obtain ⟨δ₁, hδ₁, hone⟩ := GaugeAnalysis.InstantonClosed.exists_pos_lt_abs_eigenvalue P π hα
  filter_upwards [Ioo_mem_nhdsGT hδ₀, Ioo_mem_nhdsGT hδ₁] with δ h₀ h₁
  refine ⟨h₀.1, ?_⟩
  rintro A μ (rfl | rfl) hμ hu
  · exact h₀.2.trans (hzero μ hμ hu)
  · exact h₁.2.trans (hone μ hμ hu)

end FurtherNotions.InstantonFlow

end
