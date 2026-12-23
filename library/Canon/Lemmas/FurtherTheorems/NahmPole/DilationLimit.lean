/-
The normal operator as the limit of the dilated operators.
-/
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.FurtherTheorems.NahmPole.ChartChange

/-!
# Dilations towards a boundary point

The dilations of a uniformly degenerate operator towards a boundary point converge to its normal
operator there.  So an operator has at most one normal operator at a boundary point.

## Main results

* `FurtherTheorems.NahmPole.IsNormalOperator.iff_tendsto_dilation`: the normal operator is the limit
  of the dilated operators.
-/

open Set Filter Topology KapustinWitten

noncomputable section

namespace FurtherTheorems.NahmPole

variable {W : Type*} [TopologicalSpace W] {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {z₀ : Coord}

/-- The dilations towards a boundary point stay in the interior of the chart. -/
theorem tendsto_dilation (hz : z₀ ∈ domain φ) (h0 : z₀ 3 = 0) {w : Coord} (hw : 0 < w 3) :
    Tendsto (fun r : ℝ => z₀ + r • w) (𝓝[>] 0) (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hc : Continuous fun r : ℝ => z₀ + r • w := by fun_prop
  have hz' : z₀ ∈ U ∩ {w : Coord | 0 ≤ w 3} := hUe ▸ hz
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((hU.preimage hc).mem_nhds (by simpa using hz'.1))] with r hr hrU
  have h3 : 0 < (z₀ + r • w) 3 := by simpa [h0] using mul_pos hr hw
  exact ⟨hUe ▸ ⟨hrU, h3.le⟩, h3⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L₀ : (Coord → V) → Coord → F}
  {a a' : Fin 4 → V →L[ℝ] F} {b b' : V →L[ℝ] F}

/-- **The dilated operators converge to the normal operator.** -/
theorem IsNormalOperator.tendsto_dilation (h : IsNormalOperator φ L₀ z₀ a b) {u : Coord → V}
    {w : Coord} (hw : 0 < w 3) (hu : DifferentiableAt ℝ u w) :
    Tendsto (fun r : ℝ => L₀ (fun z => u (r⁻¹ • (z - z₀))) (z₀ + r • w)) (𝓝[>] 0)
      (𝓝 (∑ μ, a μ (w 3 • fderiv ℝ u w (Pi.single μ 1)) + b (u w))) := by
  obtain ⟨⟨hz, h0⟩, A, B, hA, hB, hAB⟩ := h
  have hd := NahmPole.tendsto_dilation hz h0 hw
  refine ((tendsto_finsetSum _ fun μ _ => tendsto_clm_apply ((hA μ).comp hd)
    tendsto_const_nhds).add (tendsto_clm_apply (hB.comp hd) tendsto_const_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd self_mem_nhdsWithin] with r hr hrd
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hw' : r⁻¹ • (z₀ + r • w - z₀) = w := by rw [add_sub_cancel_left, inv_smul_smul₀ hr0]
  have hi : HasFDerivAt (fun z : Coord => r⁻¹ • (z - z₀)) (r⁻¹ • ContinuousLinearMap.id ℝ Coord)
      (z₀ + r • w) := ((hasFDerivAt_id _).sub_const z₀).const_smul r⁻¹
  have hu' : HasFDerivAt (fun z => u (r⁻¹ • (z - z₀)))
      (fderiv ℝ u w ∘L (r⁻¹ • ContinuousLinearMap.id ℝ Coord)) (z₀ + r • w) :=
    HasFDerivAt.comp (z₀ + r • w) (hw'.symm ▸ hu.hasFDerivAt) hi
  rw [hAB _ _ hrd.1 hrd.2 hu'.differentiableAt, hu'.fderiv, hw']
  simp [h0, smul_smul, mul_comm r, hr0]

/-- **The normal operator is the limit of the dilated operators.**  If a uniformly degenerate
operator `L₀` has a normal operator at the boundary point `z₀`, then this is the pointwise limit of
the operators `u ↦ L₀ (u ∘ D⁻¹) ∘ D` for the dilations `D w = z₀ + r w`, where `r → 0`. -/
theorem IsNormalOperator.iff_tendsto_dilation (h : IsNormalOperator φ L₀ z₀ a' b') :
    IsNormalOperator φ L₀ z₀ a b ↔ ∀ (u : Coord → V) (w : Coord), 0 < w 3 →
      DifferentiableAt ℝ u w →
        Tendsto (fun r : ℝ => L₀ (fun z => u (r⁻¹ • (z - z₀))) (z₀ + r • w)) (𝓝[>] 0)
          (𝓝 (∑ μ, a μ (w 3 • fderiv ℝ u w (Pi.single μ 1)) + b (u w))) := by
  refine ⟨fun h' u w hw hu => h'.tendsto_dilation hw hu, fun H => ?_⟩
  have key : ∀ (p : V) (q : Fin 4 → V), ∑ μ, a μ (q μ) + b p = ∑ μ, a' μ (q μ) + b' p := by
    intro p q
    have h1 : (0 : ℝ) < (Pi.single 3 1 : Coord) 3 := by simp
    obtain ⟨u, hu, hp, hq⟩ := exists_function_jet (Pi.single 3 1) p q
    have := tendsto_nhds_unique (H u _ h1 hu) (h.tendsto_dilation h1 hu)
    simpa [hp, hq] using this
  have hb : b = b' := ContinuousLinearMap.ext fun p => by simpa using key p 0
  have ha : a = a' := funext fun μ => ContinuousLinearMap.ext fun p => by
    have := key 0 (Pi.single μ p)
    simpa [Pi.single_apply, apply_ite] using this
  exact ha ▸ hb ▸ h

end FurtherTheorems.NahmPole
