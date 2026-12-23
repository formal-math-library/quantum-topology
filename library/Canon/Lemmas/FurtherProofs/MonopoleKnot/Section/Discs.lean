/-
The pairs on trajectories near a trajectory form a disc.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.CentredCharts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.OrbitFunctions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.TrajectorySpace

/-!
# Discs of pairs on trajectories

For regular data on a slice, let `z` be a flow line.  The pairs on flow lines whose flow is at most
that of `z` and on which all gauge invariant functions are near their values at `z 0` form, up to
gauge transformations, a smooth family.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_disc`: the family.
-/

open scoped Manifold ContDiff Topology
open Manifold MonopoleFloer Filter

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **Discs of pairs on trajectories**: near a flow line these pairs are, up to gauge
transformations, a smooth family whose dimension is the flow. -/
theorem IsRegular.exists_disc (hD : D.IsRegular) {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
    ∃ (k : ℕ) (Z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice), k = D.flow x y ∧
      IsSmoothFamily Z ∧ (∀ s, (Z s).2 ≠ 0) ∧ Z 0 = z 0 ∧
      (∀ v ≠ 0, ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
        pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 ∧
          h 0 = timeDeriv 1 (fun s : ℝ => Z (s • v)) 0 ∧ ∀ f, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
            ∃ t, h t ≠ orbitDirection D.isLocalFrameOn D.field (z t) f) ∧
      ∀ c : ℕ → MonopoleFloer.Field D.Slice, (∀ n, D.IsOnTrajectory (D.flow x y) (c n)) →
        (∀ F, D.IsEquivariantFunction (fun _ => 1) F →
          Tendsto (fun n => F (c n)) atTop (𝓝 (F (z 0)))) →
        ∀ U ∈ 𝓝 0, ∀ᶠ n in atTop, ∃ v ∈ U, ∃ g ∈ gaugeGroup D.Slice,
          gaugeField D.isLocalFrameOn D.field g (c n) = Z v := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  obtain ⟨k, Z, hk, hZ, hZs, hZ0, h1, h2⟩ := hD.exists_centredChart hx hy hz
  refine ⟨k, Z, hk, hZ, hZs, hZ0, h1, fun c hc hF U hU => ?_⟩
  by_contra h3
  obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop (not_eventually.1 h3)
  choose a b w ha hb hw hm hwc using fun n => hc (φ n)
  obtain ⟨ψ, hψ, g, hg, x', y', z', hx', hy', hz', hm', hlim⟩ := hD.exists_limitPair ha hb hw hm
  have hzs := isSmoothField_slice hz.smooth 0
  have hz's := isSmoothField_slice hz'.smooth 0
  have hz'0 := hz'.spinor_ne_zero D.contMDiff_field D.field_ne_zero D.isTame hx'.spinor_ne_zero 0
  -- the limit lies on the same trajectory
  have h4 (F : _) (hF' : D.IsEquivariantFunction (fun _ => 1) F) : F (z 0) = F (z' 0) := by
    have hs (n : ℕ) := isSmoothField_slice (hw (ψ n)).smooth 0
    have h5 := tendsto_of_continuous_comp D.isLocalFrameOn (F := F) (fun z hz _ => ?_)
      (fun n => isSmoothField_gaugeField hn (hg n) (hs n)) hz's hz'0 hlim
    · refine tendsto_nhds_unique ((hF F hF').comp (hφ.comp hψ).tendsto_atTop)
        (h5.congr fun n => ?_)
      rw [hF'.apply_gaugeField (hs n) (hg n), one_mul, hwc]
      rfl
    · exact hF'.continuous hz
  obtain ⟨γ, hγ, h5⟩ := exists_eq_gaugeField_of_forall hz's hzs fun F hF' =>
    Complex.ofReal_injective (h4 _ hF')
  have h6 := hz'.gaugeField D.contMDiff_field D.field_ne_zero D.isTame hx'.smooth hy'.smooth hγ
  have h7 := eq_of_flow D.contMDiff_field D.field_ne_zero D.isTame hz.smooth h6.smooth hz.flow
    h6.flow h5
  have h8 : D.flow x y = D.flow x' y' := by
    rw [hz.tendsto_atBot.eq (h7 ▸ h6.tendsto_atBot), hz.tendsto_atTop.eq (h7 ▸ h6.tendsto_atTop),
      flow_gaugeField_gaugeField hγ hx'.smooth hy'.smooth]
  have h9 := h2 (a ∘ ψ) (b ∘ ψ) (w ∘ ψ) (fun n y => g n y * γ y) (fun n => ha _) (fun n => hb _)
    (fun n => hw _) (fun n => (hm _).antisymm (h8.trans_le (hm' n)))
    (fun n => mul_mem_gaugeGroup (hg n) hγ) ((hlim 0).congr fun n => ?_) U hU
  · obtain ⟨n, s, hs, g', hg', h9⟩ := h9.exists
    exact h3 (ψ n) ⟨s, hs, g', hg', hwc (ψ n) ▸ h9⟩
  · rw [h5, ← gaugeField_gaugeField D.field_ne_zero hγ (hg n), fieldNorm_gaugeField_sub hγ]
    rfl

end FurtherProofs.MonopoleKnot.SliceDatum
