/-
The flow lines of monopoles near a given flow line of regular data form a chart.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineIndex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.NearTrajectories
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.TrajectoryFamilies

/-!
# Charts of flow lines

For regular data on a slice, the values at time zero of the flow lines near a flow line `z` with the
same spectral flow form, up to gauge transformations, a smooth family whose value at zero is that of
`z`.  The number of its parameters is the flow, and its derivatives at zero are not directions of
gauge orbits.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_centredChart`: the family.
-/

open scoped Manifold ContDiff Topology
open Manifold MonopoleFloer Filter

namespace FurtherProofs.MonopoleKnot

/-- **The flow lines near `z`** form a smooth family whose dimension is the flow. -/
theorem SliceDatum.IsRegular.exists_centredChart {D : SliceDatum} (hD : D.IsRegular)
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : D.IsGenerator x) (hy : D.IsGenerator y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
    ∃ (k : ℕ) (Z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice), k = D.flow x y ∧
      IsSmoothFamily Z ∧ (∀ s, (Z s).2 ≠ 0) ∧ Z 0 = z 0 ∧
      (∀ v ≠ 0, ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
        pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 ∧
          h 0 = timeDeriv 1 (fun s : ℝ => Z (s • v)) 0 ∧ ∀ f, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
            ∃ t, h t ≠ orbitDirection D.isLocalFrameOn D.field (z t) f) ∧
      ∀ (a b : ℕ → MonopoleFloer.Field D.Slice) (w : ℕ → ℝ → MonopoleFloer.Field D.Slice)
        (g : ℕ → D.Slice → ℂ), (∀ n, D.IsGenerator (a n)) → (∀ n, D.IsGenerator (b n)) →
        (∀ n, IsFlowLine D.isLocalFrameOn D.field D.perturbation (a n) (b n) (w n)) →
        (∀ n, D.flow (a n) (b n) = D.flow x y) → (∀ n, g n ∈ gaugeGroup D.Slice) →
        Tendsto (fun n => fieldNorm D.frame 0
          (gaugeField D.isLocalFrameOn D.field (g n) (w n 0) - z 0)) atTop (𝓝 0) →
        ∀ U ∈ 𝓝 0, ∀ᶠ n in atTop, ∃ s ∈ U, ∃ g ∈ gaugeGroup D.Slice,
          gaugeField D.isLocalFrameOn D.field g (w n 0) = Z s := by
  have hC (x : MonopoleFloer.Field D.Slice) (hx : D.IsGenerator x) :=
    hD.isNondegenerate hx.toIsMonopole
  have h1 := D.exists_isBasePath_add_eq (C := {x | D.IsGenerator x}) D.isTame (hC x hx) (hC y hy)
    hx hy hz
  obtain ⟨c, hc, J, v, hJ, hv, hcz⟩ := h1
  have h2 := exists_equationMap D.isTame (fun x hx => hx.toIsMonopole) hc
  obtain ⟨F, hF, hF'⟩ := h2
  have h3 := exists_isFixingMap hc hv
  obtain ⟨B, hB⟩ := h3
  have h3 := SliceDatum.exists_centredChart D.isTame hC hc hF hF' hx hy hz hJ hv hB hcz
    fun k hk => hD.eq_zero_of_isObstruction hx hy hz hk
  have h4 := hD.finrank_ker_eq_flow (fun x hx => hx) hc hF hF' hx hy hz hJ hv hB hcz
  obtain ⟨k, Z, hk, hZ, hZs, hZ0, h5, h6⟩ := h3
  refine ⟨k, Z, hk ▸ h4, hZ, hZs, hZ0, h5, fun a b w g ha hb hw hf hg hl U hU => ?_⟩
  have h7 := h6 U hU
  obtain ⟨ε, hε, h7⟩ := h7
  by_contra h8
  obtain ⟨φ, hφ, h8⟩ := extraction_of_frequently_atTop (not_eventually.1 h8)
  have hzb : D.spinc.pairs.IsBounded (D.pathEquiv (0, z)) :=
    hcz ▸ ((isBoundedSection_pathEquiv hc).add hv).isBounded
  have h9 := hD.exists_isGaugedPath hx hy hz (fun n => ha (φ n)) (fun n => hb (φ n))
    (fun n => hw (φ n)) (fun n => hf (φ n)) (fun n => hg (φ n)) (hl.comp hφ.tendsto_atTop) hJ hcz
    hzb hε
  obtain ⟨n, J', v', h9, hle⟩ := h9
  exact h8 n (h7 _ _ _ J' v' (hw (φ n)) h9 hle)

end FurtherProofs.MonopoleKnot
