/-
Structures near the complex structure have small dilatation.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.FloerAnalysis.REG.MapChart

/-!
# Dilatation near the complex structure

In the `C^∞` topology a path of structures near the constant path at multiplication by `i` differs
from it by little on a compact set, measured in any holomorphic coordinates: the ratio to the
vector does not depend on them.

## Main results

* `FloerTheory.BorderedNice.eventually_dilatation_le`: the bound near the complex structure.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **The bound near the complex structure.** -/
theorem eventually_dilatation_le {V : Set H.Surface} (j : H.structuresSplitOver V)
    (hj : ∀ s a (v : ℂ), ((j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a v : ℂ) = Complex.I * v)
    {L : Set H.Surface} (hL : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : H.structuresSplitOver V in 𝓝 j, ∀ a ∈ L, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ξ : ℂ,
      let w : ℂ := (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a ξ
      ‖w - Complex.I * ξ‖ ≤ ε * ‖ξ‖ := by
  have hloc : ∀ a₀ ∈ L, ∃ N ∈ 𝓝 a₀, ∀ᶠ K : H.structuresSplitOver V in 𝓝 j, ∀ a ∈ N,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ξ : ℂ,
      let w : ℂ := (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a ξ
      ‖w - Complex.I * ξ‖ ≤ ε * ‖ξ‖ := by
    intro a₀ _
    set φ := chartAt ℂ a₀
    obtain ⟨R, hR, hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (φ.open_target.mem_nhds (mem_chart_target ℂ a₀))
    refine ⟨φ.source ∩ φ ⁻¹' closedBall (φ a₀) R, inter_mem (φ.open_source.mem_nhds
      (mem_chart_source ℂ a₀)) ((φ.continuousAt (mem_chart_source ℂ a₀)).preimage_mem_nhds
        (closedBall_mem_nhds _ hR)), ?_⟩
    have hu := FloerAnalysis.tendstoUniformlyOn_pathInChart
      (P := fun K : H.structuresSplitOver V => (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface))
      continuous_subtype_val a₀ 0 (isCompact_Icc.prod (isCompact_closedBall (φ a₀) R))
      (prod_mono Subset.rfl hRsub) j
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with K hK a ha s hs ξ
    set A := pathInChart 𝓘(ℝ, ℂ) (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) a₀ (s, φ a)
    set B := pathInChart 𝓘(ℝ, ℂ) (j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) a₀ (s, φ a)
    have hsrc : a ∈ (extChartAt 𝓘(ℝ, ℂ) a₀).source := by simpa using ha.1
    have hAB : ‖A - B‖ ≤ ε := by
      have h := (hK (s, φ a) ⟨hs, ha.2⟩).le
      rw [dist_comm, dist_eq_norm] at h
      refine le_trans ?_ h
      have h' := ContinuousMultilinearMap.le_opNorm
        (iteratedFDerivWithin ℝ 0
          (pathInChart 𝓘(ℝ, ℂ) (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) a₀)
          (Icc (0 : ℝ) 1 ×ˢ φ.target) (s, φ a) -
        iteratedFDerivWithin ℝ 0
          (pathInChart 𝓘(ℝ, ℂ) (j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) a₀)
          (Icc (0 : ℝ) 1 ×ˢ φ.target) (s, φ a)) (fun i => i.elim0)
      simpa [A, B] using h'
    set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) a₀) a
    obtain ⟨c, hc, hD⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ v : ℂ, D v = v * c := by
      have hc' : ∀ v : ℂ, D v = v * tangentCoordChange 𝓘(ℂ) a a₀ a 1 := fun v => by
        refine Eq.trans ?_ (FloerAnalysis.tangentCoordChange_eq_mul
          (z := a) ⟨mem_extChartAt_source a, hsrc⟩ v)
        rw [← mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) ha.1]
        rfl
      refine ⟨_, fun h0 => ?_, hc'⟩
      have hinj : Function.Injective D := (isInvertible_mfderiv_extChartAt hsrc).injective
      exact one_ne_zero (@hinj (1 : ℂ) (0 : ℂ) (by rw [hc' 1, h0, map_zero, mul_zero]))
    set η : ℂ := (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a ξ
    have hcoef : ∀ (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (η : ℂ), η = J s a ξ →
        η * c = pathInChart 𝓘(ℝ, ℂ) J a₀ (s, φ a) (ξ * c) := fun J η hη => by
      rw [← hD, ← hD, hη, FloerAnalysis.pathInChart_eq_coefficients]
      exact FloerAnalysis.MapChart.coefficients_apply_mfderiv J a₀ s hsrc ξ
    have h1 : η * c = A (ξ * c) := hcoef _ _ rfl
    have h2 : Complex.I * ξ * c = B (ξ * c) := hcoef _ _ (hj s a ξ).symm
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hc)
    rw [← norm_mul, sub_mul, h1, h2, mul_assoc, ← norm_mul, ← sub_apply]
    exact ((A - B).le_opNorm _).trans (mul_le_mul_of_nonneg_right hAB (norm_nonneg _))
  choose! N hN hev using hloc
  obtain ⟨T, hT, hcover⟩ := hL.elim_nhds_subcover N hN
  filter_upwards [(T.eventually_all).2 fun a ha => hev a (hT a ha)] with K hK a ha s hs ξ
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hcover ha)
  exact hK b hb a hab s hs ξ

end FloerTheory.BorderedNice
