/-
Holomorphic curves that depend continuously on a parameter.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits

/-!
# Families of curves

## Main results

* `KnotContact.Compactness.IsFamily.continuousOn_fderivWithin_family`: curves that depend
  continuously on a parameter do so with their differentials.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {S D : Set ℂ} {T : Target}

/-- **Families of curves** that are continuous have continuous differentials. -/
theorem IsFamily.continuousOn_fderivWithin_family (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hS : S = univ ∨ S = upperHalf) (hT : T ∈ 𝒯) {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] {B : Set Y} {w : Y → ℂ → Phase}
    (hw : ∀ y ∈ B, IsCurve T.acs L S D (w y))
    (hc : ContinuousOn (fun a : Y × ℂ => w a.1 a.2) (B ×ˢ (D ∩ S))) :
    ContinuousOn (fun a : Y × ℂ => fderivWithin ℝ (w a.1) S a.2) (B ×ˢ (D ∩ S)) := by
  rintro ⟨y₀, z₀⟩ ⟨hy₀, hz₀⟩
  have hD := (hw y₀ hy₀).isOpen
  refine tendsto_of_seq_tendsto fun a ha => ?_
  obtain ⟨h1, h2⟩ := tendsto_nhdsWithin_iff.1 ha
  have hy : Tendsto (fun n => (a n).1) atTop (𝓝[B] y₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).comp h1, h2.mono fun n hn => hn.1⟩
  have hz : Tendsto (fun n => (a n).2) atTop (𝓝[D ∩ S] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).comp h1, h2.mono fun n hn => hn.2⟩
  have key : TendstoSmoothlyOn S D (fun n => w (a n).1) (w y₀) := by
    refine h.tendstoSmoothlyOn hL hS hD (fun _ => hT) (fun z hz => ?_)
      (hw y₀ hy₀).contDiffOn.continuousOn (hw y₀ hy₀).mapsTo
      (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz => ?_)
    · obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD z hz.1
      exact ⟨r, hr, h2.mono fun n hn => (hw _ hn.1).mono isOpen_ball hrD⟩
    · have h3 : Tendsto (fun b : ℕ × ℂ => w (a b.1).1 b.2) (atTop ×ˢ 𝓝[D ∩ S] z) (𝓝 (w y₀ z)) := by
        have h4 := (hc (y₀, z) ⟨hy₀, hz⟩).tendsto
        rw [nhdsWithin_prod_eq] at h4
        exact h4.comp (hy.prodMap tendsto_id)
      have h4 : Tendsto (fun b : ℕ × ℂ => w y₀ b.2) (atTop ×ˢ 𝓝[D ∩ S] z) (𝓝 (w y₀ z)) :=
        ((hw y₀ hy₀).contDiffOn.continuousOn z hz).tendsto.comp tendsto_snd
      exact (h4.prodMk_nhds h3).mono_right (nhds_le_uniformity _)
  exact (key.tendsto_prod (hw y₀ hy₀).contDiffOn hD (isClosed_convex_uniqueDiffOn hS).2.2 hz₀).2.comp
    (tendsto_id.prodMk hz)

end KnotContact.Compactness
