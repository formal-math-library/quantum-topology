/-
Identifications of bundles carry smooth families to smooth families.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification

/-!
# Smooth families under identifications

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.contMDiffOn_read`: smooth families
  are carried to smooth families by an identification.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **Smooth families are carried to smooth families** by an identification. -/
theorem IsIdentification.contMDiffOn_read {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    {F' : MetricBundle T' V} {F : MetricBundle T V} {j : OpenPartialHomeomorph N M}
    (h : F'.IsIdentification F j) {B : P → M → V} (hB : F.IsSmoothFamily U B) (l : T'.Index) :
    ContMDiffOn (𝓘(ℝ, P).prod I') 𝓘(ℝ, V) ∞ (fun z : P × N => F'.read l (B z.1 ∘ j) z.2)
      (U ×ˢ (j.source ∩ T'.source l)) := by
  rintro ⟨p, x⟩ ⟨hp, hx, hl⟩
  set k := T.index (j x)
  have hk : j x ∈ T.source k := T.mem_source_index _
  have h1 := (h.symm.contMDiffAt_transition (j.map_source hx) (by rwa [j.left_inv hx]) hk).comp x
    (h.contMDiffAt hx)
  have h2 : ContMDiffWithinAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, V) ∞
      (fun z : P × N => F.read k (B z.1) (j z.2)) (U ×ˢ (j.source ∩ T'.source l)) (p, x) := by
    have h4 : ContinuousAt (fun z : P × N => j z.2) (p, x) :=
      (h.contMDiffAt hx).continuousAt.comp continuousAt_snd
    have h3 : ContMDiffWithinAt (𝓘(ℝ, P).prod I') (𝓘(ℝ, P).prod I) ∞
        (fun z : P × N => (z.1, j z.2)) ((fun z => (z.1, j z.2)) ⁻¹' (U ×ˢ T.source k)) (p, x) :=
      (contMDiffAt_fst.prodMk ((h.contMDiffAt hx).comp (p, x) contMDiffAt_snd)).contMDiffWithinAt
    refine (ContMDiffWithinAt.comp (p, x) (hB k (p, j x) ⟨hp, hk⟩) h3
      fun z hz => hz).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (h4.preimage_mem_nhds ((T.isOpen_source k).mem_nhds hk))] with z hz hz'
    exact ⟨hz.1, hz'⟩
  have h1' : ContMDiffWithinAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun z : P × N => F.transition F' j.symm l k (j z.2)) (U ×ˢ (j.source ∩ T'.source l))
      (p, x) := (h1.comp (p, x) contMDiffAt_snd).contMDiffWithinAt
  refine (h1'.clm_apply h2).congr (fun z hz => ?_) ?_
  · have e := j.left_inv hz.2.1
    rw [transition_apply, e]
    simp [read]
  · have e := j.left_inv hx
    rw [transition_apply, e]
    simp [read]

end FurtherProofs.InstantonKnot.MetricBundle
