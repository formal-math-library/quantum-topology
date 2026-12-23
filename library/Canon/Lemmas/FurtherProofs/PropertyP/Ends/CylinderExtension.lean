/-
Connections on a part of a cylinder are extended to the whole cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.CylinderEnergy

/-!
# Extension of connections to the whole cylinder

A connection over an open set of times agrees near a closed part of it with a connection on the
whole cylinder.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOver.exists_extension`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {B : Fin 4 → ℝ × N → ℍ[ℝ]} {O T : Set ℝ}

/-- **Extension**: near a closed set of times in `O` a connection over `O` agrees with a connection
on the whole cylinder. -/
theorem IsConnectionOver.exists_extension (hB : IsConnectionOver J q O B) (hO : IsOpen O)
    (hT : IsClosed T) (hTO : T ⊆ O) :
    ∃ D, IsConnectionOver J q univ D ∧ ∀ t ∈ T, ∀ i y, D i =ᶠ[𝓝 (t, y)] B i := by
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ)
    hO.isClosed_compl hT (disjoint_compl_left_iff_subset.2 hTO)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  have hχO : ∀ t ∉ O, χ t = 0 := fun t ht => (hχ0 t ht).self_of_nhds
  refine ⟨fun i p => χ p.1 • B i p, ⟨fun i p _ => ?_, fun i p _ => ?_, fun i g t y _ => ?_⟩,
    fun t ht i y => ?_⟩
  · by_cases hp : p.1 ∈ O
    · exact (χ.contMDiff.comp contMDiff_fst).contMDiffAt.smul (hB.contMDiffAt i p hp)
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (hχ0 p.1 hp)] with z hz
      rw [hz, zero_smul]
  · by_cases hp : p.1 ∈ O
    · simp [hB.re_eq_zero i p hp]
    · simp [hχO _ hp]
  · by_cases hp : t ∈ O
    · simp only [hB.smul i g t y hp, mul_smul_comm, smul_mul_assoc]
    · simp [hχO t hp]
  · filter_upwards [continuous_fst.continuousAt.eventually (hχ1 t ht)] with p hp
    rw [hp, one_smul]

end FurtherProofs.PropertyP
