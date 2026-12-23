/-
The maxima of a parametrized link.
-/
import Canon.Knot.LinkBridgeNumber
import Canon.Published2.HeightMaxima
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The maxima of a parametrized link

The maxima of the set of the points of a parametrized link are the local maxima of the height along
its components.
-/

open Set Filter Topology
open scoped Manifold

namespace Published2.HeightMaxima

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- Near a point of a parametrized link there are only points with nearby parameters. -/
private theorem eventually_exists_eq (i : Fin n) (t : ℝ) {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    ∀ᶠ q in 𝓝[L.carrier] (L i t), ∃ s ∈ U, L i s = q := by
  have hc : ∀ j, Continuous (L j) := fun j => (L.contMDiff j).continuous
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, hδε, hδπ⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ Real.pi :=
    ⟨min ε Real.pi, lt_min hε Real.pi_pos, min_le_left _ _, min_le_right _ _⟩
  have hclosed : IsClosed ((⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (L j)) ∪
      L i '' Icc (t + δ) (t + 2 * Real.pi - δ)) := by
    refine ((toFinite _).isClosed_biUnion fun j _ => ?_).union (isCompact_Icc.image (hc i)).isClosed
    exact ((L.periodic j).compact_of_continuous Real.two_pi_pos.ne' (hc j)).isClosed
  have hmem : L i t ∉ (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (L j)) ∪
      L i '' Icc (t + δ) (t + 2 * Real.pi - δ) := by
    rintro (h | ⟨s, hs, h⟩)
    · obtain ⟨j, hj, s, h⟩ := mem_iUnion₂.1 h
      exact hj (L.injective h).1
    · obtain ⟨-, m, hm⟩ := L.injective h
      have h1 : (0 : ℝ) < m * (2 * Real.pi) := by linarith [hs.1]
      have h2 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hs.2]
      have h3 : 0 < m := by exact_mod_cast pos_of_mul_pos_left h1 Real.two_pi_pos.le
      have h4 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
      omega
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hmem)] with q hq hq'
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hq
  obtain rfl : j = i := by
    by_contra h
    exact hq' (Or.inl (mem_iUnion₂.2 ⟨j, h, s, rfl⟩))
  obtain ⟨r, hr, hsr⟩ := (L.periodic j).exists_mem_Ioc Real.two_pi_pos s (t - δ)
  refine ⟨r, hεU ?_, hsr.symm⟩
  by_contra h
  refine hq' (Or.inr ⟨r, ⟨?_, by linarith [hr.2]⟩, hsr.symm⟩)
  by_contra h'
  exact h (Metric.mem_ball.2 ((abs_sub_lt_iff.2 ⟨by linarith, by linarith [hr.1]⟩).trans_le hδε))

/-- The maxima of a parametrized link are the local maxima of the height along its components. -/
theorem maxima_carrier : maxima L.carrier = ⋃ i, Knot.heightMaxima (L.component i) := by
  ext p
  constructor
  · rintro ⟨hp, hmax⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    refine mem_iUnion.2 ⟨i, t, rfl, hmax.comp_tendsto (g := L i) ?_⟩
    exact tendsto_nhdsWithin_iff.2 ⟨(L.contMDiff i).continuous.continuousAt,
      Eventually.of_forall fun s => mem_iUnion.2 ⟨i, s, rfl⟩⟩
  · intro hp
    obtain ⟨i, t, rfl, ht⟩ := mem_iUnion.1 hp
    refine ⟨mem_iUnion.2 ⟨i, t, rfl⟩, (eventually_exists_eq L i t ht).mono ?_⟩
    rintro q ⟨s, hs, rfl⟩
    exact hs

end Published2.HeightMaxima
