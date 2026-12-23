/-
Limits of classes of maps of the half plane up to symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapTopology

/-!
# Limits of classes of maps

The maps near a given one are a basis of its neighbourhoods, so classes converge when they have
members near a member of the limit.

## Main results

* `KnotContact.tendsto_mk_of_isNearMap`
-/

open Filter Topology

noncomputable section

namespace KnotContact

/-- The maps near a given one are a basis of its neighbourhoods. -/
theorem exists_forall_isNearMap {v : HalfMap} {O : Set HalfMap} (hO : O ∈ 𝓝 v) :
    ∃ ε > 0, ∀ u, IsNearMap ε u v → u ∈ O := by
  by_contra! h
  choose u hu hu' using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have h1 : Tendsto u atTop (𝓝 v) := tendsto_iff_isNearMap.2 fun ε hε => by
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε] with n hn
    exact (hu n).mono (by positivity) hn
  obtain ⟨n, hn⟩ := (h1.eventually_mem hO).exists
  exact hu' n hn

/-- **Classes converge** when they have members near a member of the limit. -/
theorem tendsto_mk_of_isNearMap {S : Subgroup ℝˣ} {A : Set HalfMap} {q : A}
    {v : ℕ → MapModuli S A} (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ u : A, MapModuli.mk S u = v n ∧
      IsNearMap ε u.1 q.1) : Tendsto v atTop (𝓝 (MapModuli.mk S q)) := by
  intro O hO
  have h1 : Continuous (MapModuli.mk S : A → MapModuli S A) := continuous_quotient_mk'
  obtain ⟨O', hO', h2⟩ := (mem_nhds_subtype _ _ _).1 (h1.continuousAt hO)
  obtain ⟨ε, hε, h3⟩ := exists_forall_isNearMap hO'
  refine mem_map.2 ((h ε hε).mono fun n ⟨u, hu, hu'⟩ => ?_)
  rw [← hu]
  exact h2 (h3 u hu')

end KnotContact
