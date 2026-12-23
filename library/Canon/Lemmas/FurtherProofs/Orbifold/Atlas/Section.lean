/-
Measurable choice of one point over each point of a space.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable choice of one point over each point

Let finitely many maps give all points over the same point, near each point of a locally compact
space.  The points with given fixing maps are covered by countably many compact sets on which the
projection is injective, so one point over each point can be chosen in a measurable way.

## Main result

* `FurtherProofs.Orbifold.exists_section_of_locally_finite`.
-/

open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace FurtherProofs.Orbifold

variable {N X : Type*} [TopologicalSpace N] [TopologicalSpace X] {p : N → X}

/-- A section is measurable if it comes from countably many compact sets on which the map is
injective. -/
private theorem exists_section_of_isCompact [MeasurableSpace N] [BorelSpace N] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (hp : Continuous p) (hs : Surjective p) {𝒜 : Set (Set N)}
    (h𝒜 : 𝒜.Countable) (hA : ∀ A ∈ 𝒜, IsCompact A ∧ InjOn p A) (hc : ∀ y, ∃ A ∈ 𝒜, y ∈ A) :
    ∃ l : X → N, Measurable l ∧ ∀ x, p (l x) = x := by
  classical
  obtain hX | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty X
  · exact ⟨fun x => hX.elim x, measurable_of_empty _, fun x => hX.elim x⟩
  obtain ⟨y₀, -⟩ := hs x₀
  obtain ⟨A, rfl⟩ := h𝒜.exists_eq_range ((hc y₀).imp fun A h => h.1)
  have h1 (x : X) : ∃ n, x ∈ p '' A n := by
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hc y
    exact ⟨n, y, hn, rfl⟩
  choose l hl hpl using fun x => Nat.find_spec (h1 x)
  refine ⟨l, measurable_of_isClosed fun C hC => ?_, hpl⟩
  have h2 : l ⁻¹' C = ⋃ n, p '' (A n ∩ C) \ ⋃ m < n, p '' A m := by
    ext x
    simp only [mem_preimage, mem_iUnion, Set.mem_sdiff, exists_prop, not_exists, not_and]
    constructor
    · exact fun hx =>
        ⟨Nat.find (h1 x), ⟨l x, ⟨hl x, hx⟩, hpl x⟩, fun m hm => Nat.find_min (h1 x) hm⟩
    · rintro ⟨n, ⟨y, ⟨hy, hyC⟩, rfl⟩, hn⟩
      have h3 : Nat.find (h1 (p y)) = n := (Nat.find_eq_iff _).2 ⟨⟨y, hy, rfl⟩, fun m hm => hn m hm⟩
      have h4 := hl (p y)
      rw [h3] at h4
      rwa [(hA _ ⟨n, rfl⟩).2 h4 hy (hpl _)]
  rw [h2]
  exact .iUnion fun n => (((hA _ ⟨n, rfl⟩).1.inter_right hC).image hp).isClosed.measurableSet.diff
    (.biUnion (to_countable _) fun m _ => ((hA _ ⟨m, rfl⟩).1.image hp).isClosed.measurableSet)

/-- **One point over each point** can be chosen in a measurable way if near each point finitely many
maps give all points over the same point. -/
theorem exists_section_of_locally_finite [T2Space N] [LocallyCompactSpace N]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (hp : Continuous p) (hs : Surjective p)
    (h : ∀ y : N, ∃ W ∈ 𝓝 y, ∃ s : Set (N → N), s.Finite ∧ (∀ f ∈ s, ContinuousOn f W) ∧
      ∀ u ∈ W, ∀ v ∈ W, p u = p v → ∃ f ∈ s, f u = v) :
    ∃ l : X → N, Measurable l ∧ ∀ x, p (l x) = x := by
  choose W hW s hs' hf hex using h
  -- the points which are fixed by the same maps
  let S (y : N) (t : Set (N → N)) : Set N := {z ∈ interior (W y) | ∀ f ∈ s y, f z = z ↔ f ∈ t}
  have h1 (y : N) (t : Set (N → N)) (z : N) (hz : z ∈ S y t) :
      ∃ A ∈ 𝓝[S y t] z, IsCompact A ∧ InjOn p A := by
    have hWz : W y ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz.1
    have h2 : ∀ᶠ w in 𝓝 (z, z), ∀ f ∈ s y, f ∉ t → f w.1 ≠ w.2 :=
      (eventually_all_finite (hs' y)).2 fun f hfs => eventually_imp_distrib_left.2 fun hft =>
        (((hf y f hfs).continuousAt hWz).comp (x := (z, z)) continuousAt_fst).ne_iff_eventually_ne
          continuousAt_snd |>.1 fun e => hft ((hz.2 f hfs).1 e)
    rw [nhds_prod_eq] at h2
    obtain ⟨U, hU, hUf⟩ := eventually_prod_self_iff'.1 h2
    obtain ⟨K, hKz, hKU, hK⟩ := local_compact_nhds (inter_mem hU hWz)
    refine ⟨K ∩ ⋂ f ∈ s y ∩ t, K ∩ (fun w => (f w, w)) ⁻¹' diagonal N, ?_, hK.inter_right
      (isClosed_biInter fun f hft => (((hf y f hft.1).mono fun w hw => (hKU hw).2).prodMk
        continuousOn_id).preimage_isClosed_of_isClosed hK.isClosed isClosed_diagonal), ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hKz, self_mem_nhdsWithin] with w hw hwS
      exact ⟨hw, mem_iInter₂.2 fun f hft => ⟨hw, (hwS.2 f hft.1).2 hft.2⟩⟩
    · rintro u ⟨hu, hut⟩ v ⟨hv, -⟩ e
      obtain ⟨f, hfs, rfl⟩ := hex y u (hKU hu).2 v (hKU hv).2 e
      by_cases hft : f ∈ t
      · exact (mem_iInter₂.1 hut f ⟨hfs, hft⟩).2.symm
      · exact absurd rfl (hUf u (hKU hu).1 _ (hKU hv).1 f hfs hft)
  choose! A hA hA' using h1
  choose D hDS hD hSD using fun y t => countable_cover_nhdsWithin (hA y t)
  obtain ⟨C, hC, hCW⟩ 
    := TopologicalSpace.countable_cover_nhds fun y => interior_mem_nhds.2 (hW y)
  refine exists_section_of_isCompact hp hs (𝒜 := ⋃ y ∈ C, ⋃ t ∈ {t | t ⊆ s y}, A y t '' D y t)
    (hC.biUnion fun y _ => (hs' y).finite_subsets.countable.biUnion fun t _ => (hD y t).image _)
    ?_ fun z => ?_
  · simp only [mem_iUnion]
    rintro _ ⟨y, -, t, -, z, hz, rfl⟩
    exact hA' y t z (hDS y t hz)
  · obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 (hCW ▸ mem_univ z)
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hSD y {f ∈ s y | f z = z}
      ⟨hz, fun f hf => ⟨fun e => ⟨hf, e⟩, fun h => h.2⟩⟩)
    exact ⟨_, mem_iUnion₂.2 ⟨y, hy, mem_iUnion₂.2 ⟨_, sep_subset _ _, w, hw, rfl⟩⟩, hzw⟩

end FurtherProofs.Orbifold
