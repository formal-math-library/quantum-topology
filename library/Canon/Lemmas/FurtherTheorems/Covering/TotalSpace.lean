/-
The total spaces of coverings.
-/
import Mathlib.Topology.Bases
import Mathlib.Topology.Covering.Basic

/-!
# The total spaces of coverings

The total space of a covering is a Hausdorff space or locally compact when the base is, and a
connected covering of a second countable space is second countable: only countably many sheets can
be reached from one sheet.

## Main results

* `FurtherTheorems.Covering.t2Space`, `FurtherTheorems.Covering.locallyCompactSpace`
* `FurtherTheorems.Covering.secondCountableTopology`
-/

open Filter Set Topology

namespace FurtherTheorems.Covering

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {p : E → M}

/-- The total space of a covering of a Hausdorff space is a Hausdorff space. -/
theorem t2Space [T2Space M] (hp : IsCoveringMap p) : T2Space E where
  t2 x y hxy := by
    rcases eq_or_ne (p x) (p y) with h | h
    · exact hp.isSeparatedMap x y h hxy
    · exact separated_by_continuous hp.continuous h

/-- The total space of a covering of a locally compact space is locally compact. -/
theorem locallyCompactSpace [LocallyCompactSpace M] (hp : IsCoveringMap p) :
    LocallyCompactSpace E where
  local_compact_nhds x n hn := by
    obtain ⟨φ, hx, -⟩ := hp.isLocalHomeomorph x
    have h := φ.map_source hx
    obtain ⟨K, hK, hKn, hKc⟩ := local_compact_nhds (inter_mem (φ.open_target.mem_nhds h)
      ((φ.continuousAt_symm h).preimage_mem_nhds (by rwa [φ.left_inv hx])))
    refine ⟨φ.symm '' K, ?_, image_subset_iff.2 fun y hy => (hKn hy).2,
      hKc.image_of_continuousOn (φ.continuousOn_symm.mono fun y hy => (hKn hy).1)⟩
    have := φ.symm.image_mem_nhds h hK
    rwa [φ.left_inv hx] at this

/-- Each point of the base has a neighbourhood `U` over which the covering consists of disjoint
copies of `U`. -/
theorem exists_sheets (hp : IsCoveringMap p) (x : M) : ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
    ∃ G : p ⁻¹' {x} → U → E, (∀ i, IsOpenEmbedding (G i)) ∧
      Pairwise (fun i i' => Disjoint (range (G i)) (range (G i'))) ∧ p ⁻¹' U ⊆ ⋃ i, range (G i) := by
  obtain ⟨hI, U, hxU, hU, hpU, H, hH⟩ := hp x
  refine ⟨U, hU, hxU, fun i u => H.symm (u, i), fun i => ?_, fun i i' hi => ?_, fun e he => ?_⟩
  · refine hpU.isOpenEmbedding_subtypeVal.comp (H.symm.isOpenEmbedding.comp
      ⟨isEmbedding_prodMkLeft i, ?_⟩)
    convert (isOpen_discrete {i}).preimage (continuous_snd (X := U))
    ext ⟨u, k⟩
    simp [eq_comm]
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨u', h⟩
    exact hi (congrArg Prod.snd (H.symm.injective (Subtype.ext h))).symm
  · exact mem_iUnion.2 ⟨(H ⟨e, he⟩).2, (H ⟨e, he⟩).1, congrArg Subtype.val (H.symm_apply_apply _)⟩

/-- **A connected covering of a second countable space is second countable.** -/
theorem secondCountableTopology [SecondCountableTopology M] [PreconnectedSpace E]
    (hp : IsCoveringMap p) : SecondCountableTopology E := by
  choose U hU hxU G hG hd hcov using exists_sheets hp
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.countable_cover_nhds fun x => (hU x).mem_nhds (hxU x)
  have hsheet : ∀ e, ∃ x ∈ T, ∃ i, e ∈ range (G x i) := fun e => by
    obtain ⟨x, hx, hex⟩ := mem_iUnion₂.1 (hTU.superset (mem_univ (p e)))
    exact ⟨x, hx, mem_iUnion.1 (hcov x hex)⟩
  rcases isEmpty_or_nonempty E with h | ⟨⟨e₀⟩⟩
  · infer_instance
  obtain ⟨x₀, -, i₀, hi₀⟩ := hsheet e₀
  -- only countably many sheets over the chosen sets meet a given sheet
  let N : (Σ x, p ⁻¹' {x}) → Set (Σ x, p ⁻¹' {x}) := fun s =>
    ⋃ x ∈ T, Sigma.mk x '' {i | (G s.1 s.2 ⁻¹' range (G x i)).Nonempty}
  have hN : ∀ s, (N s).Countable := fun s => hT.biUnion fun x _ => Countable.image
    (PairwiseDisjoint.countable_of_isOpen (fun i _ i' _ h => (hd x h).preimage (G s.1 s.2))
      (fun i _ => (hG x i).isOpen_range.preimage (hG s.1 s.2).continuous) fun i hi => hi) _
  -- the sheets which are reached from the first one
  let R : ℕ → Set (Σ x, p ⁻¹' {x}) := fun n => n.rec {⟨x₀, i₀⟩} fun _ R => ⋃ s ∈ R, N s
  have hR : ∀ n, (R n).Countable := fun n => by
    induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact ih.biUnion fun s _ => hN s
  have hopen : ∀ s : ↥(⋃ n, R n), IsOpen (range (G s.1.1 s.1.2)) := fun s =>
    (hG _ _).isOpen_range
  have : Countable ↥(⋃ n, R n) := (countable_iUnion hR).to_subtype
  have : ∀ s : ↥(⋃ n, R n), SecondCountableTopology (range (G s.1.1 s.1.2)) := fun s =>
    (hG _ _).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover hopen (IsClopen.eq_univ
    ⟨⟨isOpen_iff_mem_nhds.2 fun e he => ?_⟩, isOpen_iUnion hopen⟩
    ⟨e₀, mem_iUnion.2 ⟨⟨⟨x₀, i₀⟩, mem_iUnion.2 ⟨0, rfl⟩⟩, hi₀⟩⟩)
  obtain ⟨x, hx, i, hi⟩ := hsheet e
  refine mem_of_superset ((hG x i).isOpen_range.mem_nhds hi) fun e' he' he'' => he ?_
  obtain ⟨⟨s, hs⟩, u, rfl⟩ := mem_iUnion.1 he''
  obtain ⟨n, hn⟩ := mem_iUnion.1 hs
  exact mem_iUnion.2 ⟨⟨⟨x, i⟩, mem_iUnion.2 ⟨n + 1, mem_biUnion hn
    (mem_biUnion hx ⟨i, ⟨u, he'⟩, rfl⟩)⟩⟩, hi⟩

end FurtherTheorems.Covering
