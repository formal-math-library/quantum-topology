import Mathlib.Topology.Separation.Regular

/-!
# Moving the zeros of functions

Let `Φ` be a set of functions whose zeros in a set `S` can be moved, near every point of `S`, to any
given point nearby.  If an open set `Q` meets the connected parts of `S`, then the zeros of a
function in a compact subset of `S` can be moved into `Q`.

## Main results

* `FurtherProofs.Orbifold.exists_forall_zero_mem`
-/

open scoped Topology
open Set

namespace FurtherProofs.Orbifold

variable {X V : Type*} [TopologicalSpace X] [Zero V]

/-- The zeros in `S` of the functions in `Φ` are moved out of `N` into `N'`, by a change on a
compact set that gives no zeros in a closed set, outside `N'`. -/
def ClearsZeros (Φ : Set (X → V)) (S N N' : Set X) : Prop :=
  ∀ f ∈ Φ, ∀ L, IsClosed L → (∀ z ∈ L ∩ S, f z ≠ 0) → ∃ f' ∈ Φ,
    (∃ C, IsCompact C ∧ EqOn f' f Cᶜ) ∧ ∀ z ∈ (L ∪ N) ∩ S, z ∉ N' → f' z ≠ 0

variable {Φ : Set (X → V)} {S Q N N' O M : Set X}

/-- Zeros are moved in two steps. -/
theorem ClearsZeros.trans (h : ClearsZeros Φ S N O) (h' : ClearsZeros Φ S M N') (hN : IsClosed N)
    (hO : IsOpen O) (hOM : ∀ x ∈ O, x ∈ M ∨ x ∈ N') : ClearsZeros Φ S (N ∪ M) N' := by
  intro f hf L hL hfL
  obtain ⟨f₁, hf₁, ⟨C₁, hC₁, h₁⟩, hz₁⟩ := h f hf L hL hfL
  obtain ⟨f₂, hf₂, ⟨C₂, hC₂, h₂⟩, hz₂⟩ := h' f₁ hf₁ ((L ∪ N) \ O)
    ((hL.union hN).inter hO.isClosed_compl) fun z hz => hz₁ z ⟨hz.1.1, hz.2⟩ hz.1.2
  refine ⟨f₂, hf₂, ⟨C₁ ∪ C₂, hC₁.union hC₂, fun z hz => ?_⟩, fun z hz hz' => hz₂ z ⟨?_, hz.2⟩ hz'⟩
  · exact (h₂ fun h => hz (.inr h)).trans (h₁ fun h => hz (.inl h))
  · by_cases hzO : z ∈ O
    · exact .inr ((hOM z hzO).resolve_right hz')
    · rcases hz.1 with h | h | h
      exacts [.inl ⟨.inl h, hzO⟩, .inl ⟨.inr h, hzO⟩, .inr h]

/-- Zeros are moved out of smaller sets. -/
theorem ClearsZeros.mono (h : ClearsZeros Φ S N N') (hM : M ⊆ N) : ClearsZeros Φ S M N' :=
  fun f hf L hL hfL => (h f hf L hL hfL).imp fun _ h =>
    ⟨h.1, h.2.1, fun z hz => h.2.2 z ⟨union_subset_union_right L hM hz.1, hz.2⟩⟩

/-- **The zeros of a function are moved into an open set** `Q` which meets all parts of `S`, if they
can be moved to any point nearby. -/
theorem exists_forall_zero_mem [RegularSpace X]
    (hS : ∀ x ∈ S, ∃ K ∈ 𝓝 x, ∀ y ∈ K ∩ S, ∀ N ∈ 𝓝 y, ∀ f ∈ Φ, ∀ L, IsClosed L →
      (∀ z ∈ L ∩ S, f z ≠ 0) → ∃ f' ∈ Φ, (∃ C, IsCompact C ∧ EqOn f' f Cᶜ) ∧
        ∀ z ∈ (L ∪ K) ∩ S, z ∉ N → f' z ≠ 0)
    (hQ : IsOpen Q) (hSQ : ∀ x ∈ S, ∃ C ⊆ S, IsPreconnected C ∧ x ∈ C ∧ (C ∩ Q).Nonempty)
    {f : X → V} (hf : f ∈ Φ) {K : Set X} (hK : IsCompact K) (hKS : K ⊆ S)
    (hfK : ∀ x ∈ S, f x = 0 → x ∈ K ∪ Q) :
    ∃ f' ∈ Φ, (∃ C, IsCompact C ∧ EqOn f' f Cᶜ) ∧ ∀ x ∈ S, f' x = 0 → x ∈ Q := by
  have hS' : ∀ x ∈ S, ∃ K ∈ 𝓝 x, ∀ y ∈ K ∩ S, ∀ N ∈ 𝓝 y, ClearsZeros Φ S K N := hS
  -- from each point of `S` the zeros are moved into `Q`
  have hloc (a) (ha : a ∈ S) : ∃ N ∈ 𝓝 a, IsClosed N ∧ ClearsZeros Φ S N Q := by
    obtain ⟨C, hCS, hC, haC, b, hbC, hbQ⟩ := hSQ a ha
    have key : ∃ N ∈ 𝓝 a, ∀ N' ∈ 𝓝 b, ClearsZeros Φ S N N' := by
      refine hC.induction₂' (fun a b => ∃ N ∈ 𝓝 a, ∀ N' ∈ 𝓝 b, ClearsZeros Φ S N N')
        (fun x hx => ?_) ?_ haC hbC
      · obtain ⟨K, hK, h⟩ := hS' x (hCS hx)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hK), self_mem_nhdsWithin]
          with y hy hyC
        exact ⟨⟨K, hK, h y ⟨interior_subset hy, hCS hyC⟩⟩,
          K, mem_interior_iff_mem_nhds.1 hy, h x ⟨mem_of_mem_nhds hK, hCS hx⟩⟩
      · rintro x y z - - - ⟨N₁, hN₁, h₁⟩ ⟨N₂, hN₂, h₂⟩
        obtain ⟨M, hM, hc, hs⟩ := exists_mem_nhds_isClosed_subset hN₁
        exact ⟨M, hM, fun N' hN' => (((h₁ _ (interior_mem_nhds.2 hN₂)).mono hs).trans (h₂ N' hN')
          hc isOpen_interior fun x hx => .inl (interior_subset hx)).mono subset_union_left⟩
    obtain ⟨N, hN, h⟩ := key
    obtain ⟨N₁, hN₁, hc, hs⟩ := exists_mem_nhds_isClosed_subset hN
    exact ⟨N₁, hN₁, hc, (h Q (hQ.mem_nhds hbQ)).mono hs⟩
  -- the same for a neighbourhood of `K`
  obtain ⟨N, hKN, -, hN⟩ : ∃ N, K ⊆ interior N ∧ IsClosed N ∧ ClearsZeros Φ S N Q := by
    refine hK.induction_on (p := fun A => ∃ N, A ⊆ interior N ∧ IsClosed N ∧ ClearsZeros Φ S N Q)
      ⟨∅, empty_subset _, isClosed_empty, fun f hf L _ h => ⟨f, hf, ⟨∅, isCompact_empty,
        fun _ _ => rfl⟩, fun z hz _ => h z ⟨hz.1.resolve_right id, hz.2⟩⟩⟩
      (fun A B hAB => Exists.imp fun _ h => ⟨hAB.trans h.1, h.2⟩) ?_ fun a ha => ?_
    · rintro A B ⟨N, hA, hN, h⟩ ⟨M, hB, hM, h'⟩
      exact ⟨N ∪ M, union_subset (hA.trans (interior_mono subset_union_left))
        (hB.trans (interior_mono subset_union_right)), hN.union hM,
          h.trans h' hN hQ fun _ => .inr⟩
    · obtain ⟨N, hN, h⟩ := hloc a (hKS ha)
      exact ⟨interior N, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hN), N, Subset.rfl, h⟩
  obtain ⟨f', hf', hC, h⟩ := hN f hf (interior N ∪ Q)ᶜ (isOpen_interior.union hQ).isClosed_compl
    fun z hz h0 => hz.1 ((hfK z hz.2 h0).imp_left fun h => hKN h)
  refine ⟨f', hf', hC, fun x hx h0 => by_contra fun hxQ => h x ⟨?_, hx⟩ hxQ h0⟩
  by_cases hxN : x ∈ interior N
  · exact .inr (interior_subset hxN)
  · exact .inl fun h => h.elim hxN hxQ

end FurtherProofs.Orbifold
