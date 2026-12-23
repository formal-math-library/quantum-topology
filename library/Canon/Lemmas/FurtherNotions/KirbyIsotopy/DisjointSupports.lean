/-
Isotopies with supports in disjoint sets are composed.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Fragmentation

/-!
# Isotopies with disjoint supports

The ends of isotopies with compact supports can be composed.  For finitely many isotopies with
supports in disjoint sets the composite restricts on each of these sets to the given map.

## Main results

* `FurtherNotions.KirbyIsotopy.IsIsotopyEnd.comp`.
* `FurtherNotions.KirbyIsotopy.exists_isIsotopyEnd_biUnion`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace IsIsotopyEnd

variable {U V : Set M} {f g : M → M}

/-- The composite of two ends of isotopies is the end of an isotopy. -/
theorem comp (hf : IsIsotopyEnd I U f) (hg : IsIsotopyEnd I V g) :
    IsIsotopyEnd I (U ∪ V) (f ∘ g) := by
  obtain ⟨Φ, h1, h0, ⟨K, hKU, hK, hKΦ⟩, hf⟩ := hf
  obtain ⟨Ψ, h1', h0', ⟨K', hKV, hK', hKΨ⟩, hg⟩ := hg
  refine ⟨Ψ.trans Φ, fun p => (h1 _).trans (h1' p), fun x => ?_, ⟨K ∪ K',
    union_subset_union hKU hKV, hK.union hK', fun t x hx => ?_⟩, fun x => ?_⟩
  · exact (congrArg Φ (h0' x)).trans (h0 x)
  · exact (congrArg Φ (hKΨ t x fun h => hx (Or.inr h))).trans (hKΦ t x fun h => hx (Or.inl h))
  · exact (congrArg Φ (hg x)).trans (hf (g x))

/-- The end of an isotopy is the identity off the set that contains the support. -/
theorem eq_of_notMem (h : IsIsotopyEnd I U f) {x : M} (hx : x ∉ U) : f x = x := by
  obtain ⟨K, hKU, -, hK⟩ := h.exists_isCompact
  exact hK x fun h => hx (hKU h)

/-- The end of an isotopy preserves the set that contains the support. -/
theorem mem_iff (h : IsIsotopyEnd I U f) {x : M} : f x ∈ U ↔ x ∈ U := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> by_contra hn
  · exact hn (h.eq_of_notMem hn ▸ hx)
  · exact hn ((h.injective (h.eq_of_notMem hn)).symm ▸ hx)

/-- A set is preserved by every injective map that agrees on it with the end of an isotopy inside
it. -/
theorem mem_iff_of_eqOn (h : IsIsotopyEnd I U f) (hg : Injective g) (hgf : EqOn g f U) {x : M} :
    g x ∈ U ↔ x ∈ U := by
  refine ⟨fun hx => ?_, fun hx => by rw [hgf hx]; exact h.mem_iff.2 hx⟩
  obtain ⟨f', -, -, hr⟩ := h.exists_inverse
  have h1 : f' (g x) ∈ U := h.mem_iff.1 (by rwa [hr])
  rwa [← hg ((hgf h1).trans (hr (g x)))]

end IsIsotopyEnd

/-- **Isotopies with disjoint supports.**  Finitely many isotopies with supports in disjoint sets
are composed to one that restricts to each of them. -/
theorem exists_isIsotopyEnd_biUnion {ι : Type*} {S : Set ι} (hS : S.Finite) {U : ι → Set M}
    {f : ι → M → M} (hd : S.PairwiseDisjoint U) (hf : ∀ i ∈ S, IsIsotopyEnd I (U i) (f i)) :
    ∃ F, IsIsotopyEnd I (⋃ i ∈ S, U i) F ∧ ∀ i ∈ S, EqOn F (f i) (U i) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨id, .id _, fun _ h => h.elim⟩
  | @insert i S hi _ ih =>
    obtain ⟨F, hF, hFf⟩ := ih (hd.subset (subset_insert i S)) fun j hj => hf j (Or.inr hj)
    have hiF := hf i (mem_insert i S)
    refine ⟨f i ∘ F, ?_, ?_⟩
    · rw [biUnion_insert]
      exact hiF.comp hF
    · rintro j (rfl | hj) x hx
      · refine congrArg (f j) (hF.eq_of_notMem fun h => ?_)
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hd (mem_insert j S) (Or.inr hk) fun e => hi (e ▸ hk)) hx hxk
      · show f i (F x) = f j x
        rw [hFf j hj hx]
        refine hiF.eq_of_notMem fun h => ?_
        exact disjoint_left.1 (hd (mem_insert i S) (Or.inr hj) fun e => hi (e ▸ hj)) h
          ((hf j (Or.inr hj)).mem_iff.2 hx)

end FurtherNotions.KirbyIsotopy

end
