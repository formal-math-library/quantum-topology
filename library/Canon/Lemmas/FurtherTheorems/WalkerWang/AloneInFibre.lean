/-
Points alone in their fibres.
-/
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.Lemmas.Surface.PeripheralAroundChart

/-!
# Points alone in their fibres

Two sheets of a surface cannot meet in another surface along a curve or at a point: if most points
are alone in their fibres, then so is every point near which the map is injective.

## Main results

* `FurtherTheorems.WalkerWang.eq_of_apply_eq`: the criterion.
-/

open Set Topology Function

namespace FurtherTheorems.WalkerWang

/-- Let the points of a dense set be alone in their fibres under a map of surfaces.  Then a point
near which the map is injective is alone in its fibre. -/
theorem eq_of_apply_eq {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space S]
    (hS : ∀ x : S, Surface.IsPlanarAt x) (hT : ∀ y : T, Surface.IsPlanarAt y) {f : S → T}
    (hf : Continuous f) {A : Set S} (hA : Dense A) (halone : ∀ a ∈ A, ∀ x, f x = f a → x = a)
    {x x' : S} (hloc : ∃ N ∈ 𝓝 x, InjOn f N) (h : f x' = f x) : x' = x := by
  by_contra hne
  obtain ⟨N, hN, hinj⟩ := hloc
  obtain ⟨U, U', hU, hU', hx, hx', hd⟩ := t2_separation (Ne.symm hne)
  obtain ⟨φ, hφ, hφ0, hφU⟩ := (hS x).exists_isOpenEmbedding_complex
    (Filter.inter_mem hN (hU.mem_nhds hx))
  have hopen : IsOpenEmbedding (f ∘ φ) := Surface.isOpenEmbedding_of_injective_of_isPlanarAt hT
    (hf.comp hφ.continuous) fun a b hab =>
      hφ.injective (hinj (hφU ⟨a, rfl⟩).1 (hφU ⟨b, rfl⟩).1 hab)
  have hmem : x' ∈ U' ∩ f ⁻¹' range (f ∘ φ) := ⟨hx', 0, by rw [comp_apply, hφ0, h]⟩
  obtain ⟨a, ⟨haU, z, hz⟩, haA⟩ := hA.inter_open_nonempty _
    (hU'.inter (hopen.isOpen_range.preimage hf)) ⟨x', hmem⟩
  exact disjoint_left.1 hd (halone a haA _ hz ▸ (hφU ⟨z, rfl⟩).2) haU

end FurtherTheorems.WalkerWang
