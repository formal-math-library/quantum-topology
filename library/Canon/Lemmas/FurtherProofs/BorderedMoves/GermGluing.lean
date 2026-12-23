/-
A map near a compact set from finitely many parametrised pieces.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.NhdsSet

/-!
# Gluing germs

Let open maps `E i` carry compact sets `K i` into a space, and let `F i` be maps of the same
parameters to another space.  If near any two parameters the maps `E` have equal values just where
the maps `F` have, then one injective continuous map near the union of the `E i '' K i` carries
each `E i` to `F i`.

## Main results

* `FurtherProofs.exists_gluedGerm`: the map.
-/

open Set Filter Topology

namespace FurtherProofs

/-- **Gluing germs along compact sets.** -/
theorem exists_gluedGerm {ι P X Y : Type*} [Finite ι] [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty Y] {K : ι → Set P} (hK : ∀ i, IsCompact (K i))
    {E : ι → P → X} {F : ι → P → Y}
    (hE : ∀ i, ∀ a ∈ K i, ∀ᶠ b in 𝓝 a, map (E i) (𝓝 b) = 𝓝 (E i b))
    (hF : ∀ i, ∀ a ∈ K i, ∀ᶠ b in 𝓝 a, ContinuousAt (F i) b)
    (h : ∀ i j, ∀ a ∈ K i, ∀ b ∈ K j,
      ∀ᶠ p in 𝓝 (a, b), (E i p.1 = E j p.2 ↔ F i p.1 = F j p.2)) :
    ∃ (O : Set X) (f : X → Y), IsOpen O ∧ (∀ i, E i '' K i ⊆ O) ∧ ContinuousOn f O ∧ InjOn f O ∧
      ∀ i, ∀ᶠ a in 𝓝ˢ (K i), f (E i a) = F i a := by
  classical
  have hpair : ∀ i j, ∃ u v : Set P, IsOpen u ∧ IsOpen v ∧ K i ⊆ u ∧ K j ⊆ v ∧
      ∀ a ∈ u, ∀ b ∈ v, (E i a = E j b ↔ F i a = F j b) := fun i j => by
    have hev : ∀ᶠ p in 𝓝ˢ (K i ×ˢ K j), (E i p.1 = E j p.2 ↔ F i p.1 = F j p.2) :=
      eventually_nhdsSet_iff_forall.2 fun p hp => h i j p.1 hp.1 p.2 hp.2
    obtain ⟨O, hO, hKO, hOp⟩ := eventually_nhdsSet_iff_exists.1 hev
    obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma (hK i) (hK j) hO hKO
    exact ⟨u, v, hu, hv, hKu, hKv, fun a ha b hb => hOp (a, b) (huv ⟨ha, hb⟩)⟩
  choose u v hu hv hKu hKv huv using hpair
  have hgood : ∀ i, ∃ G, IsOpen G ∧ K i ⊆ G ∧
      ∀ b ∈ G, map (E i) (𝓝 b) = 𝓝 (E i b) ∧ ContinuousAt (F i) b := fun i =>
    eventually_nhdsSet_iff_exists.1
      (eventually_nhdsSet_iff_forall.2 fun a ha => (hE i a ha).and (hF i a ha))
  choose G hG hKG hGp using hgood
  let B : ι → Set P := fun i => G i ∩ ((⋂ j, u i j) ∩ ⋂ j, v j i)
  have hB : ∀ i, IsOpen (B i) := fun i =>
    (hG i).inter ((isOpen_iInter_of_finite fun j => hu i j).inter
      (isOpen_iInter_of_finite fun j => hv j i))
  have hKB : ∀ i, K i ⊆ B i := fun i => subset_inter (hKG i)
    (subset_inter (subset_iInter fun j => hKu i j) (subset_iInter fun j => hKv j i))
  have key : ∀ i j, ∀ a ∈ B i, ∀ b ∈ B j, (E i a = E j b ↔ F i a = F j b) :=
    fun i j a ha b hb => huv i j a (mem_iInter.1 ha.2.1 j) b (mem_iInter.1 hb.2.2 i)
  let f : X → Y := fun x => if hx : ∃ i, ∃ a ∈ B i, E i a = x then
    F hx.choose hx.choose_spec.choose else Classical.arbitrary Y
  have hf : ∀ i, ∀ a ∈ B i, f (E i a) = F i a := fun i a ha => by
    have hx : ∃ j, ∃ b ∈ B j, E j b = E i a := ⟨i, a, ha, rfl⟩
    simp only [f, dif_pos hx]
    exact (key _ _ _ hx.choose_spec.choose_spec.1 _ ha).1 hx.choose_spec.choose_spec.2
  refine ⟨⋃ i, E i '' B i, f, isOpen_iUnion fun i => isOpen_iff_mem_nhds.2 ?_,
    fun i => (image_mono (hKB i)).trans (subset_iUnion (fun i => E i '' B i) i), ?_, ?_,
    fun i => eventually_nhdsSet_iff_exists.2 ⟨B i, hB i, hKB i, hf i⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [← (hGp i a ha.1).1]
    exact image_mem_map ((hB i).mem_nhds ha)
  · intro x hx
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← (hGp i a ha.1).1, hf i a ha, tendsto_map'_iff]
    exact (hGp i a ha.1).2.congr' (eventually_of_mem ((hB i).mem_nhds ha) fun b hb =>
      (hf i b hb).symm)
  · intro x hx y hy hxy
    obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, b, hb, rfl⟩ := mem_iUnion.1 hy
    rw [hf i a ha, hf j b hb] at hxy
    exact (key i j a ha b hb).2 hxy

end FurtherProofs
