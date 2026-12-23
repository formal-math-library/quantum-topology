/-
Infinite sums of maps whose composites add up to automorphisms.
-/
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Infinite sums of maps

Two families of homomorphisms are given, from one abelian group to another and back.  If for each
element only finitely many composites are not zero there, and the composites add up to automorphisms
on both sides, then on each element only finitely many maps of each family do not vanish, and their
sums are isomorphisms.

## Main results

* `exists_addEquiv_of_sum_bijective`: the sum of the first family is an isomorphism.
-/

open Function

namespace FurtherProofs.MonopoleKnot

variable {ι κ A B : Type*} [AddCommGroup A] [AddCommGroup B] {m : ι → A →+ B} {n : κ → B →+ A}

/-- Only finitely many maps of the family do not vanish on an element. -/
theorem finite_support_of_sum {φ : A →+ A} (hφ : Surjective φ)
    (hA : ∀ a, ∃ s : Finset (ι × κ), ∑ p ∈ s, n p.2 (m p.1 a) = φ a)
    (hB : ∀ b, ∃ s : Finset (ι × κ), ∀ p ∉ s, m p.1 (n p.2 b) = 0) (a : A) :
    (support fun i => m i a).Finite := by
  classical
  obtain ⟨a, rfl⟩ := hφ a
  obtain ⟨s, hs⟩ := hA a
  choose t ht using hB
  refine (s.biUnion fun p => (t (m p.1 a)).image Prod.fst).finite_toSet.subset fun i hi => ?_
  by_contra hi'
  simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, not_exists] at hi'
  refine hi ?_
  beta_reduce
  rw [← hs, map_sum]
  exact Finset.sum_eq_zero fun p hp => ht _ (i, p.2) fun h => hi' p hp ⟨_, h, rfl⟩

/-- The composite of the sums of the families is the sum of the composites. -/
theorem finsum_finsum_of_sum {a a' : A} {s : Finset (ι × κ)} (h0 : ∀ p ∉ s, n p.2 (m p.1 a) = 0)
    (hs : ∑ p ∈ s, n p.2 (m p.1 a) = a') (hm : (support fun i => m i a).Finite) :
    ∑ᶠ j, n j (∑ᶠ i, m i a) = a' := by
  have hf : (support fun p : ι × κ => n p.2 (m p.1 a)) ⊆ s := fun p hp => by
    by_contra h
    exact hp (h0 p h)
  calc ∑ᶠ j, n j (∑ᶠ i, m i a)
    _ = ∑ᶠ j, ∑ᶠ i, n j (m i a) := finsum_congr fun j => (n j).map_finsum hm
    _ = ∑ᶠ p : κ × ι, n p.1 (m p.2 a) := (finsum_curry _ ((s.finite_toSet.subset hf).preimage
        Prod.swap_injective.injOn)).symm
    _ = ∑ᶠ p : ι × κ, n p.2 (m p.1 a) := finsum_comp_equiv (Equiv.prodComm κ ι)
        (f := fun p : ι × κ => n p.2 (m p.1 a))
    _ = a' := (finsum_eq_sum_of_support_subset _ hf).trans hs

/-- **The sum of a family of maps is an isomorphism** if the composites with the maps of a second
family add up to bijections on both sides, with finitely many terms on each element. -/
theorem exists_addEquiv_of_sum_bijective (m : ι → A →+ B) (n : κ → B →+ A) {φ : A →+ A}
    {ψ : B →+ B} (hφ : Bijective φ) (hψ : Bijective ψ)
    (hA : ∀ a, ∃ s : Finset (ι × κ), (∀ p ∉ s, n p.2 (m p.1 a) = 0) ∧
      ∑ p ∈ s, n p.2 (m p.1 a) = φ a)
    (hB : ∀ b, ∃ s : Finset (ι × κ), (∀ p ∉ s, m p.1 (n p.2 b) = 0) ∧
      ∑ p ∈ s, m p.1 (n p.2 b) = ψ b) :
    ∃ e : A ≃+ B, ∀ a, (support fun i => m i a).Finite ∧ e a = ∑ᶠ i, m i a := by
  have hB' : ∀ b, ∃ s : Finset (κ × ι), (∀ p ∉ s, m p.2 (n p.1 b) = 0) ∧
      ∑ p ∈ s, m p.2 (n p.1 b) = ψ b := fun b => by
    obtain ⟨s, h0, hs⟩ := hB b
    exact ⟨s.map (Equiv.prodComm ι κ).toEmbedding, fun p hp => h0 p.swap fun h => hp <|
      Finset.mem_map.2 ⟨_, h, p.swap_swap⟩, by simpa [Finset.sum_map] using hs⟩
  have hm := finite_support_of_sum hφ.2 (fun a => (hA a).imp fun _ h => h.2)
    fun b => (hB b).imp fun _ h => h.1
  have hn := finite_support_of_sum hψ.2 (fun b => (hB' b).imp fun _ h => h.2) fun a => by
    obtain ⟨s, h0, -⟩ := hA a
    exact ⟨s.map (Equiv.prodComm ι κ).toEmbedding, fun p hp => h0 p.swap fun h => hp <|
      Finset.mem_map.2 ⟨_, h, p.swap_swap⟩⟩
  let M : A →+ B := .mk' (fun a => ∑ᶠ i, m i a) fun a a' => by
    simp only [map_add]
    exact finsum_add_distrib (hm a) (hm a')
  refine ⟨.ofBijective M ⟨fun a a' h => hφ.1 ?_, fun b => ?_⟩, fun a => ⟨hm a, rfl⟩⟩
  · obtain ⟨s, h0, hs⟩ := hA a
    obtain ⟨s', h0', hs'⟩ := hA a'
    rw [← finsum_finsum_of_sum h0 hs (hm a), ← finsum_finsum_of_sum h0' hs' (hm a')]
    exact congrArg (fun b => ∑ᶠ j, n j b) h
  · obtain ⟨b, rfl⟩ := hψ.2 b
    obtain ⟨s, h0, hs⟩ := hB' b
    exact ⟨_, finsum_finsum_of_sum h0 hs (hn b)⟩

end FurtherProofs.MonopoleKnot
