import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Published2.Pseudomanifold.BoundaryCycle

/-!
# The boundary cycle of a realised complex

The boundary of the standard realisation of an abstract simplicial complex is the realised boundary,
so a boundary cycle of the complex gives one of the realisation.
-/

open Geometry SimplicialComplex

namespace Published2.SpanningDisc

variable {ι : Type*} [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}

/-- Inclusions between sets of basis vectors are inclusions between their sets of indices. -/
private theorem image_single_subset_iff {u v : Finset ι} :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ⊆ v.image (fun i => Finsupp.single i (1 : ℝ)) ↔
      u ⊆ v :=
  Finset.image_subset_image_iff single_one_injective

/-- A simplex of the abstract complex lies in its boundary exactly when the realised simplex lies in
the boundary of the realisation. -/
theorem image_single_mem_boundary_iff {n : ℕ} {u : Finset ι} :
    (u.image fun i => Finsupp.single i (1 : ℝ)) ∈
      Pseudomanifold.boundary (onFinsupp (𝕜 := ℝ) P).toPreAbstractSimplicialComplex n ↔
        u ∈ Pseudomanifold.boundary P n := by
  have hcard : ∀ v : Finset ι, (v.image fun i => Finsupp.single i (1 : ℝ)).card = v.card :=
    fun v => Finset.card_image_of_injective v single_one_injective
  refine and_congr Finset.image_nonempty ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, hut, htn, _, ⟨⟨w, hw, rfl⟩, htw, hwn⟩, huniq⟩
    refine ⟨t, ht, image_single_subset_iff.1 hut, (hcard t).symm.trans htn, w,
      ⟨hw, image_single_subset_iff.1 htw, (hcard w).symm.trans hwn⟩, fun v hv => ?_⟩
    exact Finset.image_injective single_one_injective (huniq _
      ⟨⟨v, hv.1, rfl⟩, image_single_subset_iff.2 hv.2.1, (hcard v).trans hv.2.2⟩)
  · rintro ⟨t, ht, hut, htn, w, ⟨hw, htw, hwn⟩, huniq⟩
    refine ⟨_, ⟨t, ht, rfl⟩, image_single_subset_iff.2 hut, (hcard t).trans htn, _,
      ⟨⟨w, hw, rfl⟩, image_single_subset_iff.2 htw, (hcard w).trans hwn⟩, ?_⟩
    rintro _ ⟨⟨v, hv, rfl⟩, htv, hvn⟩
    exact congrArg _ (huniq v ⟨hv, image_single_subset_iff.1 htv, (hcard v).symm.trans hvn⟩)

/-- The basis vectors of a boundary cycle form a boundary cycle of the realisation. -/
theorem isBoundaryCycle_onFinsupp {m : ℕ} {c : ZMod m → ι}
    (h : Pseudomanifold.IsBoundaryCycle P c) :
    Pseudomanifold.IsBoundaryCycle (onFinsupp (𝕜 := ℝ) P).toPreAbstractSimplicialComplex
      fun i => Finsupp.single (c i) (1 : ℝ) := by
  have key : ∀ u : Finset ι, (u.image fun i => Finsupp.single i (1 : ℝ)) ∈ Pseudomanifold.boundary
      (onFinsupp (𝕜 := ℝ) P).toPreAbstractSimplicialComplex 2 ∧
        (u.image fun i => Finsupp.single i (1 : ℝ)).card = 2 ↔
      ∃ i, (u : Set ι) = {c i, c (i + 1)} := fun u => by
    rw [image_single_mem_boundary_iff, Finset.card_image_of_injective u single_one_injective]
    exact h.2.2 u
  refine ⟨h.1, single_one_injective.comp h.2.1, fun e => ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨-, _, ⟨t, -, rfl⟩, het, -⟩ := he.1
    obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 het
    obtain ⟨i, hi⟩ := (key u).1 he
    exact ⟨i, by rw [Finset.coe_image, hi, Set.image_pair]⟩
  · rintro ⟨i, hi⟩
    obtain rfl : ({c i, c (i + 1)} : Finset ι).image (fun i => Finsupp.single i (1 : ℝ)) = e :=
      Finset.coe_injective (by rw [hi, Finset.coe_image, Finset.coe_pair, Set.image_pair])
    exact (key _).2 ⟨i, Finset.coe_pair⟩

end Published2.SpanningDisc
