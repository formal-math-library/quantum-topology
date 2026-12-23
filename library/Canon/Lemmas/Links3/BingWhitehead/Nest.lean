import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Repeated copies of a space in itself

When finitely many disjoint copies of a connected space `Y` in `Y` are given for every natural
number, they can be put into one another.  The sets obtained in this way are nested, and their
components are copies of `Y`.
-/

namespace Published3.BingWhitehead

open Topology

/-- The components of a union of disjoint copies of a set. -/
theorem connectedComponentIn_iUnion_image {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite ι] {f : ι → Y → X} (hf : ∀ i, IsClosedEmbedding (f i))
    (hd : Pairwise fun i j => Disjoint (Set.range (f i)) (Set.range (f j))) (N : Set Y) (i : ι)
    {y : Y} (hy : y ∈ N) :
    connectedComponentIn (⋃ j, f j '' N) (f i y) = f i '' connectedComponentIn N y := by
  refine Set.Subset.antisymm ?_ ?_
  · set C := connectedComponentIn (⋃ j, f j '' N) (f i y) with hC
    have h0 : f i y ∈ C := mem_connectedComponentIn (Set.mem_iUnion.2 ⟨i, y, hy, rfl⟩)
    have h1 : C ⊆ ⋃ j, f j '' N := connectedComponentIn_subset _ _
    have h2 : C ⊆ Set.range (f i) := by
      by_contra h
      obtain ⟨x, hx, hxi⟩ := Set.not_subset.1 h
      have h3 := isPreconnected_closed_iff.1 (isPreconnected_connectedComponentIn (x := f i y)
        (F := ⋃ j, f j '' N)) (Set.range (f i)) (⋃ j : {j // j ≠ i}, Set.range (f j))
        (hf i).isClosed_range (isClosed_iUnion_of_finite fun j => (hf j).isClosed_range) ?_
        ⟨f i y, h0, y, rfl⟩ ?_
      · obtain ⟨z, -, hz, hz'⟩ := h3
        obtain ⟨⟨j, hj⟩, hz'⟩ := Set.mem_iUnion.1 hz'
        exact Set.disjoint_left.1 (hd hj) hz' hz
      · intro z hz
        obtain ⟨j, w, -, rfl⟩ := Set.mem_iUnion.1 (h1 hz)
        rcases eq_or_ne j i with rfl | hj
        · exact Or.inl ⟨w, rfl⟩
        · exact Or.inr (Set.mem_iUnion.2 ⟨⟨j, hj⟩, w, rfl⟩)
      · obtain ⟨j, w, -, rfl⟩ := Set.mem_iUnion.1 (h1 hx)
        refine ⟨f j w, hx, Set.mem_iUnion.2 ⟨⟨j, ?_⟩, w, rfl⟩⟩
        rintro rfl
        exact hxi ⟨w, rfl⟩
    have h3 : f i '' (f i ⁻¹' C) = C := Set.image_preimage_eq_of_subset h2
    rw [← h3]
    refine Set.image_mono (IsPreconnected.subset_connectedComponentIn ?_ h0 fun w hw => ?_)
    · rw [← (hf i).isInducing.isPreconnected_image, h3]
      exact isPreconnected_connectedComponentIn
    · obtain ⟨j, v, hv, h4⟩ := Set.mem_iUnion.1 (h1 hw)
      rcases eq_or_ne j i with rfl | hj
      · rwa [← (hf j).injective h4]
      · exact (Set.disjoint_left.1 (hd hj) ⟨v, h4⟩ ⟨w, rfl⟩).elim
  · exact ((hf i).continuous.continuousOn.image_connectedComponentIn_subset hy).trans
      (connectedComponentIn_mono _ (Set.subset_iUnion (fun j => f j '' N) i))

variable {Y : Type*}

/-- The union of the copies of the space under the composites of `n` of the given maps, one from
each of the first `n` families. -/
def nest : ℕ → ∀ {ι : ℕ → Type}, (∀ n, ι n → Y → Y) → Set Y
  | 0, _, _ => Set.univ
  | n + 1, _, e => ⋃ i, e 0 i '' nest n fun m => e (m + 1)

theorem nest_succ_subset (n : ℕ) {ι : ℕ → Type} (e : ∀ n, ι n → Y → Y) :
    nest (n + 1) e ⊆ nest n e := by
  induction n generalizing ι with
  | zero => exact Set.subset_univ _
  | succ n ih => exact Set.iUnion_mono fun i => Set.image_mono (ih _)

/-- The components of the nested sets are copies of the space, and in each of them the next set
consists of the given copies. -/
theorem exists_range_eq_component_nest [TopologicalSpace Y] [PreconnectedSpace Y] (n : ℕ)
    {ι : ℕ → Type} [∀ n, Finite (ι n)] {e : ∀ n, ι n → Y → Y}
    (he : ∀ n i, IsClosedEmbedding (e n i))
    (hd : ∀ n, Pairwise fun i j => Disjoint (Set.range (e n i)) (Set.range (e n j))) {x : Y}
    (hx : x ∈ nest n e) : ∃ f : Y → Y, IsClosedEmbedding f ∧
      Set.range f = connectedComponentIn (nest n e) x ∧
      f ⁻¹' nest (n + 1) e = ⋃ i, Set.range (e n i) := by
  induction n generalizing ι x with
  | zero =>
    refine ⟨id, .id, ?_, ?_⟩
    · rw [Set.range_id, nest, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ]
    · simp [nest]
  | succ n ih =>
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨f, hf, hr, hk⟩ := ih (e := fun m => e (m + 1)) (fun m => he (m + 1))
      (fun m => hd (m + 1)) hy
    refine ⟨e 0 i ∘ f, (he _ i).comp hf, ?_, ?_⟩
    · rw [Set.range_comp, hr]
      exact (connectedComponentIn_iUnion_image (he 0) (hd 0) _ i hy).symm
    · rw [← hk]
      ext z
      refine ⟨fun hz => ?_, fun hz => Set.mem_iUnion.2 ⟨i, f z, hz, rfl⟩⟩
      obtain ⟨j, w, hw, h⟩ := Set.mem_iUnion.1 hz
      rcases eq_or_ne j i with rfl | hj
      · rwa [(he _ j).injective h] at hw
      · exact (Set.disjoint_left.1 (hd _ hj) ⟨w, h⟩ ⟨f z, rfl⟩).elim

end Published3.BingWhitehead
