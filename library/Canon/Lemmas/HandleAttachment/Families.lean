/-
Two families of handles, and the boundary after attaching handles in terms of their images.
-/
import Canon.Published2.HandleAttachment.Basic

/-!
# Families of handles

## Main results

* `Published2.HandleAttachment.isAttachment_append`: two families of handles are attached together.
* `Published2.HandleAttachment.newBoundary_eq`: the boundary after attaching handles, in the space.
-/

open Function Metric Set Topology

namespace Published2.HandleAttachment

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {B X : Type*}
  [TopologicalSpace B] [TopologicalSpace X] {m n : ℕ} {b : B → X} {N : Set B}
  {φ : Fin m → sphere (0 : V) 1 × closedBall (0 : W) 1 → B}
  {φ' : Fin n → sphere (0 : V) 1 × closedBall (0 : W) 1 → B}
  {η : Fin m → closedBall (0 : V) 1 × closedBall (0 : W) 1 → X}
  {η' : Fin n → closedBall (0 : V) 1 × closedBall (0 : W) 1 → X}

/-- Two families of handles are attached together. -/
theorem isAttachment_append (hb : IsClosedEmbedding b) (hη : ∀ i, IsClosedEmbedding (η i))
    (hη' : ∀ j, IsClosedEmbedding (η' j)) (hN : ∀ i p, φ i p ∈ N) (hN' : ∀ j p, φ' j p ∈ N)
    (hg : ∀ i (x : sphere (0 : V) 1) y, η i (⟨x, sphere_subset_closedBall x.2⟩, y) = b (φ i (x, y)))
    (hg' : ∀ j (x : sphere (0 : V) 1) y,
      η' j (⟨x, sphere_subset_closedBall x.2⟩, y) = b (φ' j (x, y)))
    (h1 : ∀ i p z, η i p = b z → ‖(p.1 : V)‖ = 1) (h1' : ∀ j p z, η' j p = b z → ‖(p.1 : V)‖ = 1)
    (hd : Pairwise fun i j => Disjoint (range (η i)) (range (η j)))
    (hd' : Pairwise fun i j => Disjoint (range (η' i)) (range (η' j)))
    (hdd : ∀ i j, Disjoint (range (η i)) (range (η' j)))
    (hu : ∀ x, x ∈ range b ∨ (∃ i, x ∈ range (η i)) ∨ ∃ j, x ∈ range (η' j)) :
    IsAttachment (Fin.append φ φ') b (Fin.append η η') N where
  isClosedEmbedding_base := hb
  isClosedEmbedding_handle := by
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [Fin.append_left]
      exact hη i
    · rw [Fin.append_right]
      exact hη' j
  mem_boundary := by
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [Fin.append_left]
      exact hN i
    · rw [Fin.append_right]
      exact hN' j
  glue := by
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [Fin.append_left, Fin.append_left]
      exact hg i
    · rw [Fin.append_right, Fin.append_right]
      exact hg' j
  norm_eq_one := by
    refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [Fin.append_left]
      exact h1 i
    · rw [Fin.append_right]
      exact h1' j
  disjoint := by
    refine Fin.addCases (fun i => Fin.addCases (fun j hij => ?_) fun j _ => ?_) fun i =>
      Fin.addCases (fun j _ => ?_) fun j hij => ?_
    · simp only [Fin.append_left]
      exact hd fun he => hij (congrArg _ he)
    · simp only [Fin.append_left, Fin.append_right]
      exact hdd i j
    · simp only [Fin.append_left, Fin.append_right]
      exact (hdd j i).symm
    · simp only [Fin.append_right]
      exact hd' fun he => hij (congrArg _ he)
  union := by
    refine eq_univ_of_forall fun x => ?_
    rcases hu x with hx | ⟨i, hx⟩ | ⟨j, hx⟩
    · exact Or.inl hx
    · exact Or.inr (mem_iUnion.2 ⟨Fin.castAdd n i, by rwa [Fin.append_left]⟩)
    · exact Or.inr (mem_iUnion.2 ⟨Fin.natAdd m j, by rwa [Fin.append_right]⟩)

omit [TopologicalSpace B] [TopologicalSpace X] in
/-- The boundary after attaching handles, in terms of the images of the handles. -/
theorem newBoundary_eq (hb : Injective b)
    (hg : ∀ i (x : sphere (0 : V) 1) y, η i (⟨x, sphere_subset_closedBall x.2⟩, y) = b (φ i (x, y)))
    (h1 : ∀ i p z, η i p = b z → ‖(p.1 : V)‖ = 1) :
    newBoundary φ b η N =
      (b '' N \ ⋃ i, η i '' {p | ‖(p.2 : W)‖ < 1}) ∪ ⋃ i, η i '' {p | ‖(p.2 : W)‖ = 1} := by
  refine congrArg (· ∪ _) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨z, ⟨hz, hno⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, fun h => hno ?_⟩
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
    refine mem_iUnion.2 ⟨i, (⟨p.1, mem_sphere_zero_iff_norm.2 (h1 i p z he)⟩, p.2), hp, hb ?_⟩
    rw [← hg, ← he]
  · rintro _ ⟨⟨z, hz, rfl⟩, hno⟩
    refine ⟨z, ⟨hz, fun h => hno ?_⟩, rfl⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, _, hp, hg i p.1 p.2⟩

end Published2.HandleAttachment
