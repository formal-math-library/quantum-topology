/-
The colourings on the far side of a vertex.
-/
import Canon.Lemmas.FoamCategories.SymModel.Colouring
import Mathlib.Data.Finset.Powerset

/-!
# The colourings on the far side of a vertex

* `FoamCat.SymModel.mergeSucc`, `FoamCat.SymModel.splitSucc`: the finitely many colourings
  beyond a merge or a split, with their characterisations.
-/

namespace FoamCat.SymModel

variable {n : ℕ}

/-- The colourings beyond a merge at the places `p`, `p + 1`. -/
def mergeSucc : ℕ → List (Finset (Fin n)) → Finset (List (Finset (Fin n)))
  | 0, A :: B :: post =>
    if Disjoint A B ∧ 0 < A.card ∧ 0 < B.card then {(A ∪ B) :: post} else ∅
  | p + 1, A :: c => (mergeSucc p c).image (A :: ·)
  | _, _ => ∅

/-- The colourings beyond a split at the place `p` with `a` pigments in the first part. -/
def splitSucc : ℕ → ℕ → List (Finset (Fin n)) → Finset (List (Finset (Fin n)))
  | 0, a, S :: post =>
    if 0 < a ∧ a < S.card then (S.powersetCard a).image fun A => A :: (S \ A) :: post else ∅
  | p + 1, a, A :: c => (splitSucc p a c).image (A :: ·)
  | _, _, _ => ∅

/-- The colourings beyond a merge are those that pass it. -/
theorem mem_mergeSucc {p : ℕ} {c c' : List (Finset (Fin n))} :
    c' ∈ mergeSucc p c ↔ MergeStep p c c' := by
  induction p generalizing c c' with
  | zero =>
    constructor
    · intro h
      match c, h with
      | A :: B :: post, h =>
        simp only [mergeSucc] at h
        split_ifs at h with hd
        · rw [Finset.mem_singleton] at h
          exact ⟨[], A, B, post, rfl, hd.1, hd.2, rfl, h⟩
        · simp at h
      | [A], h => simp [mergeSucc] at h
      | [], h => simp [mergeSucc] at h
    · rintro ⟨pre, A, B, post, hp, hd, hne, rfl, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hp
      simp [mergeSucc, hd, hne]
  | succ p ih =>
    constructor
    · intro h
      match c, h with
      | A :: c, h =>
        simp only [mergeSucc, Finset.mem_image] at h
        obtain ⟨d, hd, rfl⟩ := h
        obtain ⟨pre, B, D, post, hp, hBD, hne, rfl, rfl⟩ := ih.1 hd
        exact ⟨A :: pre, B, D, post, by simp [hp], hBD, hne, rfl, rfl⟩
      | [], h => simp [mergeSucc] at h
    · rintro ⟨pre, A, B, post, hp, hd, hne, rfl, rfl⟩
      obtain ⟨P, pre, rfl⟩ := List.exists_cons_of_length_eq_add_one hp
      simp only [List.cons_append, mergeSucc, Finset.mem_image]
      exact ⟨pre ++ [A ∪ B] ++ post,
        ih.2 ⟨pre, A, B, post, by simpa using hp, hd, hne, rfl, rfl⟩, rfl⟩

/-- The colourings beyond a split are those that pass it. -/
theorem mem_splitSucc {p a : ℕ} {c c' : List (Finset (Fin n))} :
    c' ∈ splitSucc p a c ↔ SplitStep p a c c' := by
  induction p generalizing c c' with
  | zero =>
    constructor
    · intro h
      match c, h with
      | S :: post, h =>
        simp only [splitSucc] at h
        split_ifs at h with ha
        · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 h
          rw [Finset.mem_powersetCard] at hA
          refine ⟨[], A, S \ A, post, rfl, Finset.disjoint_sdiff, ha.1, hA.2, ?_, ?_, rfl⟩
          · rw [Finset.card_sdiff_of_subset hA.1]
            omega
          · simp [Finset.union_sdiff_of_subset hA.1]
        · simp at h
      | [], h => simp [splitSucc] at h
    · rintro ⟨pre, A, B, post, hp, hd, ha, hA, hB, rfl, rfl⟩
      obtain rfl := List.length_eq_zero_iff.1 hp
      simp only [List.nil_append, List.cons_append, splitSucc]
      rw [if_pos ⟨ha, by rw [Finset.card_union_of_disjoint hd]; omega⟩, Finset.mem_image]
      exact ⟨A, Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hA⟩, by
        rw [Finset.union_sdiff_cancel_left hd]⟩
  | succ p ih =>
    constructor
    · intro h
      match c, h with
      | A :: c, h =>
        simp only [splitSucc, Finset.mem_image] at h
        obtain ⟨d, hd, rfl⟩ := h
        obtain ⟨pre, B, D, post, hp, h₁, h₂, h₃, h₄, rfl, rfl⟩ := ih.1 hd
        exact ⟨A :: pre, B, D, post, by simp [hp], h₁, h₂, h₃, h₄, rfl, rfl⟩
      | [], h => simp [splitSucc] at h
    · rintro ⟨pre, A, B, post, hp, h₁, h₂, h₃, h₄, rfl, rfl⟩
      obtain ⟨P, pre, rfl⟩ := List.exists_cons_of_length_eq_add_one hp
      simp only [List.cons_append, splitSucc, Finset.mem_image]
      exact ⟨pre ++ [A, B] ++ post,
        ih.2 ⟨pre, A, B, post, by simpa using hp, h₁, h₂, h₃, h₄, rfl, rfl⟩, by simp⟩

end FoamCat.SymModel
