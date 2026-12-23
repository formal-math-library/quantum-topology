import Canon.Lemmas.StatementNotions.PLCollar.Examples

/-!
# Fields that agree on a set

Two fields agree on a set if they have the same restriction to a manifold of a given dimension that
is mapped onto the set or onto a larger one.

## Main definitions

* `PLBlob.SystemOfFields.AgreeOn S l w w' A`: the fields `w` and `w'` agree on the set `A`.

## Main results

* `PLBlob.SystemOfFields.AgreeOn.union`, `PLBlob.SystemOfFields.AgreeOn.eq`
-/

open Set PLTopology

namespace PLBlob.SystemOfFields

variable {n k l : ℕ} (S : SystemOfFields n) {W : Manifold k}

/-- The fields `w` and `w'` have the same restriction along a map of an `l`-dimensional manifold
whose image contains `A`. -/
def AgreeOn (l : ℕ) (w w' : S.Field W) (A : Set W) : Prop :=
  ∃ (Z : Manifold l) (f : Z → W) (z : S.Field Z), A ⊆ range f ∧ S.Restricts f w z ∧
    S.Restricts f w' z

variable {S} {w w' : S.Field W} {A B : Set W}

theorem AgreeOn.union (h : S.AgreeOn l w w' A) (h' : S.AgreeOn l w w' B) :
    S.AgreeOn l w w' (A ∪ B) := by
  obtain ⟨Z₁, f₁, z₁, hA, h₁, h₁'⟩ := h
  obtain ⟨Z₂, f₂, z₂, hB, h₂, h₂'⟩ := h'
  obtain ⟨Z, f, hf, H⟩ := S.exists_restricts_union f₁ f₂
  obtain ⟨z, hz⟩ := H z₁ z₂
  exact ⟨Z, f, z, hf ▸ union_subset_union hA hB, hz w h₁ h₂, hz w' h₁' h₂'⟩

/-- Fields that agree everywhere are equal. -/
theorem AgreeOn.eq (h : S.AgreeOn k w w' A) (hA : ∀ p, p ∈ A) : w = w' :=
  let ⟨_, _, _, hf, h₁, h₂⟩ := h
  S.eq_of_restricts_surjective (fun p => hf (hA p)) h₁ h₂

/-- All fields agree on the empty set. -/
theorem agreeOn_empty (w w' : S.Field W) : S.AgreeOn k w w' ∅ := by
  have h : Manifold.IsSum (isEmptyElim : Manifold.empty k → W) id :=
    ⟨isPL_of_isEmpty _, isPL_id, Function.injective_of_subsingleton _, Function.injective_id, by
      rw [range_id, range_eq_empty]
      exact isCompl_bot_top⟩
  obtain ⟨z, hz⟩ := S.exists_restricts_summand h w
  exact ⟨_, _, z, empty_subset _, hz, restricts_of_isEmpty _ w' z⟩

end PLBlob.SystemOfFields
