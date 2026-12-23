/-
The value of a colouring on a path that stays away from a move.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.PathValue
import Canon.Lemmas.LinkHomotopy.Colouring.Step

/-!
# The value on a path away from a move

A move has a new colouring with the same value on every path that misses the link and the tile.

## Main results

* `LinkHomotopy.Colouring.exists_move_pathValue`: the new colouring and the equality of values.
-/

open Set
open scoped unitInterval

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type*} [Group G] {ι : Type*} [Finite ι] [DecidableEq ι]
variable {A : ι → Subgroup G}

omit [NormedSpace ℝ E] [DecidableEq ι] in
/-- The complement of a link is open. -/
theorem isOpen_compl_components {X : ι → Set E} (hX : ∀ j, IsClosed (X j)) :
    IsOpen (⋃ j, X j)ᶜ :=
  (isClosed_iUnion_of_finite hX).isOpen_compl

/-- A colouring before a move gives one after it with the same values on paths that miss both
links and the tile, and on segments that miss the old link and the tile. -/
theorem Colouring.exists_move_pathValue [∀ j, (A j).Normal]
    (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b) {S : Sweep E} {i : ι} {X X' : ι → Set E}
    (C : Colouring A X) (M : IsMove S i X X') :
    ∃ C' : Colouring A X',
      (∀ x y, segment ℝ x y ⊆ (⋃ j, X j)ᶜ → segment ℝ x y ⊆ S.tileᶜ →
        C'.value x y = C.value x y) ∧
      ∀ {a b : E} (γ : Path a b), (∀ t, γ t ∈ (⋃ j, X j)ᶜ) → (∀ t, γ t ∈ (⋃ j, X' j)ᶜ) →
        (∀ t, γ t ∉ S.tile) →
        pathValue C'.value a b γ = pathValue C.value a b γ := by
  obtain ⟨C', hC'⟩ := C.exists_move hA M
  have hU₀ : ∀ Z : ι → Set E, (⋃ j, Z j) = otherComponents Z (∅ : Finset ι) := fun Z => by
    simp [otherComponents]
  have hseg : ∀ x y, segment ℝ x y ⊆ (⋃ j, X j)ᶜ → segment ℝ x y ⊆ S.tileᶜ →
      C'.value x y = C.value x y := fun x y h₀ h₁ => by
    simp only [Colouring.value]
    rw [hC' ∅ x y (hU₀ X ▸ h₀) h₁]
  refine ⟨C', hseg, fun {a b} γ hγ₀ hγ' hγ₁ => ?_⟩
  have hclosed' : ∀ j, IsClosed (X' j) := fun j => by
    by_cases h : j = i
    · exact h ▸ M.isClosed'
    · exact (M.eq_of_ne j h).symm ▸ M.isClosed j
  have hV : IsOpen ((⋃ j, X' j)ᶜ ∩ ((⋃ j, X j)ᶜ ∩ S.tileᶜ)) :=
    (isOpen_compl_components hclosed').inter
      ((isOpen_compl_components M.isClosed).inter S.isClosed_tile.isOpen_compl)
  exact (C'.isFlatOn_value.mono inter_subset_left).map_pathValue hV C.isFlatOn_value
    (isOpen_compl_components M.isClosed) (inter_subset_right.trans inter_subset_left)
    (MonoidHom.id G)
    (fun x y h => hseg x y (h.trans (inter_subset_right.trans inter_subset_left))
      (h.trans (inter_subset_right.trans inter_subset_right))) γ
    fun t => ⟨hγ' t, hγ₀ t, hγ₁ t⟩

end LinkHomotopy
