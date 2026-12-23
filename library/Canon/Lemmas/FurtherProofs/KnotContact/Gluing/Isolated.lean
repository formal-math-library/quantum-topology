/-
Rigid discs are isolated up to the symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ArcOfCoordinates

/-!
# Rigid discs are isolated

## Main results

* `KnotContact.Gluing.HasCoordinates.eventually_isMoved`: if a disc has as many coordinates as there
  are symmetries, the discs near it are moved copies of it.
-/

open Filter Topology
open scoped MatrixGroups

namespace KnotContact.Gluing

/-- **Rigid discs are isolated.**  If the maps in `A` near `u` have as many dimensions as the
symmetries, they are moved copies of `u`. -/
theorem HasCoordinates.eventually_isMoved {S : Subgroup ℝˣ} {A : Set HalfMap} {u : HalfMap} {n : ℕ}
    (h : HasCoordinates A u n) (hn : S = ⊥ ∧ n = 2 ∨ S = Units.posSubgroup ℝ ∧ n = 3)
    (hmove : ∀ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ S → g 1 0 = 0 → ∀ v ∈ A, HalfMap.move g c v ∈ A)
    (hfree : ∀ a b c : ℝ, (S = ⊥ → c = 0) → u.symmetryField a b c = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ∀ᶠ v in 𝓝[A] u, HalfMap.IsMoved S u v := by
  obtain ⟨γ, rfl, -, -, -, hU⟩ := h.exists_slice (Fin 0 → ℝ) (by simpa using hn) hmove hfree
  filter_upwards [hU _ Filter.univ_mem] with v ⟨t, _, hv⟩
  rwa [Subsingleton.elim t 0] at hv

end KnotContact.Gluing
