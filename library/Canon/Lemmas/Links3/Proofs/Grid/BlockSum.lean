import Canon.Lemmas.Grid.Torsion.BlockSum
import Canon.Published3.Grid.ConnectedSum

/-!
# The block sum of two grid diagrams is a connected sum

The columns of the first diagram are the first columns of the block sum and its last one, those of
the second diagram are the last columns.  The common square is the square of the last column in the
top row of the first diagram.
-/

namespace Published3.Links.GridBlockSum

open Fin Grid.Diagram

variable {o k : ℕ} {G₁ : Grid.Diagram (o + 1)} {G₂ : Grid.Diagram (k + 1)}

/-- The permutations of the block sum are those of a connected sum. -/
theorem isConnectedSum_blockO (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight)
    (h : ∀ i, blockO G₁ G₂ i ≠ blockX G₁ G₂ i) :
    Published3.Grid.IsConnectedSum G₁ G₂ ⟨blockO G₁ G₂, blockX G₁ G₂, h⟩ := by
  obtain ⟨l, hl⟩ : ∃ l : Fin k, (l : ℕ) + 1 = k :=
    ⟨⟨k - 1, by have := h₂.k_ne_zero; omega⟩, by have := h₂.k_ne_zero; simp only; omega⟩
  have hls : l.succ = last k := Fin.ext hl
  have hO := h₂.O_mul_swap_zero
  let c₁ : Fin (o + 1) → Fin (o + 1 + k) :=
    fun a => if a = last o then blockTop o k else castAdd k a
  have hlast : c₁ (last o) = blockTop o k := if_pos rfl
  have hne {a : Fin (o + 1)} (ha : a ≠ last o) : c₁ a = castAdd k a := if_neg ha
  have hc₁ : StrictMono c₁ := by
    intro a b hab
    rw [hne (hab.trans_le (le_last b)).ne]
    by_cases hb : b = last o
    · rw [hb, hlast, lt_def, val_castAdd, val_blockTop]
      have := hab.trans_le (le_last b)
      rw [lt_def, val_last] at this
      omega
    · rw [hne hb]
      exact hab
  let c₂ : Fin (k + 1) → Fin (o + 1 + k) :=
    Fin.cases (castAdd k (last o)) fun j => natAdd (o + 1) j
  have hv (b : Fin (k + 1)) : (c₂ b : ℕ) = o + b := by
    induction b using Fin.cases with
    | zero => rfl
    | succ j => exact (Nat.add_assoc o 1 j).trans (congrArg (o + ·) (Nat.add_comm 1 j))
  have hc₂ : StrictMono c₂ := fun a b hab => by
    rw [lt_def, hv, hv]
    exact Nat.add_lt_add_left hab o
  refine ⟨by omega, OrderEmbedding.ofStrictMono c₁ hc₁, OrderEmbedding.ofStrictMono c₂ hc₂,
    last o, last k, fun a b => ?_, ?_, ?_, fun a => ?_, fun a ha => ?_, fun b => ?_, fun b hb => ?_⟩
  · change c₁ a = c₂ b ↔ _
    rw [Fin.ext_iff, hv, Fin.ext_iff (b := last k), val_last]
    by_cases ha : a = last o
    · rw [ha, hlast, val_blockTop]
      simp [eq_comm]
    · rw [hne ha, val_castAdd]
      have := (le_last a).lt_of_ne ha
      rw [lt_def, val_last] at this
      exact iff_of_false (by omega) fun h => ha h.1
  · rw [h₁, val_last]
  · rw [h₂.2.2]
    rfl
  · change ((blockO G₁ G₂ (c₁ a) : Fin _) : ℕ) = _
    by_cases ha : a = last o
    · rw [ha, hlast, blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_right, blockPerm_castAdd,
        val_castAdd]
    · rw [hne ha, blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (fun h => ha (castAdd_injective _ _ h))
        (by rw [blockTop_eq_natAdd hl]; exact (castAdd_lt_natAdd _ _).ne), blockPerm_castAdd,
        val_castAdd]
  · change ((blockX G₁ G₂ (c₁ a) : Fin _) : ℕ) = _
    rw [hne ha, blockX, blockPerm_castAdd, val_castAdd]
  · change ((blockX G₁ G₂ (c₂ b) : Fin _) : ℕ) + 1 = _
    induction b using Fin.cases with
    | zero =>
      change ((blockX G₁ G₂ (castAdd k (last o)) : Fin _) : ℕ) + 1 = _
      rw [blockX, blockPerm_castAdd, val_castAdd, h₁, h₂.1]
      rfl
    | succ j =>
      change ((blockX G₁ G₂ (natAdd (o + 1) j) : Fin _) : ℕ) + 1 = _
      rw [blockX, blockPerm_natAdd, val_natAdd, ← succ_tailPerm _ h₂.1, val_succ, Nat.add_assoc]
  · change ((blockO G₁ G₂ (c₂ b) : Fin _) : ℕ) + 1 = _
    induction b using Fin.cases with
    | zero =>
      change ((blockO G₁ G₂ (castAdd k (last o)) : Fin _) : ℕ) + 1 = _
      have h0 := succ_tailPerm _ hO l
      rw [hls, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at h0
      rw [blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_left, blockTop_eq_natAdd hl,
        blockPerm_natAdd, val_natAdd, ← h0, val_succ, Nat.add_assoc]
    | succ j =>
      change ((blockO G₁ G₂ (natAdd (o + 1) j) : Fin _) : ℕ) + 1 = _
      have h0 := succ_tailPerm _ hO j
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (succ_ne_zero j) hb] at h0
      rw [blockO, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (castAdd_lt_natAdd _ _).ne'
        (by
          rw [blockTop_eq_natAdd hl]
          exact fun h => hb (by rw [natAdd_injective _ _ h, hls])),
        blockPerm_natAdd, val_natAdd, ← h0, val_succ, Nat.add_assoc]

/-- **The block sum** of two diagrams in normal form is a connected sum of them. -/
theorem isConnectedSum_blockSum (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight) :
    Published3.Grid.IsConnectedSum G₁ G₂ (blockSum G₁ h₂) :=
  isConnectedSum_blockO h₁ h₂ _

end Published3.Links.GridBlockSum
