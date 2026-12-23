import Canon.Lemmas.Cluster.MutationFinite.Extension.Decomposable
import Canon.Lemmas.Links3.Proofs.Cluster.BlockDecomposition

/-!
# Block decompositions away from a vertex

The proof decomposes a matrix away from a vertex `v` without restricting it: the blocks avoid `v`,
and the entries in the row and in the column of `v` are free.  These are the block decompositions of
the quiver on the other vertices.
-/

namespace Published3.Links.BlockDecomposition

open Published3.Cluster (IsBlockDecomposition)
open Cluster.Quiv (IsDecomposition IsDecompositionOff blockSum_map slotSum_map)

variable {V : Type*} [DecidableEq V] {L : List (Cluster.Quiv.Block V)} {A : Matrix V V ℤ} {v : V}

omit [DecidableEq V] in
/-- Blocks that avoid a vertex are blocks on the other vertices. -/
theorem exists_map_eq (h : ∀ b ∈ L, v ∉ b.vert) :
    ∃ L₀ : List (Cluster.Quiv.Block {x // x ≠ v}), L₀.map (.map Subtype.val) = L := by
  have : L ∈ Set.range (List.map (Cluster.Quiv.Block.map (Subtype.val : {x // x ≠ v} → V))) := by
    rw [Set.range_list_map]
    exact fun b hb => ⟨⟨b.kind, b.vert.attach.map fun x => ⟨x.1, fun e => h b hb (e ▸ x.2)⟩⟩, by
      simp [Cluster.Quiv.Block.map, Function.comp_def]⟩
  exact this

/-- Blocks decompose a matrix away from a vertex if and only if they come from a decomposition of
the matrix on the other vertices. -/
theorem isDecompositionOff_iff_exists : IsDecompositionOff L A v ↔
    ∃ L₀ : List (Cluster.Quiv.Block {x // x ≠ v}), L₀.map (.map Subtype.val) = L ∧
      IsDecomposition L₀ (A.submatrix Subtype.val Subtype.val) := by
  constructor
  · intro h
    obtain ⟨L₀, rfl⟩ := exists_map_eq h.avoid
    have key (i : {x // x ≠ v}) : ∀ b ∈ L₀, ∀ x ∈ b.vert, x.1 = i.1 → x = i :=
      fun _ _ x _ e => Subtype.ext e
    refine ⟨L₀, rfl, fun b hb => ?_, fun x => ?_, fun i j => ?_⟩
    · have := h.valid _ (List.mem_map_of_mem hb)
      exact ⟨by simpa [Cluster.Quiv.Block.map] using this.1, this.2.of_map _⟩
    · rw [← slotSum_map L₀ (f := Subtype.val) (key x)]
      exact h.slots_le _
    · rw [← blockSum_map L₀ (f := Subtype.val) (key i) (key j)]
      exact h.sum_eq _ _ i.2 j.2
  · rintro ⟨L₀, rfl, h⟩
    exact .of_subtype h

/-- The decompositions of a matrix away from a vertex `v` are the official block decompositions of
the quiver on the other vertices. -/
theorem isDecompositionOff_iff : IsDecompositionOff L A v ↔
    ∃ (n : ℕ) (B : Fin n → Cluster.Block {x // x ≠ v}),
      L = List.ofFn (fun i => (toQuiv (B i)).map Subtype.val) ∧
        IsBlockDecomposition B (A.submatrix Subtype.val Subtype.val) := by
  rw [isDecompositionOff_iff_exists]
  constructor
  · rintro ⟨L₀, rfl, h⟩
    choose B hB using fun i : Fin L₀.length => exists_toQuiv (h.valid L₀[i] (List.getElem_mem _))
    refine ⟨L₀.length, B, ?_, (isDecomposition_iff B _).1 ?_⟩
    · simp only [hB]
      exact List.ext_getElem (by simp) (by simp)
    · simp only [hB]
      simpa using h
  · rintro ⟨n, B, rfl, h⟩
    exact ⟨_, by rw [List.map_ofFn]; rfl, (isDecomposition_iff B _).2 h⟩

end Published3.Links.BlockDecomposition
