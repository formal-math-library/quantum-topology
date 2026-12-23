import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.RegularTransfer
import Mathlib.Data.Matrix.Block

/-!
# Runs of mutations in separate blocks

A quiver made of blocks without arrows between them is mutated block by block, and glued vertices
of different blocks never spoil coherence.

## Main statements

* `GarsideBaxter.DonaldsonThomas.foldl_blockList`: the matrix after runs in several blocks.
* `GarsideBaxter.DonaldsonThomas.xMutationRun_blockList`: the coordinates.
* `GarsideBaxter.DonaldsonThomas.IsRegularRun.of_blockList`: regularity in each block.
* `GarsideBaxter.DonaldsonThomas.isCoherentRun_blockDiagonal`: coherence.
-/

open Cluster Matrix Function

namespace GarsideBaxter.DonaldsonThomas

variable {F V : Type*} [DecidableEq F] [DecidableEq V] {K : Type*} [Field K]

/-- A mutation stays in its block. -/
theorem matrixMutation_blockDiagonal (M : F → Matrix V V ℤ) (k : V) (f : F) :
    matrixMutation id (blockDiagonal M) (k, f) =
      blockDiagonal (update M f (matrixMutation id (M f) k)) := by
  ext ⟨a, g⟩ ⟨b, h⟩
  simp only [matrixMutation, id, of_apply, blockDiagonal_apply, Prod.mk.injEq]
  by_cases hgh : g = h
  · subst hgh
    by_cases hgf : g = f
    · subst hgf
      simp
    · simp [hgf, Ne.symm hgf]
  · by_cases hgf : g = f
    · subst hgf
      simp [hgh, Ne.symm hgh]
    · simp [hgh, hgf]

/-- The coordinates after a mutation in one block. -/
theorem xMutationValue_blockDiagonal (M : F → Matrix V V ℤ) (k : V) (f : F) (y : F → V → K) :
    xMutationValue (blockDiagonal M) (k, f) (fun q => y q.2 q.1) =
      fun q => update y f (xMutationValue (M f) k (y f)) q.2 q.1 := by
  funext ⟨a, g⟩
  by_cases hgf : g = f
  · subst hgf
    simp [xMutationValue]
  · simp [xMutationValue, hgf, blockDiagonal_apply_ne]

/-- The matrix after a run in one block. -/
theorem foldl_block (ks : List V) (f : F) :
    ∀ M : F → Matrix V V ℤ,
      (ks.map fun k => (k, f)).foldl (matrixMutation id) (blockDiagonal M) =
        blockDiagonal (update M f (ks.foldl (matrixMutation id) (M f))) := by
  induction ks with
  | nil => exact fun M => by simp
  | cons k ks ih => exact fun M => by simp [matrixMutation_blockDiagonal, ih]

/-- The coordinates after a run in one block. -/
theorem xMutationRun_block (ks : List V) (f : F) :
    ∀ (M : F → Matrix V V ℤ) (y : F → V → K),
      xMutationRun (blockDiagonal M) (ks.map fun k => (k, f)) (fun q => y q.2 q.1) =
        fun q => update y f (xMutationRun (M f) ks (y f)) q.2 q.1 := by
  induction ks with
  | nil => exact fun M y => by simp [xMutationRun]
  | cons k ks ih =>
    intro M y
    rw [List.map_cons, xMutationRun, xMutationRun, xMutationValue_blockDiagonal,
      matrixMutation_blockDiagonal, ih]
    simp

/-- Regularity of a run in one block. -/
theorem isRegularRun_block (ks : List V) (f : F) :
    ∀ (M : F → Matrix V V ℤ) (y : F → V → K),
      IsRegularRun (blockDiagonal M) (ks.map fun k => (k, f)) (fun q => y q.2 q.1) ↔
        IsRegularRun (M f) ks (y f) := by
  induction ks with
  | nil => exact fun M y => Iff.rfl
  | cons k ks ih =>
    intro M y
    rw [List.map_cons, IsRegularRun, IsRegularRun, xMutationValue_blockDiagonal,
      matrixMutation_blockDiagonal, ih]
    simp

/-- The list of one run in each of the blocks of `L`. -/
def blockList (ks : List V) (L : List F) : List (V × F) :=
  L.flatMap fun f => ks.map fun k => (k, f)

/-- The matrix after runs in several blocks. -/
theorem foldl_blockList (ks : List V) {L : List F} (hL : L.Nodup) :
    ∀ M : F → Matrix V V ℤ, (blockList ks L).foldl (matrixMutation id) (blockDiagonal M) =
      blockDiagonal fun g => if g ∈ L then ks.foldl (matrixMutation id) (M g) else M g := by
  induction L with
  | nil => exact fun M => by simp [blockList]
  | cons f L ih =>
    intro M
    obtain ⟨hf, hL⟩ := List.nodup_cons.1 hL
    rw [blockList, List.flatMap_cons, List.foldl_append, foldl_block, ← blockList, ih hL]
    congr 1
    funext g
    by_cases hg : g = f
    · subst hg
      simp [hf]
    · simp [hg]

/-- The coordinates after runs in several blocks. -/
theorem xMutationRun_blockList (ks : List V) {L : List F} (hL : L.Nodup) :
    ∀ (M : F → Matrix V V ℤ) (y : F → V → K),
      xMutationRun (blockDiagonal M) (blockList ks L) (fun q => y q.2 q.1) =
        fun q => if q.2 ∈ L then xMutationRun (M q.2) ks (y q.2) q.1 else y q.2 q.1 := by
  induction L with
  | nil => exact fun M y => by simp [blockList, xMutationRun]
  | cons f L ih =>
    intro M y
    obtain ⟨hf, hL⟩ := List.nodup_cons.1 hL
    rw [blockList, List.flatMap_cons, xMutationRun_append, xMutationRun_block, foldl_block,
      ← blockList, ih hL]
    funext ⟨a, g⟩
    by_cases hg : g = f
    · subst hg
      simp [hf]
    · simp [hg]

/-- A run that is regular in several blocks is regular in each. -/
theorem IsRegularRun.of_blockList (ks : List V) {L : List F} (hL : L.Nodup) :
    ∀ {M : F → Matrix V V ℤ} {y : F → V → K},
      IsRegularRun (blockDiagonal M) (blockList ks L) (fun q => y q.2 q.1) →
        ∀ g ∈ L, IsRegularRun (M g) ks (y g) := by
  induction L with
  | nil => exact fun _ _ h => absurd h List.not_mem_nil
  | cons f L ih =>
    intro M y h g hg
    obtain ⟨hf, hL⟩ := List.nodup_cons.1 hL
    rw [blockList, List.flatMap_cons, isRegularRun_append, isRegularRun_block, xMutationRun_block,
      foldl_block, ← blockList] at h
    rcases List.mem_cons.1 hg with rfl | hg'
    · exact h.1
    · have hne : g ≠ f := fun e => hf (e ▸ hg')
      simpa [hne] using ih hL h.2 g hg'

/-- **Blocks are coherent** for every gluing that is injective on each of them. -/
theorem isCoherentRun_blockDiagonal {J : Type*} {g : V × F → J}
    (hg : ∀ f, Injective fun a => g (a, f)) :
    ∀ (ks : List (V × F)) (M : F → Matrix V V ℤ), IsCoherentRun g (blockDiagonal M) ks := by
  intro ks
  induction ks with
  | nil => exact fun _ => trivial
  | cons k ks ih =>
    obtain ⟨k, f⟩ := k
    refine fun M => ⟨?_, matrixMutation_blockDiagonal M k f ▸ ih _⟩
    rintro ⟨a, h⟩ ⟨b, h'⟩ e
    simp only [blockDiagonal_apply]
    rcases eq_or_ne h f with rfl | hh
    · rcases eq_or_ne h' h with rfl | hh'
      · obtain rfl : a = b := hg h' e
        exact ⟨mul_self_nonneg _, mul_self_nonneg _⟩
      · simp [hh', hh'.symm]
    · simp [hh, hh.symm]

end GarsideBaxter.DonaldsonThomas
