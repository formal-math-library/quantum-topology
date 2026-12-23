import Canon.Lemmas.StrandChord.ClosedPlat.SlideBraid
import Canon.SymplecticKhovanov.Braid

/-!
# A braid word read on the first strands

The proofs read a word in the Artin generators of the braid group on `n` strands as a word on `N`
strands, `StrandChord.SlicedPlat.firstWord N`.  The official notion is the homomorphism
`SymplecticKhovanov.addTrivialStrands n` from the braids on `n` strands to those on `2 * n`, which
adds `n` trivial strands.

## Main results

* `mk_firstWord_eq_addTrivialStrands`: for `N = 2 * n` the word represents the image of its braid
  under the official homomorphism.
* `mk_firstWord_of_hom`, `existsUnique_hom_mk_firstWord`: for every `N ≥ n` it represents the image
  of its braid under the homomorphism that keeps the generators.
-/

open Braid StrandChord.SlicedPlat

namespace Published2.Links.FirstStrands

/-- If a homomorphism between braid groups keeps the Artin generators, then a word read on the first
strands represents the image of the braid of the word. -/
theorem mk_firstWord_of_hom {n N : ℕ} (h : n ≤ N) (φ : BraidGroup n →* BraidGroup N)
    (hφ : ∀ i : Fin (n - 1), φ (BraidGroup.σ i) = BraidGroup.σ ⟨i, by omega⟩)
    (v : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk N (FreeGroup.mk (firstWord N v)) = φ (BraidGroup.mk n (FreeGroup.mk v)) := by
  induction v with
  | nil => exact (mk_nil (N := N)).trans ((congrArg φ mk_nil).trans (map_one φ)).symm
  | cons a v ih =>
    obtain ⟨i, b⟩ := a
    have hi : letterBraid N i = φ (BraidGroup.σ i) := by
      rw [hφ, letterBraid, dif_pos (show (i : ℕ) < N - 1 by omega)]
    have ha : BraidGroup.mk n (FreeGroup.mk [(i, b)]) =
        if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹ := by
      cases b
      · exact map_inv (BraidGroup.mk n) (FreeGroup.of i)
      · rfl
    rw [mk_firstWord_cons, ih, ← List.singleton_append, mk_append, map_mul, ha]
    cases b <;> simp [hi]

/-- A word in the Artin generators of `n` strands, read by the proofs on the first of `2 * n`
strands, represents the official image of its braid, for every `n` and every word: the braid with
`n` trivial strands added. -/
theorem mk_firstWord_eq_addTrivialStrands {n : ℕ} (v : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk (2 * n) (FreeGroup.mk (firstWord (2 * n) v)) =
      SymplecticKhovanov.addTrivialStrands n (BraidGroup.mk n (FreeGroup.mk v)) :=
  mk_firstWord_of_hom (by omega) _ (fun i => BraidGroup.lift_σ _ _ _ i) v

/-- For every `N ≥ n` the word read on the first of `N` strands depends, as a braid, on the braid of
the word alone, and this is a homomorphism from the braids on `n` strands to those on `N` strands.
The official one is the case `N = 2 * n`. -/
theorem existsUnique_hom_mk_firstWord {n N : ℕ} (h : n ≤ N) :
    ∃! φ : BraidGroup n →* BraidGroup N, ∀ v : List (Fin (n - 1) × Bool),
      BraidGroup.mk N (FreeGroup.mk (firstWord N v)) =
        φ (BraidGroup.mk n (FreeGroup.mk v)) := by
  have key := mk_firstWord_of_hom h
    (BraidGroup.lift (fun i : Fin (n - 1) => BraidGroup.σ (n := N) ⟨i.val, by omega⟩)
      (fun _ _ h => BraidGroup.σ_comm h) fun _ _ h => BraidGroup.σ_braid h)
    fun i => BraidGroup.lift_σ _ _ _ i
  exact ⟨_, key, fun ψ hψ => BraidGroup.hom_ext fun i =>
    (hψ [(i, true)]).symm.trans (key [(i, true)])⟩

end Published2.Links.FirstStrands
