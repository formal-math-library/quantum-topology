import Canon.Lemmas.BorderedFloer.Inversions
import Canon.Lemmas.Garside.Inversion
import Canon.Lemmas.Hecke.TensorAnnihilator
import Canon.Published.Young.DistinguishedCoset

/-!
# Distinguished coset representatives and row-sorted permutations

Let `r` give the row of each of the points `0, …, n`. The set
`Published.Young.distinguishedCosetReps r` consists of the elements of least length in the left
cosets of the Young subgroup of `r`. A permutation satisfies
`HeckeAlgebraB.TensorRep.IsRowSorted r` when its inverse is increasing on every row. These are the
inverses of the distinguished elements, that is, the elements of least length in the right cosets.

`HeckeAlgebraB.TensorRep.IsRowSorted` also applies to the permutations of no points, and holds for
the only one.

## Main results

* `Published.Links.DistinguishedCoset.isRowSorted_iff`: the two notions correspond to each other.
* `Published.Links.DistinguishedCoset.isRowSorted_of_fin_zero`: the case of no points.
-/

open Equiv Garside.Perm HeckeAlgebraB.TensorRep Published.Young

namespace Published.Links.DistinguishedCoset

variable {n : ℕ} {J : Type*} {r : Fin (n + 1) → J} {w : Perm (Fin (n + 1))}

/-- The length of a permutation is the number of its inversions. -/
theorem wordLength_eq_invCount (w : Perm (Fin (n + 1))) : w.wordLength = invCount w := by
  obtain ⟨l, rfl, hl⟩ := exists_isReduced w
  have hle : (wordPerm l).wordLength ≤ l.length := Nat.sInf_le ⟨l, rfl, rfl⟩
  refine le_antisymm (hle.trans hl.ge) (le_csInf ⟨_, l, rfl, rfl⟩ ?_)
  rintro _ ⟨l', rfl, hl'⟩
  exact (congrArg invCount hl').ge.trans (invCount_wordPerm_le l')

/-- A permutation becomes shorter when two of its values that are in the wrong order are
exchanged. -/
theorem wordLength_mul_swap_lt {a b : Fin (n + 1)} (hab : a < b) (h : w b < w a) :
    (w * swap a b).wordLength < w.wordLength := by
  have key (v : Perm (Fin (n + 1))) :
      v.wordLength = (BorderedFloer.inversions fun x => (v x : ℕ) + 1).card := by
    rw [wordLength_eq_invCount]
    exact congrArg Finset.card (Finset.ext fun p => by
      simp [BorderedFloer.mem_inversions, mem_inversions])
  rw [key, key]
  exact BorderedFloer.card_inversions_swap_lt (v := fun x => (w x : ℕ) + 1) (p := (a, b))
    (BorderedFloer.mem_inversions.2 ⟨hab, Nat.succ_pos _, Nat.succ_lt_succ h⟩)

/-- The inverse of a distinguished element is sorted: otherwise the element becomes shorter when two
points of one row are exchanged. -/
theorem isRowSorted_inv_of_mem (hw : w ∈ distinguishedCosetReps r) : IsRowSorted r w⁻¹ := by
  intro a b hab hr
  by_contra h
  refine (wordLength_mul_swap_lt hab
    (lt_of_le_of_ne (not_lt.1 h) fun e => hab.ne' (w.injective e))).not_ge (hw _ fun c => ?_)
  rw [swap_apply_def]
  split_ifs with h1 h2
  exacts [h1 ▸ hr.symm, h2 ▸ hr, rfl]

/-- **The two notions of a distinguished coset representative correspond to each other**: a
permutation satisfies `HeckeAlgebraB.TensorRep.IsRowSorted r` exactly when its inverse is in
`Published.Young.distinguishedCosetReps r`. -/
theorem isRowSorted_iff {π : Perm (Fin (n + 1))} :
    IsRowSorted r π ↔ π⁻¹ ∈ distinguishedCosetReps r := by
  refine ⟨fun h => ?_, fun h => inv_inv π ▸ isRowSorted_inv_of_mem h⟩
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {u : Perm (Fin (n + 1)) | ∀ a, r (u a) = r a}
    (fun u => (π⁻¹ * u).wordLength) (Set.toFinite _) ⟨1, fun _ => rfl⟩
  have hmem : π⁻¹ * u ∈ distinguishedCosetReps r := fun v hv => by
    rw [mul_assoc]
    exact hmin (u * v) fun a => (hu _).trans (hv a)
  have heq : (π⁻¹ * u)⁻¹ = π := (isRowSorted_inv_of_mem hmem).eq_of_comp_eq h <| funext fun a => by
    rw [mul_inv_rev, inv_inv]
    exact (hu _).symm.trans (congrArg r (u.apply_symm_apply (π a)))
  rwa [← heq, inv_inv]

/-- The only permutation of no points satisfies `HeckeAlgebraB.TensorRep.IsRowSorted`. -/
theorem isRowSorted_of_fin_zero (r : Fin 0 → J) (π : Perm (Fin 0)) : IsRowSorted r π :=
  fun a => a.elim0

end Published.Links.DistinguishedCoset
