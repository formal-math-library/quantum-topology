/-
Two lists of all the elements of a type differ by a permutation.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.NodupEquivFin
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Lists of all the elements of a type

A list without repetition in which every element of a type occurs is a linear order on the
type.  Two such lists differ by exactly one permutation of the type, applied entry by entry.
Moving the first entry of a list to the end is the cyclic permutation of its entries, of sign
`-1` to the number of the other entries.
-/

namespace KhovanovB

/-- Two lists without repetition of all the elements of a type have the same length. -/
theorem length_eq_of_nodup_of_forall_mem {α : Type*} [DecidableEq α] {l l' : List α}
    (h : l.Nodup) (h' : l'.Nodup) (hl : ∀ a, a ∈ l) (hl' : ∀ a, a ∈ l') :
    l.length = l'.length :=
  Fin.equiv_iff_eq.1
    ⟨(h.getEquivOfForallMemList l hl).trans (h'.getEquivOfForallMemList l' hl').symm⟩

/-- Two lists without repetition of all the elements of a type differ by a permutation of the
type, applied entry by entry. -/
theorem exists_perm_map_eq {α : Type*} [DecidableEq α] {l l' : List α} (h : l.Nodup)
    (h' : l'.Nodup) (hl : ∀ a, a ∈ l) (hl' : ∀ a, a ∈ l') :
    ∃ σ : Equiv.Perm α, l' = l.map σ := by
  have hlen := length_eq_of_nodup_of_forall_mem h h' hl hl'
  refine ⟨(h.getEquivOfForallMemList l hl).symm.trans
    ((finCongr hlen).trans (h'.getEquivOfForallMemList l' hl')), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have h3 : i < l.length := by simpa using h2
  have e : (h.getEquivOfForallMemList l hl).symm l[i] = ⟨i, h3⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  simp [e]

/-- A permutation is determined by the list that it makes of a list of all the elements of the
type. -/
theorem perm_eq_of_map_eq {α : Type*} {l : List α} (hl : ∀ a, a ∈ l) {σ τ : Equiv.Perm α}
    (h : l.map σ = l.map τ) : σ = τ :=
  Equiv.ext fun a => List.map_inj_left.1 h a (hl a)

/-- Two lists without repetition of all the elements of a type differ by exactly one
permutation of the type, applied entry by entry. -/
theorem existsUnique_perm_map_eq {α : Type*} [DecidableEq α]
    (x y : {l : List α // l.Nodup ∧ ∀ a, a ∈ l}) : ∃! σ : Equiv.Perm α, y.1 = x.1.map σ := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq x.2.1 y.2.1 x.2.2 y.2.2
  exact ⟨σ, hσ, fun τ hτ => perm_eq_of_map_eq x.2.2 (hτ.symm.trans hσ)⟩

/-- The sign of a list `y` without repetition of all the elements of a finite type with respect
to another one `x`: the sign of the permutation that carries `x` to `y`. -/
noncomputable def relSign {α : Type*} [DecidableEq α] [Fintype α]
    (x y : {l : List α // l.Nodup ∧ ∀ a, a ∈ l}) : ℤˣ :=
  Equiv.Perm.sign (existsUnique_perm_map_eq x y).choose

/-- The sign of `y` with respect to `x` is the sign of any permutation that carries `x` to
`y`. -/
theorem relSign_eq {α : Type*} [DecidableEq α] [Fintype α]
    (x y : {l : List α // l.Nodup ∧ ∀ a, a ∈ l}) (σ : Equiv.Perm α) (h : y.1 = x.1.map σ) :
    relSign x y = Equiv.Perm.sign σ := by
  unfold relSign
  rw [(existsUnique_perm_map_eq x y).choose_spec.2 σ h]

/-- The signs with respect to a fixed list are multiplicative. -/
theorem relSign_mul {α : Type*} [DecidableEq α] [Fintype α]
    (x₀ x y : {l : List α // l.Nodup ∧ ∀ a, a ∈ l}) (σ : Equiv.Perm α) (h : y.1 = x.1.map σ) :
    relSign x₀ y = Equiv.Perm.sign σ * relSign x₀ x := by
  obtain ⟨τ, hτ, -⟩ := existsUnique_perm_map_eq x₀ x
  rw [relSign_eq x₀ x τ hτ, relSign_eq x₀ y (τ.trans σ) (by rw [h, hτ, List.map_map]; rfl),
    Equiv.Perm.sign_trans]

/-- The cyclic permutation of the entries of a list without repetition carries the list to the
list with its first entry moved to the end. -/
theorem map_formPerm_eq_rotate {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) :
    l.map l.formPerm = l.rotate 1 := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.formPerm_apply_getElem _ h, List.getElem_rotate]

/-- The cyclic permutation of the entries of a list without repetition has the sign `-1` to the
number of entries but one. -/
theorem sign_formPerm {α : Type*} [DecidableEq α] [Fintype α] {l : List α} (h : l.Nodup)
    (hne : l ≠ []) : Equiv.Perm.sign l.formPerm = (-1) ^ (l.length - 1) := by
  match l, h, hne with
  | [a], _, _ => simp
  | a :: b :: l, h, _ =>
    rw [(List.isCycle_formPerm h (by simp)).sign,
      List.support_formPerm_of_nodup _ h (by simp), List.toFinset_card_of_nodup h]
    simp [pow_succ]

end KhovanovB
