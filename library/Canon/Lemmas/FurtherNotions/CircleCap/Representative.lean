/-
Changes of representative of a surface that keep the slots.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.ChainRules
import Canon.Lemmas.FurtherTheory.Costello.StableBasis
import Canon.Lemmas.FurtherNotions.CircleCap.Slots

/-!
# Representatives of a surface

A surface is a list of items up to their order, rotation of the discs and reversal of the edges.
Such a change keeps the two permutations of the slots, and the chain up to sign.

## Main definitions

* `FurtherNotions.CircleCap.IsSame`: two representatives of one surface.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem FurtherTheory.Costello

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

variable (K d) in
/-- `l'` is the nodal surface `l`, with its items in another order, discs rotated and edges
reversed. -/
structure IsSame (l l' : CellList α β) : Prop where
  left : l.IsNodal
  right : l'.IsNodal
  isStable_iff : l.IsStable ↔ l'.IsStable
  length_eq : l'.length = l.length
  next_eq : l'.next = l.next
  opposite_eq : l'.opposite = l.opposite
  openOut_mem_iff : ∀ o s, openOut o s ∈ l ↔ openOut o s ∈ l'
  openIn_mem_iff : ∀ o s, openIn o s ∈ l ↔ openIn o s ∈ l'
  chainClass_eq : ∃ u : ℤˣ, chainClass K d l = ((u : ℤ) : K) • chainClass K d l'

namespace IsSame

variable {l l' l'' pre post : CellList α β}

theorem symm (h : IsSame K d l l') : IsSame K d l' l where
  left := h.right
  right := h.left
  isStable_iff := h.isStable_iff.symm
  length_eq := h.length_eq.symm
  next_eq := h.next_eq.symm
  opposite_eq := h.opposite_eq.symm
  openOut_mem_iff o s := (h.openOut_mem_iff o s).symm
  openIn_mem_iff o s := (h.openIn_mem_iff o s).symm
  chainClass_eq := by
    obtain ⟨u, hu⟩ := h.chainClass_eq
    exact ⟨u, by rw [hu, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, Int.cast_one, chains_one_smul]⟩

theorem trans (h : IsSame K d l l') (h' : IsSame K d l' l'') : IsSame K d l l'' where
  left := h.left
  right := h'.right
  isStable_iff := h.isStable_iff.trans h'.isStable_iff
  length_eq := h'.length_eq.trans h.length_eq
  next_eq := h'.next_eq.trans h.next_eq
  opposite_eq := h'.opposite_eq.trans h.opposite_eq
  openOut_mem_iff o s := (h.openOut_mem_iff o s).trans (h'.openOut_mem_iff o s)
  openIn_mem_iff o s := (h.openIn_mem_iff o s).trans (h'.openIn_mem_iff o s)
  chainClass_eq := by
    obtain ⟨u, hu⟩ := h.chainClass_eq
    obtain ⟨v, hv⟩ := h'.chainClass_eq
    exact ⟨u * v, by rw [hu, hv, chains_smul_smul, Units.val_mul, Int.cast_mul]⟩

/-- A change of representative keeps stability. -/
theorem isStable_iff_of_alike (hl : l.IsNodal) (hl' : l'.IsNodal) (h : Alike ℤ d l l')
    (h' : Alike ℤ d l' l) : l.IsStable ↔ l'.IsStable := by
  rw [FurtherTheory.Costello.isStable_iff hl, FurtherTheory.Costello.isStable_iff hl',
    h.exists_isLoose_iff h']

/-- The order of the items. -/
theorem perm (hl : l.IsNodal) (p : l.Perm l') : IsSame K d l l' where
  left := hl
  right := hl.of_perm p
  isStable_iff := isStable_iff_of_alike hl (hl.of_perm p) (d := d) (.perm p) (.perm p.symm)
  length_eq := p.length_eq.symm
  next_eq := by
    rw [CellList.next_eq, CellList.next_eq]
    exact prod_formPerm_perm (p.symm.map _)
      (CellList.slots_eq_flatten l' ▸ (hl.of_perm p).nodup_slots)
  opposite_eq := by
    rw [CellList.opposite_eq, CellList.opposite_eq]
    exact prod_formPerm_perm (p.symm.map _) (hl.of_perm p).nodup_ends
  openOut_mem_iff _ _ := p.mem_iff
  openIn_mem_iff _ _ := p.mem_iff
  chainClass_eq := exists_chainClass_perm p []

/-- Rotating a disc. -/
theorem rotate {v v' : List (ℕ × Option L)}
    (hl : CellList.IsNodal (pre ++ disc (v ++ v') :: post)) :
    IsSame K d (pre ++ disc (v ++ v') :: post) (pre ++ disc (v' ++ v) :: post) where
  left := hl
  right := hl.rotate_append
  isStable_iff := isStable_iff_of_alike hl hl.rotate_append (d := d)
    (.rotate_append pre post v v') (.rotate_append pre post v' v)
  length_eq := by simp
  next_eq := by
    have hn : ((v' ++ v).map Prod.fst).Nodup :=
      nodup_word hl.rotate_append (x := disc (v' ++ v)) (by simp)
    have := List.formPerm_eq_of_isRotated hn ((List.isRotated_append (l := v') (l' := v)).map _)
    simp only [CellList.next, nextSlot, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons, word] at this ⊢
    rw [this]
  opposite_eq := by simp [CellList.opposite, oppositeEnd, CellItem.flip]
  openOut_mem_iff o s := by simp
  openIn_mem_iff o s := by simp
  chainClass_eq := by
    induction v generalizing v' with
    | nil => exact ⟨1, by simp [chains_one_smul]⟩
    | cons q v ih =>
      obtain ⟨u, hu⟩ := ih (v' := v' ++ [q]) (by simpa using hl.rotate)
      refine ⟨(((q :: (v ++ v')).length - 3 : ℕ) : ℤ).negOnePow * u, ?_⟩
      rw [List.cons_append, chainClass_rotate]
      rw [List.append_assoc, hu, List.append_assoc, chains_smul_smul, Units.val_mul, Int.cast_mul]
      rfl

/-- Reversing an edge. -/
theorem reverse {a b : ℕ} (hl : CellList.IsNodal (pre ++ edge a b :: post)) :
    IsSame K d (pre ++ edge a b :: post) (pre ++ edge b a :: post) where
  left := hl
  right := hl.reverse
  isStable_iff := isStable_iff_of_alike hl hl.reverse (d := d) (.reverse pre post a b)
    (.reverse pre post b a)
  length_eq := by simp
  next_eq := by simp [CellList.next, nextSlot, word]
  opposite_eq := by simp [CellList.opposite, oppositeEnd, CellItem.flip, Equiv.swap_comm]
  openOut_mem_iff o s := by simp
  openIn_mem_iff o s := by simp
  chainClass_eq := ⟨d.negOnePow, chainClass_reverse pre post a b⟩

end IsSame

end FurtherNotions.CircleCap
