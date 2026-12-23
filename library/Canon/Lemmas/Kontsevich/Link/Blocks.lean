/-
Link pictures made of pictures of knots: the link picture of given blocks, and the cyclic order
of a link picture made of blocks.
-/
import Canon.Lemmas.Kontsevich.Link.Picture
import Mathlib.Algebra.BigOperators.Fin

/-!
# Link pictures made of pictures of knots

A link picture is made of pictures of knots, one for each component
(`LinkPicture.IsAssembly`), when its edges are the edges of these pictures under some numbering.
Given the pictures there is such a link picture, `LinkPicture.ofBlocks`: the edges of the first
picture come first, then those of the second one, and so on.  In a link picture made of blocks
every edge lies in the list of its component and in no other, no list repeats an edge, and the
next and the previous edge, the heights, the critical levels and the heights near the critical
points are those of the blocks.

## Main definitions

* `Kontsevich.LinkInvariance.LinkPicture.ofBlocks`: the link picture made of given pictures of
  knots, numbered block after block.

## Main statements

* `LinkPicture.ofBlocks_isAssembly`: the link picture of the blocks is made of the blocks.
* `LinkPicture.IsAssembly.nodup_order`, `LinkPicture.IsAssembly.mem_order`,
  `LinkPicture.IsAssembly.length_order`: the lists of the edges of the components.
* `LinkPicture.IsAssembly.rank_apply`, `LinkPicture.IsAssembly.succ_apply`: the place of an
  edge in the list of its component and the next edge are those of the block.
* `LinkPicture.IsAssembly.alive_iff`, `LinkPicture.IsAssembly.tipLevel_apply`,
  `LinkPicture.IsAssembly.tipHeight_apply`: heights and critical levels are those of the block.
-/

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- The number of the element after the `e`-th one in the cyclic order of `Fin c`. -/
theorem val_finRotate {c : ℕ} (e : Fin c) : (finRotate c e : ℕ) = ((e : ℕ) + 1) % c := by
  cases c with
  | zero => exact e.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with he
    · subst he
      simp
    · have h1 : (e : ℕ) ≠ n := fun h' => he (Fin.ext h')
      have h2 := e.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

namespace LinkPicture

/-- The link picture made of the pictures `P i` of knots: its edges are the edges of `P 0` in
their order, followed by those of `P 1`, and so on; an edge has the component, the direction,
the interval of heights and the positions that it has in its picture. -/
def ofBlocks (P : Fin k → Picture) : LinkPicture k where
  c := ∑ i, (P i).c
  up e := (P (finSigmaFinEquiv.symm e).1).up (finSigmaFinEquiv.symm e).2
  lo e := (P (finSigmaFinEquiv.symm e).1).lo (finSigmaFinEquiv.symm e).2
  hi e := (P (finSigmaFinEquiv.symm e).1).hi (finSigmaFinEquiv.symm e).2
  pos e := (P (finSigmaFinEquiv.symm e).1).pos (finSigmaFinEquiv.symm e).2
  comp e := (finSigmaFinEquiv.symm e).1
  order i := (List.finRange (P i).c).map fun e => finSigmaFinEquiv ⟨i, e⟩

/-- The link picture of the blocks `P i` is made of the pictures `P i`, numbered block after
block. -/
theorem ofBlocks_isAssembly (P : Fin k → Picture) :
    (ofBlocks P).IsAssembly P finSigmaFinEquiv where
  comp x := congrArg Sigma.fst (finSigmaFinEquiv.symm_apply_apply x)
  order _ := rfl
  up x := by
    change (P (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1).up
      (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2 = _
    rw [Equiv.symm_apply_apply]
  lo x := by
    change (P (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1).lo
      (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2 = _
    rw [Equiv.symm_apply_apply]
  hi x := by
    change (P (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1).hi
      (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2 = _
    rw [Equiv.symm_apply_apply]
  pos x := by
    change (P (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1).pos
      (finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2 = _
    rw [Equiv.symm_apply_apply]

namespace IsAssembly

variable {M : LinkPicture k} {P : Fin k → Picture} {φ : (Σ i, Fin (P i).c) ≃ Fin M.c}

/-- The numbering of the edges of one block is injective. -/
theorem injective_mk (_ : M.IsAssembly P φ) (i : Fin k) :
    Function.Injective fun e : Fin (P i).c => φ ⟨i, e⟩ := fun _ _ hab =>
  eq_of_heq (Sigma.mk.inj_iff.1 (φ.injective hab)).2

/-- A component of a link picture made of blocks has as many edges as its block. -/
theorem length_order (h : M.IsAssembly P φ) (i : Fin k) : (M.order i).length = (P i).c := by
  rw [h.order, List.length_map, List.length_finRange]

/-- In a link picture made of blocks no list of edges repeats an edge. -/
theorem nodup_order (h : M.IsAssembly P φ) (i : Fin k) : (M.order i).Nodup := by
  rw [h.order]
  exact (List.nodup_finRange _).map (h.injective_mk i)

/-- In a link picture made of blocks the list of a component consists of the edges of the
component. -/
theorem mem_order (h : M.IsAssembly P φ) (e : Fin M.c) (i : Fin k) :
    e ∈ M.order i ↔ M.comp e = i := by
  obtain ⟨x, rfl⟩ := φ.surjective e
  rw [h.order, h.comp, List.mem_map]
  constructor
  · rintro ⟨a, -, ha⟩
    exact (congrArg Sigma.fst (φ.injective ha)).symm
  · rintro rfl
    exact ⟨x.2, List.mem_finRange _, rfl⟩

/-- In a link picture made of blocks the `j`-th edge of a component is the `j`-th edge of its
block. -/
theorem getElem_order (h : M.IsAssembly P φ) (i : Fin k) (j : ℕ) (hj : j < (M.order i).length) :
    (M.order i)[j] = φ ⟨i, ⟨j, h.length_order i ▸ hj⟩⟩ := by
  simp only [h.order, List.getElem_map, List.getElem_finRange]
  rfl

/-- In a link picture made of blocks the place of an edge in the list of its component is its
number in its block. -/
theorem rank_apply (h : M.IsAssembly P φ) (x : Σ i, Fin (P i).c) : M.rank (φ x) = x.2 := by
  obtain ⟨i, e⟩ := x
  have hc : M.comp (φ ⟨i, e⟩) = i := h.comp ⟨i, e⟩
  have he : (e : ℕ) < (M.order i).length := by
    rw [h.length_order i]
    exact e.isLt
  have key := (h.nodup_order i).idxOf_getElem e he
  rw [h.getElem_order i e he] at key
  unfold LinkPicture.rank
  rw [hc]
  exact key

/-- In a link picture made of blocks the edge after an edge is the next edge of its block. -/
theorem succ_apply (h : M.IsAssembly P φ) (x : Σ i, Fin (P i).c) :
    M.succ (φ x) = φ ⟨x.1, (P x.1).succ x.2⟩ := by
  obtain ⟨i, e⟩ := x
  have hc : M.comp (φ ⟨i, e⟩) = i := h.comp ⟨i, e⟩
  have hlen : (M.order i).length = (P i).c := h.length_order i
  have hrot : ((P i).succ e : ℕ) = ((e : ℕ) + 1) % (M.order i).length := by
    rw [hlen]
    exact val_finRotate e
  have he : (e : ℕ) < (M.order i).length := by
    rw [hlen]
    exact e.isLt
  have key := List.formPerm_apply_getElem (M.order i) (h.nodup_order i) e he
  rw [h.getElem_order i e he, h.getElem_order] at key
  unfold LinkPicture.succ
  rw [hc, key]
  exact congrArg φ (Sigma.ext rfl (heq_of_eq (Fin.ext hrot.symm)))

/-- In a link picture made of blocks the heights of an edge are its heights in its block. -/
theorem alive_iff (h : M.IsAssembly P φ) (x : Σ i, Fin (P i).c) (t : ℝ) :
    M.Alive (φ x) t ↔ (P x.1).Alive x.2 t := by
  unfold Picture.Alive
  rw [h.lo, h.hi]

/-- In a link picture made of blocks the level of a critical point is its level in its block. -/
theorem tipLevel_apply (h : M.IsAssembly P φ) (x : Σ i, Fin (P i).c) :
    M.tipLevel (φ x) = (P x.1).tipLevel x.2 := by
  unfold LinkPicture.tipLevel Picture.tipLevel
  rw [h.up, h.lo, h.hi]

/-- In a link picture made of blocks the heights near a critical point are those of its
block. -/
theorem tipHeight_apply (h : M.IsAssembly P φ) (x : Σ i, Fin (P i).c) (u : ℝ) :
    M.tipHeight (φ x) u = (P x.1).tipHeight x.2 u := by
  unfold LinkPicture.tipHeight Picture.tipHeight
  rw [h.up, h.lo, h.hi]

end IsAssembly

end LinkPicture

end LinkInvariance

end Kontsevich

end
