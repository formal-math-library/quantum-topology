import Canon.Lemmas.Links2.Proofs.TemperleyLieb.OneLine
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsMatchings
import Canon.Published2.ClaspedWeb

/-!
# Matchings without returns

The points of a row are cut into consecutive blocks. The matchings of the proofs in which no arc
joins two points of one block are the official basis webs of the clasped web space, for every family
of sizes of the blocks.

## Main results

* `rowEquiv`: planar matchings of the points of a row are the official crossingless matchings.
* `isNoReturn_iff`: an arc returns to its block in the sense of the proofs exactly when it is
  officially a U-turn.
* `noReturnEquiv`: matchings without returns are the official basis webs.
-/

namespace Published2.Links.TemperleyLieb

open Canon Finset

/-- Reflecting a planar matching twice gives it back. -/
theorem reflect_reflect {n m : ℕ} (D : PlanarMatching n m) : D.reflect.reflect = D :=
  PlanarMatching.ext (funext fun x => by simp [PlanarMatching.reflect])

/-- Planar matchings of the points of a row, all of them at the top, are the official crossingless
matchings of these points. The two versions may write the number of points differently. -/
def rowEquiv {n m : ℕ} (h : n = m) : PlanarMatching 0 n ≃ Spider.CrossinglessMatching m where
  toFun D := (lineEquiv n D.reflect).cast h
  invFun w := ((lineEquiv n).symm (w.cast h.symm)).reflect
  left_inv D := by
    subst h
    exact (congrArg _ ((lineEquiv n).symm_apply_apply _)).trans (reflect_reflect D)
  right_inv w := by
    subst h
    rfl

/-- The arcs of the two matchings join the same points. -/
theorem partner_rowEquiv {n m : ℕ} (h : n = m) (D : PlanarMatching 0 n) (i : Fin n) :
    D.partner (Sum.inr i) = Sum.inr (((rowEquiv h D).partner (i.cast h)).cast h.symm) := by
  subst h
  have h := PlanarMatching.partner_inl_eq D.reflect i
  exact (Sum.swap_swap _).symm.trans (congrArg Sum.swap h)

variable {d : ℕ} (a : Fin d → ℕ)

/-- The number of points in the first `l` blocks. -/
theorem sum_take (l : ℕ) (hl : l ≤ d) :
    ((List.ofFn a).take l).sum = ∑ j : Fin l, a (j.castLE hl) := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp [hl]) (by simp))

/-- The block of the point `z` is the block `l` exactly when `z` comes after the first `l` blocks
and before the end of the next one. -/
theorem mem_block_iff (z : Fin (∑ i, a i)) (l : ℕ) :
    ((List.ofFn a).take l).sum ≤ z ∧ (z : ℕ) < ((List.ofFn a).take (l + 1)).sum ↔
      ((finSigmaFinEquiv.symm z).1 : ℕ) = l := by
  obtain ⟨⟨i, r⟩, rfl⟩ := finSigmaFinEquiv.surjective z
  have h₁ : (finSigmaFinEquiv ⟨i, r⟩ : ℕ) = ((List.ofFn a).take i).sum + r := by
    rw [finSigmaFinEquiv_apply, sum_take a i i.isLt.le]
  have h₂ : ((List.ofFn a).take (i + 1)).sum = ((List.ofFn a).take i).sum + a i := by
    rw [List.sum_take_succ _ _ (by simp), List.getElem_ofFn]
  have hr := r.isLt
  have hmono := List.monotone_sum_take (List.ofFn a)
  rw [Equiv.symm_apply_apply, h₁]
  constructor
  · rintro ⟨h₃, h₄⟩
    by_contra h
    rcases Nat.lt_or_gt_of_ne h with h | h
    · have : ((List.ofFn a).take (i + 1)).sum ≤ ((List.ofFn a).take l).sum := hmono h
      omega
    · have : ((List.ofFn a).take (l + 1)).sum ≤ ((List.ofFn a).take i).sum := hmono h
      omega
  · rintro rfl
    exact ⟨Nat.le_add_right _ _, (Nat.add_lt_add_left hr _).trans_eq h₂.symm⟩

/-- Two points of a row lie in one block of the proofs exactly when they are officially in one
clasp. -/
theorem sameClasp_iff (x y : Fin (∑ i, a i)) :
    Spider.CrossinglessMatching.SameClasp (List.ofFn a) x y ↔
      (finSigmaFinEquiv.symm x).1 = (finSigmaFinEquiv.symm y).1 := by
  have hx := mem_block_iff a x
  have hy := mem_block_iff a y
  constructor
  · rintro ⟨l, -, h₁, h₂, h₃, h₄⟩
    exact Fin.ext (((hx l).1 ⟨h₁, h₃⟩).trans ((hy l).1 ⟨h₂, h₄⟩).symm)
  · intro h
    have h₁ := (hx _).2 rfl
    have h₂ := (hy _).2 (congrArg Fin.val h).symm
    exact ⟨_, by simp, h₁.1, h₂.1, h₁.2, h₂.2⟩

/-- A matching of the proofs has no return exactly when none of its arcs is officially a U-turn. -/
theorem isNoReturn_iff (D : PlanarMatching 0 (∑ i, a i)) :
    TL.IsNoReturn a D ↔ rowEquiv List.sum_ofFn.symm D ∈ ClaspedWeb.basisWebs (List.ofFn a) := by
  set w := rowEquiv List.sum_ofFn.symm D with hw
  have h (i : Fin (∑ i, a i)) := partner_rowEquiv (List.sum_ofFn (f := a)).symm D i
  constructor
  · intro hD i hi
    have e := h (i.cast List.sum_ofFn)
    refine hD _ _ e ((sameClasp_iff a _ _).1 hi)
  · intro hw x y hxy e
    refine hw (x.cast List.sum_ofFn.symm) ?_
    rw [h x] at hxy
    have := (sameClasp_iff a x y).2 e
    rw [← Sum.inr_injective hxy] at this
    exact this

/-- The matchings without returns of the proofs are the official basis webs of the clasped web
space, for all sizes of the blocks. -/
def noReturnEquiv : TL.NoReturnMatching a ≃ ClaspedWeb.basisWebs (List.ofFn a) :=
  (rowEquiv List.sum_ofFn.symm).subtypeEquiv (isNoReturn_iff a)

end Published2.Links.TemperleyLieb
