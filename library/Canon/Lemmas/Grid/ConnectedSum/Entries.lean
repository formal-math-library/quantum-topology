/-
The two-chains of index one between glued states of a corner sum.
-/
import Canon.Lemmas.Grid.ConnectedSum.Grading
import Canon.Lemmas.Grid.ConnectedSum.Reduction

/-!
# Two-chains out of strip states

A two-chain of index one from a strip state to a glued state, non-negative off the strip, is
empty in both summands and ends at the block state of the same pair, or it is an empty rectangle
in one summand, whose multiplicity at the shared square spreads over the row, respectively the
column, of that square in the other.

## Main definitions

* `Grid.cornerParts`, `Grid.cornerPartsFine`: the parts of a two-chain that determine it.
* `Grid.spreadLeft`, `Grid.spreadRight`: the spreading.

## Main results

* `Grid.Diagram.IsStripChain.eq_or_exists_rect`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Fin Finset Grid.Diagram

namespace Grid

variable {o k : ℕ} [NeZero k]

/-- The restrictions of a two-chain to the summands and its value where the last lines meet. -/
abbrev CornerParts (o k : ℕ) : Type :=
  (Fin (o + 1) × Fin (o + 1) → ℤ) × (Fin k × Fin k → ℤ) × ℤ

/-- The parts of a two-chain. -/
def cornerParts (o k : ℕ) [NeZero k] :
    (Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ) →+ CornerParts o k :=
  (leftPart o k).prod ((rightPart o k).prod (Pi.evalAddMonoidHom _ (doubleCell o k)))

/-- The parts with the value on the last column on the row `o`. -/
def cornerPartsFine (o k : ℕ) [NeZero k] :
    (Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ) →+ CornerParts o k × ℤ :=
  (cornerParts o k).prod (Pi.evalAddMonoidHom _ (rightCell o k))

/-- A two-chain of the first summand, spread along the first row of the second. -/
def spreadLeft (o k : ℕ) [NeZero k] :
    (Fin (o + 1) × Fin (o + 1) → ℤ) →+ CornerParts o k where
  toFun E := (E, fun p => if p.2 = 0 then E (last o, last o) else 0, 0)
  map_zero' := by simp [Prod.ext_iff, funext_iff]
  map_add' E E' := by
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and, and_true, funext_iff,
      Pi.add_apply]
    intro p
    split_ifs <;> simp

/-- A two-chain of the second summand, spread along the last column of the first. -/
def spreadRight (o k : ℕ) [NeZero k] : (Fin k × Fin k → ℤ) →+ CornerParts o k where
  toFun F := (fun p => if p.1 = last o then F (0, 0) else 0, F, 0)
  map_zero' := by simp [Prod.ext_iff, funext_iff]
  map_add' F F' := by
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true, funext_iff, Pi.add_apply]
    intro p
    split_ifs <;> simp

omit [NeZero k] in
/-- A whole column joins a state to itself. -/
theorem JoinsStates.column {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n) (m : ℤ) :
    JoinsStates x x fun p => if p.1 = a then m else 0 :=
  ⟨fun c => if c = a then m else 0, 0, fun c r => by simp⟩

omit [NeZero k] in
/-- A whole row joins a state to itself. -/
theorem JoinsStates.row {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n) (m : ℤ) :
    JoinsStates x x fun p => if p.2 = a then m else 0 :=
  ⟨0, fun r => if r = a then m else 0, fun c r => by simp⟩

namespace Diagram

variable {G : Diagram (o + 1 + k)} {G₁ : Diagram (o + 1)} {G₂ : Diagram k}
  (hG : G.IsCornerSum G₁ G₂)
include hG

/-- **The Maslov grading of a block state** is one less. -/
theorem IsCornerSum.maslov_glue_false (x : Equiv.Perm (Fin (o + 1))) (y : Equiv.Perm (Fin k)) :
    G.maslov (glue false x y) = G₁.maslov x + G₂.maslov y - 1 := by
  have hk : k ≠ 0 := NeZero.ne k
  have hH := hG.isInsertion
  set b := glue false x y
  have hb : IsBlockState b := isBlockState_glue_false x y
  have hlow : IsLower b := by
    by_contra h
    have h1 := hH.not_isBlockState_stripPartner ((isLower_stripPartner hk b).2 h)
    rw [stripPartner_stripPartner hk] at h1
    exact h1 hb
  obtain ⟨hab, hempty, hcell⟩ := rect_of_isLower hk hlow
  have htop := (hH.inArc_blockTop_iff hlow).2 hb
  let r := EmptyRectB.ofCols b _ _ hab hempty
  have hM := G.maslov_src r
  have ht : r.tgt = glue true x y := stripPartner_glue x y
  have hs : r.src = b := rfl
  have hsum : ∑ i, r.rect.chain (i, G.O i) = 1 := by
    refine (Fintype.sum_eq_single (blockTop o k) fun i hi => if_neg fun h =>
      hi (hH.eq_blockTop_of_isStripCell (hcell i (G.O i) h.1 h.2))).trans (if_pos ?_)
    rw [show G.O (blockTop o k) = blockTop o k from hH.X_top]
    exact htop
  rw [hs, ht, hsum, hG.maslov_glue] at hM
  omega

omit hG [NeZero k] in
/-- Squares outside the strip. -/
theorem not_isStripCell_castAdd (c : Fin (o + 1 + k)) (r : Fin (o + 1)) :
    ¬ IsStripCell c (castAdd k r) := fun h => by
  have := h.2
  simp only [val_castAdd] at this
  omega

omit hG [NeZero k] in
/-- Squares of the second summand are outside the strip. -/
theorem not_isStripCell_blockLine (c : Fin k) (r : Fin (o + 1 + k)) :
    ¬ IsStripCell (blockLine c : Fin (o + 1 + k)) r := fun h => by
  rcases h.1 with h' | h'
  · rw [val_blockLine] at h'
    omega
  · have := congrArg Fin.val h'
    rw [val_blockLine, val_blockTop] at this
    omega

omit hG in
/-- The values of a chain non-negative off the strip. -/
theorem IsStripChain.nonneg {ε : ℤ} {v u : Equiv.Perm (Fin (o + 1 + k))}
    {D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ} (h : G.IsStripChain ε v u D) :
    (∀ p, 0 ≤ Grid.leftPart o k D p) ∧ (∀ p, 0 ≤ Grid.rightPart o k D p) ∧
      0 ≤ D (doubleCell o k) ∧ 0 ≤ D (rightCell o k) ∧ 0 ≤ D (upperCell o k) ∧
      ∀ (c : Fin k) (r : Fin (o + 1)), 0 ≤ D (blockLine c, castAdd k r) := by
  refine ⟨fun p => h.2.1 _ _ (Or.inl (not_isStripCell_castAdd _ _)),
    fun p => h.2.1 _ _ (Or.inl (not_isStripCell_blockLine _ _)), h.2.1 _ _ (Or.inr rfl),
    h.2.1 _ _ (Or.inl (not_isStripCell_castAdd _ _)), ?_,
    fun c r => h.2.1 _ _ (Or.inl (not_isStripCell_castAdd _ _))⟩
  have := h.2.1 (blockLine (0 : Fin k)) (cornerLine 0) (Or.inl (not_isStripCell_blockLine _ _))
  rwa [blockLine_zero] at this

/-- **The chains of index one out of a strip state.** -/
theorem IsStripChain.eq_or_exists_rect {x x' : Equiv.Perm (Fin (o + 1))}
    {y y' : Equiv.Perm (Fin k)} {σ : Bool} {D : Fin (o + 1 + k) × Fin (o + 1 + k) → ℤ}
    (h : G.IsStripChain 1 (glue true x y) (glue σ x' y') D) :
    (σ = false ∧ x = x' ∧ y = y' ∧ cornerParts o k D = 0 ∧
        D (rightCell o k) + D (upperCell o k) = 1) ∨
      (σ = true ∧ y = y' ∧ ∃ r : EmptyRectB (o + 1),
        r.src = x ∧ r.tgt = x' ∧ cornerParts o k D = spreadLeft o k r.rect.chain) ∨
      (σ = true ∧ x = x' ∧ ∃ r : EmptyRectB k,
        r.src = y ∧ r.tgt = y' ∧ cornerParts o k D = spreadRight o k r.rect.chain) := by
  obtain ⟨hE, hF, hf, hg, hh, hSE⟩ := h.nonneg
  obtain ⟨hj, -, hindex⟩ := h
  set E := Grid.leftPart o k D with hEdef
  set F := Grid.rightPart o k D with hFdef
  set e := D (sharedCell o k) with hedef
  set f := D (doubleCell o k) with hfdef
  have hEe : E (last o, last o) = e := rfl
  have hFe : F (0, 0) = e := rightPart_zero_zero D
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (o + 1)))
    (fun r => E (last o, r)) Finset.univ_nonempty
  set m := E (last o, r₀) with hm
  set E' : Fin (o + 1) × Fin (o + 1) → ℤ :=
    E + -fun p => if p.1 = last o then m else 0 with hE'
  set F' : Fin k × Fin k → ℤ := F + -fun p => if p.2 = 0 then e - m else 0 with hF'
  have hjE : JoinsStates x x' E' := hj.leftPart.add (JoinsStates.column x' (last o) m).neg
  have hjF : JoinsStates y y' F' := hj.rightPart.add (JoinsStates.row y' 0 (e - m)).neg
  have hE'0 : ∀ p, 0 ≤ E' p := fun p => by
    simp only [hE', Pi.add_apply, Pi.neg_apply]
    split_ifs with hp
    · have := hr₀ p.2 (Finset.mem_univ _)
      rw [show p = (last o, p.2) from Prod.ext hp rfl]
      linarith
    · simpa using hE p
  have hF'0 : ∀ p, 0 ≤ F' p := fun p => by
    simp only [hF', Pi.add_apply, Pi.neg_apply]
    split_ifs with hp
    · have h1 := hj.apply_blockLine_castAdd p.1 r₀
      have h2 := hSE p.1 r₀
      rw [show p = (p.1, 0) from Prod.ext rfl hp]
      linarith
    · simpa using hF p
  have hOE : ∑ i, E (i, G₁.O i) = ∑ i, E' (i, G₁.O i) + m := by
    simp only [hE', Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hOF : ∑ c, F (c, G₂.O c) = ∑ c, F' (c, G₂.O c) + (e - m) := by
    simp only [hF', Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Equiv.sum_comp G₂.O fun u => if u = 0 then e - m else 0, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have hsum : ∑ i, D (i, G.O i) = ∑ i, E (i, G₁.O i) + ∑ c, F (c, G₂.O c) - e + f :=
    hG.sum_O D
  have hfour : f = D (rightCell o k) + D (upperCell o k) - e +
      (if σ = true then 1 else 0) - 1 := hj.apply_doubleCell
  have i1 := hjE.index_nonneg hE'0 G₁
  have i2 := hjF.index_nonneg hF'0 G₂
  rw [hG.maslov_glue, hsum] at hindex
  cases σ
  · left
    rw [hG.maslov_glue_false] at hindex
    simp only [Bool.false_eq_true, if_false] at hfour
    obtain ⟨hx, hE0⟩ := hjE.eq_of_index_eq_zero hE'0 G₁ (by omega)
    obtain ⟨hy, hF0⟩ := hjF.eq_of_index_eq_zero hF'0 G₂ (by omega)
    have he1 := congrFun hE0 (last o, last o)
    have he2 := congrFun hF0 (0, 0)
    simp only [hE', hF', Pi.add_apply, Pi.neg_apply, Pi.zero_apply, if_true, hEe, hFe] at he1 he2
    refine ⟨rfl, hx, hy, Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) ?_), by omega⟩
    · have := congrFun hE0 p
      simp only [hE', Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
      change E p = 0
      split_ifs at this <;> omega
    · have := congrFun hF0 p
      simp only [hF', Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
      change F p = 0
      split_ifs at this <;> omega
    · change f = 0
      omega
  · rw [hG.maslov_glue] at hindex
    have hf0 : f = 0 := by omega
    rcases eq_or_ne (G₁.maslov x - G₁.maslov x' + 2 * ∑ i, E' (i, G₁.O i)) 0 with h0 | h0
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      obtain ⟨hx, hE0⟩ := hjE.eq_of_index_eq_zero hE'0 G₁ h0
      obtain ⟨r, hrs, hrt, hrc⟩ := hjF.exists_rect_of_index_eq_one hF'0 G₂ (by omega)
      have he1 := congrFun hE0 (last o, last o)
      simp only [hE', Pi.add_apply, Pi.neg_apply, Pi.zero_apply, if_true, hEe] at he1
      have hFF : F' = F := funext fun p => by
        simp only [hF', Pi.add_apply, Pi.neg_apply]
        split_ifs <;> omega
      refine ⟨hx, r, hrs, hrt, ?_⟩
      rw [hrc, hFF]
      refine Prod.ext (funext fun p => ?_) (Prod.ext rfl hf0)
      have := congrFun hE0 p
      simp only [hE', Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
      change E p = if p.1 = last o then F (0, 0) else 0
      rw [hFe]
      split_ifs at this ⊢ <;> omega
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      obtain ⟨hy, hF0⟩ := hjF.eq_of_index_eq_zero hF'0 G₂ (by omega)
      obtain ⟨r, hrs, hrt, hrc⟩ := hjE.exists_rect_of_index_eq_one hE'0 G₁ (by omega)
      have he2 := congrFun hF0 (0, 0)
      simp only [hF', Pi.add_apply, Pi.neg_apply, Pi.zero_apply, if_true, hFe] at he2
      have hEE : E' = E := funext fun p => by
        simp only [hE', Pi.add_apply, Pi.neg_apply]
        split_ifs <;> omega
      refine ⟨hy, r, hrs, hrt, ?_⟩
      rw [hrc, hEE]
      refine Prod.ext rfl (Prod.ext (funext fun p => ?_) hf0)
      have := congrFun hF0 p
      simp only [hF', Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
      change F p = if p.2 = 0 then E (last o, last o) else 0
      rw [hEe]
      split_ifs at this ⊢ <;> omega

end Diagram

end Grid
