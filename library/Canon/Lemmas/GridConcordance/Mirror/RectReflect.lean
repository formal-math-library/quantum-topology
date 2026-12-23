/-
Empty rectangles and gradings under the reflection of a grid diagram in a vertical line.
-/
import Canon.Lemmas.Grid.EmptyRect
import Canon.Lemmas.Grid.TotalAlexander

/-!
# Empty rectangles under the reflection in a vertical line

The reflection `i ↦ -i` of the vertical circles carries a grid state `x` to `x * neg`, the cell in
column `i` to the cell in column `n - 1 - i`, and an empty rectangle from `x` to `y` to an empty
rectangle from `y * neg` to `x * neg`: the differential is transposed.

## Main results

* `GridConcordance.reflectRect`, `GridConcordance.reflectRectEquiv`: the reflection of an empty
  rectangle, an involution, with `GridConcordance.reflectRect_chain`.
* `GridConcordance.maslov_reflectState`, `GridConcordance.totalAlexander_reflectState`: the
  Maslov grading changes to `-M - (n - 1)`, and for a knot the Alexander grading to `-A - (n - 1)`.
-/

namespace GridConcordance

open Equiv Grid

variable {m : ℕ}

/-- The reflection reverses half-open arcs and carries the cell `i` to the cell `rev i`. -/
theorem inArc_neg_rev (a b i : Fin (m + 1)) :
    InArc (-b) (-a) (Fin.rev i) ↔ InArc a b i := by
  have hi := i.isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [InArc, Fin.le_def, Fin.lt_def, val_neg_fin, Fin.val_rev]
  split_ifs <;> omega

/-- The reflection reverses open arcs. -/
theorem inOpenArc_neg (a b i : Fin (m + 1)) : InOpenArc (-b) (-a) (-i) ↔ InOpenArc a b i := by
  have hi := i.isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [InOpenArc, Fin.lt_def, val_neg_fin]
  split_ifs <;> omega

/-- The reflection of the grid states in a vertical line. -/
def reflectState (m : ℕ) : Perm (Fin (m + 1)) ≃ Perm (Fin (m + 1)) where
  toFun x := x * Equiv.neg (Fin (m + 1))
  invFun x := x * Equiv.neg (Fin (m + 1))
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- The reflected state meets the vertical circle `i` where the state meets `-i`. -/
@[simp]
theorem reflectState_apply (x : Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    reflectState m x i = x (-i) := rfl

/-- The reflection of an empty rectangle in a vertical line, from the reflection of its final
state to that of its initial state. -/
def reflectRect (r : EmptyRectB (m + 1)) : EmptyRectB (m + 1) where
  src := reflectState m r.tgt
  tgt := reflectState m r.src
  rect := ⟨-r.rect.right, -r.rect.left, r.rect.bottom, r.rect.top,
    fun h => r.rect.left_ne_right (neg_injective h).symm, r.rect.bottom_ne_top⟩
  src_left := by simp [r.tgt_right]
  src_right := by simp [r.tgt_left]
  tgt_left := by simp [r.src_right]
  tgt_right := by simp [r.src_left]
  agree i h1 h2 := (r.agree (-i) (fun h => h2 (neg_eq_iff_eq_neg.1 h))
    (fun h => h1 (neg_eq_iff_eq_neg.1 h))).symm
  empty i hi := by
    have hi' : InOpenArc r.rect.left r.rect.right (-i) := by
      rw [← inOpenArc_neg, neg_neg]
      exact hi
    have h1 : -i ≠ r.rect.left := fun h => by
      rw [h] at hi'; simp only [InOpenArc, Fin.lt_def] at hi'; omega
    have h2 : -i ≠ r.rect.right := fun h => by
      rw [h] at hi'; simp only [InOpenArc, Fin.lt_def] at hi'; omega
    simpa [r.agree _ h1 h2] using r.empty _ hi'

/-- Reflecting an empty rectangle twice gives it back. -/
@[simp]
theorem reflectRect_reflectRect (r : EmptyRectB (m + 1)) : reflectRect (reflectRect r) = r :=
  EmptyRectB.ext_cols ((reflectState m).left_inv r.src) (neg_neg r.rect.left)
    (neg_neg r.rect.right)

/-- The reflection of empty rectangles as a bijection. -/
def reflectRectEquiv (m : ℕ) : EmptyRectB (m + 1) ≃ EmptyRectB (m + 1) :=
  ⟨reflectRect, reflectRect, reflectRect_reflectRect, reflectRect_reflectRect⟩

/-- The reflected rectangle covers the reflection of a cell exactly when the rectangle covers
the cell. -/
theorem reflectRect_chain (r : EmptyRectB (m + 1)) (i j : Fin (m + 1)) :
    (reflectRect r).rect.chain (Fin.rev i, j) = r.rect.chain (i, j) :=
  if_congr (and_congr_left' (inArc_neg_rev r.rect.left r.rect.right i)) rfl rfl

/-- A reflected rectangle contains the mark of the column `rev i` of the reflected diagram exactly
when the rectangle contains the mark of the column `i`. -/
theorem reflectRect_chain_mark {σ σ' : Perm (Fin (m + 1))} (hσ : σ' = σ * Fin.revPerm)
    (r : EmptyRectB (m + 1)) (i : Fin (m + 1)) :
    (reflectRect r).rect.chain (Fin.rev i, σ' (Fin.rev i)) = r.rect.chain (i, σ i) := by
  simp [hσ, reflectRect_chain]

/-- The Maslov grading of the reflected diagram is `-M - (n - 1)`. -/
theorem maslov_reflectState (G G' : Diagram (m + 1)) (hO : G'.O = G.O * Fin.revPerm)
    (x : Perm (Fin (m + 1))) : G'.maslov (reflectState m x) = -G.maslov x - m :=
  G.maslov_mul_neg G' hO x

/-- For a diagram of a knot the Alexander grading of the reflected diagram is `-A - (n - 1)`. -/
theorem totalAlexander_reflectState (G G' : Diagram (m + 1)) (hO : G'.O = G.O * Fin.revPerm)
    (hX : G'.X = G.X * Fin.revPerm) (hG : ∀ i j, G.comp i = G.comp j) (x : Perm (Fin (m + 1))) :
    G'.totalAlexander (reflectState m x) = -G.totalAlexander x - m := by
  have hone : ∀ (H : Diagram (m + 1)) (hH : ∀ i j, H.comp i = H.comp j) (y : Perm (Fin (m + 1))),
      (H.totalAlexander y : ℚ) = H.alexander y (H.comp 0) := fun H hH y => by
    rw [H.totalAlexander_cast]
    refine (Finset.sum_eq_single _ (fun c _ hc => absurd ?_ hc)
      fun h => absurd (Finset.mem_univ _) h)
    obtain ⟨i, rfl⟩ := H.comp_surjective c
    exact hH i 0
  have hG' : ∀ i j, G'.comp i = G'.comp j := fun i j =>
    (Diagram.comp_eq_comp_iff_of_mul_revPerm hO hX i j).2 (hG _ _)
  have hnum : G.numO (G.comp (Fin.rev 0)) = m + 1 := by
    rw [Diagram.numO, show G.columns (G.comp (Fin.rev 0)) = Finset.univ from
      Finset.eq_univ_iff_forall.2 fun i => G.mem_columns.2 (hG i _), Finset.card_univ,
      Fintype.card_fin]
  have h := G.alexander_mul_neg G' hO hX x 0
  rw [hnum, hG (Fin.rev 0) 0] at h
  have key : (G'.totalAlexander (reflectState m x) : ℚ) = -(G.totalAlexander x : ℚ) - m := by
    rw [hone G' hG', hone G hG]
    refine h.trans ?_
    push_cast
    ring
  exact_mod_cast key

end GridConcordance
