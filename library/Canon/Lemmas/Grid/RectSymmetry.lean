/-
Symmetries of the toroidal grid acting on empty rectangles and on sign assignments.
-/
import Canon.Grid.SignAssignment
import Canon.Lemmas.Grid.Arc
import Canon.Lemmas.Grid.EmptyRect
import Canon.Lemmas.Grid.GradingCut
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Symmetries of the torus, empty rectangles and sign assignments

A renumbering of the horizontal circles by a permutation `α` and of the vertical circles by a
permutation `γ`, both preserving the cyclic order, is a symmetry of the toroidal grid: it carries
a grid state `x` to `α * x * γ⁻¹` and empty rectangles to empty rectangles.  The translations of
the torus, which give the cyclic permutations of grid diagrams, are of this kind.

## Main definitions

* `Grid.IsArcPreserving α`: the permutation `α` carries cyclic arcs to cyclic arcs.
* `Grid.EmptyRectB.relabel α γ hα hγ`: the image of an empty rectangle, as a bijection of the
  empty rectangles.
* `Grid.SignAssignment.relabel`: the pull-back of a sign assignment, a sign assignment.
* `Grid.EmptyRectB.transpose`: the reflection of an empty rectangle in the diagonal.
* `Grid.SignAssignment.transpose`: the pull-back of a sign assignment under the reflection in the
  diagonal, twisted by the signs of the grid states, a sign assignment.
-/

namespace Grid

open Equiv

variable {n : ℕ}

/-- An index lies on the open cyclic arc from `a` to `b` when it lies on the half-open one and is
not `a`. -/
theorem inOpenArc_iff_inArc_and_ne {a b i : Fin n} : InOpenArc a b i ↔ InArc a b i ∧ i ≠ a := by
  simp only [InOpenArc, InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff]
  omega

/-- The permutation `α` of the `n` positions of a circle preserves the cyclic order: it carries
half-open cyclic arcs to half-open cyclic arcs. -/
def IsArcPreserving (α : Perm (Fin n)) : Prop :=
  ∀ a b i, InArc (α a) (α b) (α i) ↔ InArc a b i

namespace IsArcPreserving

variable {α β : Perm (Fin n)}

/-- The identity preserves the cyclic order. -/
theorem one : IsArcPreserving (1 : Perm (Fin n)) := fun _ _ _ => Iff.rfl

/-- A product of permutations preserving the cyclic order preserves it. -/
theorem mul (hα : IsArcPreserving α) (hβ : IsArcPreserving β) : IsArcPreserving (α * β) :=
  fun a b i => (hα (β a) (β b) (β i)).trans (hβ a b i)

/-- The inverse of a permutation preserving the cyclic order preserves it. -/
theorem inv (hα : IsArcPreserving α) : IsArcPreserving α⁻¹ := fun a b i => by
  rw [← hα, Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A power of a permutation preserving the cyclic order preserves it. -/
theorem pow (hα : IsArcPreserving α) (m : ℕ) : IsArcPreserving (α ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ m ih => rw [pow_succ]; exact ih.mul hα

/-- A permutation preserving the cyclic order carries open cyclic arcs to open cyclic arcs. -/
theorem inOpenArc (hα : IsArcPreserving α) (a b i : Fin n) :
    InOpenArc (α a) (α b) (α i) ↔ InOpenArc a b i := by
  rw [inOpenArc_iff_inArc_and_ne, inOpenArc_iff_inArc_and_ne, hα, α.injective.ne_iff]

end IsArcPreserving

/-- The cyclic successor preserves the cyclic order. -/
theorem isArcPreserving_finRotate : IsArcPreserving (finRotate n) := fun a b i => by
  have ha := coe_finRotate_eq a
  have hb := coe_finRotate_eq b
  have hi := coe_finRotate_eq i
  simp only [InArc, Fin.lt_def, Fin.le_def]
  split_ifs at ha hb hi <;> omega

/-- A rotation of the circle preserves the cyclic order. -/
theorem isArcPreserving_finCycle (a : Fin n) : IsArcPreserving (finCycle a) := by
  rw [Diagram.finCycle_eq_finRotate_pow]
  exact isArcPreserving_finRotate.pow _

namespace EmptyRectB

variable {α γ : Perm (Fin n)}

/-- The image of an empty rectangle under the symmetry of the torus that renumbers the horizontal
circles by `α` and the vertical circles by `γ`: an empty rectangle from `α * r.src * γ⁻¹` to
`α * r.tgt * γ⁻¹`. -/
def relabel (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r : EmptyRectB n) : EmptyRectB n :=
  ofCols (α * r.src * γ⁻¹) (γ r.rect.left) (γ r.rect.right)
    (γ.injective.ne r.rect.left_ne_right) (by
      intro i hi
      have hi' : InOpenArc r.rect.left r.rect.right (γ⁻¹ i) := by
        rw [← hγ.inOpenArc, Perm.inv_def, Equiv.apply_symm_apply]
        exact hi
      have h := r.emptyAt _ hi'
      simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
      rwa [hα.inOpenArc])

/-- The initial state of the image of an empty rectangle. -/
@[simp]
theorem relabel_src (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r : EmptyRectB n) :
    (r.relabel hα hγ).src = α * r.src * γ⁻¹ := rfl

/-- The final state of the image of an empty rectangle. -/
@[simp]
theorem relabel_tgt (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r : EmptyRectB n) :
    (r.relabel hα hγ).tgt = α * r.tgt * γ⁻¹ := by
  change α * r.src * γ⁻¹ * swap (γ r.rect.left) (γ r.rect.right) = _
  rw [r.tgt_eq, Equiv.swap_apply_apply]
  group

/-- The left side of the image of an empty rectangle. -/
@[simp]
theorem relabel_left (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r : EmptyRectB n) :
    (r.relabel hα hγ).rect.left = γ r.rect.left := rfl

/-- The right side of the image of an empty rectangle. -/
@[simp]
theorem relabel_right (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r : EmptyRectB n) :
    (r.relabel hα hγ).rect.right = γ r.rect.right := rfl

/-- The image of an empty rectangle covers the image of a cell exactly when the rectangle covers
the cell. -/
theorem relabel_chain (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r : EmptyRectB n)
    (i j : Fin n) : (r.relabel hα hγ).rect.chain (γ i, α j) = r.rect.chain (i, j) := by
  change (if InArc (γ r.rect.left) (γ r.rect.right) (γ i) ∧
    InArc ((α * r.src * γ⁻¹) (γ r.rect.left)) ((α * r.src * γ⁻¹) (γ r.rect.right)) (α j)
      then (1 : ℤ) else 0) = if InArc r.rect.left r.rect.right i ∧ InArc r.rect.bottom r.rect.top j
        then 1 else 0
  simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, hγ _ _ _, hα _ _ _,
    r.src_left, r.src_right]

/-- The value of the `2`-chain of the image of an empty rectangle at any cell. -/
theorem relabel_chain' (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r : EmptyRectB n)
    (p : Fin n × Fin n) :
    (r.relabel hα hγ).rect.chain p = r.rect.chain (γ⁻¹ p.1, α⁻¹ p.2) := by
  rw [← relabel_chain hα hγ r, Perm.inv_def, Perm.inv_def, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The inverse symmetry carries the image of an empty rectangle back to it. -/
@[simp]
theorem relabel_inv_relabel (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r : EmptyRectB n) :
    (r.relabel hα hγ).relabel hα.inv hγ.inv = r := by
  refine ext_cols ?_ ?_ ?_
  · rw [relabel_src, relabel_src]; group
  · rw [relabel_left, relabel_left, Perm.inv_def, Equiv.symm_apply_apply]
  · rw [relabel_right, relabel_right, Perm.inv_def, Equiv.symm_apply_apply]

/-- The image of an empty rectangle under a symmetry of the torus, as a bijection of the empty
rectangles. -/
def relabelEquiv (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) : EmptyRectB n ≃ EmptyRectB n where
  toFun := relabel hα hγ
  invFun := relabel hα.inv hγ.inv
  left_inv := relabel_inv_relabel hα hγ
  right_inv r := by
    have h := relabel_inv_relabel hα.inv hγ.inv r
    simpa only [inv_inv] using h

/-- The juxtaposition of the images of two empty rectangles. -/
theorem juxt_relabel (hα : IsArcPreserving α) (hγ : IsArcPreserving γ) (r₁ r₂ : EmptyRectB n)
    (p : Fin n × Fin n) :
    juxt (r₁.relabel hα hγ) (r₂.relabel hα hγ) p = juxt r₁ r₂ (γ⁻¹ p.1, α⁻¹ p.2) := by
  simp only [juxt, Pi.add_apply, relabel_chain']

end EmptyRectB

/-- The pull-back of a sign assignment under the symmetry of the torus that renumbers the
horizontal circles by `α` and the vertical circles by `γ`, both preserving the cyclic order: the
sign of an empty rectangle is the sign of its image.  It is a sign assignment, because the
symmetry carries juxtapositions to juxtapositions, vertical annuli to vertical annuli and
horizontal annuli to horizontal annuli. -/
def SignAssignment.relabel (S : SignAssignment n) {α γ : Perm (Fin n)} (hα : IsArcPreserving α)
    (hγ : IsArcPreserving γ) : SignAssignment n where
  sign r := S.sign (r.relabel hα hγ)
  sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 := by
    refine S.sq _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [EmptyRectB.relabel_tgt, EmptyRectB.relabel_src, h1]
    · rw [EmptyRectB.relabel_tgt, EmptyRectB.relabel_src, h2]
    · rw [EmptyRectB.relabel_src, EmptyRectB.relabel_src, h3]
    · rw [EmptyRectB.relabel_tgt, EmptyRectB.relabel_tgt, h4]
    · funext p
      rw [EmptyRectB.juxt_relabel, EmptyRectB.juxt_relabel, h5]
    · exact h6.map (EmptyRectB.relabelEquiv hα hγ).injective
  vert r₁ r₂ h1 h := by
    obtain ⟨a, b, hab, h⟩ := h
    refine S.vert _ _ ?_ ⟨γ a, γ b, γ.injective.ne hab, ?_⟩
    · rw [EmptyRectB.relabel_tgt, EmptyRectB.relabel_src, h1]
    · funext p
      rw [EmptyRectB.juxt_relabel, h]
      refine if_congr ?_ rfl rfl
      rw [← hγ a b (γ⁻¹ p.1), Perm.inv_def, Equiv.apply_symm_apply]
  horiz r₁ r₂ h1 h := by
    obtain ⟨c, d, hcd, h⟩ := h
    refine S.horiz _ _ ?_ ⟨α c, α d, α.injective.ne hcd, ?_⟩
    · rw [EmptyRectB.relabel_tgt, EmptyRectB.relabel_src, h1]
    · funext p
      rw [EmptyRectB.juxt_relabel, h]
      refine if_congr ?_ rfl rfl
      rw [← hα c d (α⁻¹ p.2), Perm.inv_def, Equiv.apply_symm_apply]

/-! ### Reflection in the diagonal -/

namespace EmptyRectB

/-- The reflection of an empty rectangle in the diagonal of the torus, which exchanges the
horizontal and the vertical circles: an empty rectangle from `r.src⁻¹` to `r.tgt⁻¹`. -/
def transpose (r : EmptyRectB n) : EmptyRectB n where
  src := r.src⁻¹
  tgt := r.tgt⁻¹
  rect := ⟨r.rect.bottom, r.rect.top, r.rect.left, r.rect.right, r.rect.bottom_ne_top,
    r.rect.left_ne_right⟩
  src_left := by
    change r.src⁻¹ r.rect.bottom = r.rect.left
    rw [Perm.inv_def, Equiv.symm_apply_eq, r.src_left]
  src_right := by
    change r.src⁻¹ r.rect.top = r.rect.right
    rw [Perm.inv_def, Equiv.symm_apply_eq, r.src_right]
  tgt_left := by
    change r.tgt⁻¹ r.rect.bottom = r.rect.right
    rw [Perm.inv_def, Equiv.symm_apply_eq, r.tgt_right]
  tgt_right := by
    change r.tgt⁻¹ r.rect.top = r.rect.left
    rw [Perm.inv_def, Equiv.symm_apply_eq, r.tgt_left]
  agree j hb ht := by
    have hb' : j ≠ r.rect.bottom := hb
    have ht' : j ≠ r.rect.top := ht
    have h1 : r.src⁻¹ j ≠ r.rect.left := fun h => hb' (by
      rw [← r.src_left, ← h, Perm.inv_def, Equiv.apply_symm_apply])
    have h2 : r.src⁻¹ j ≠ r.rect.right := fun h => ht' (by
      rw [← r.src_right, ← h, Perm.inv_def, Equiv.apply_symm_apply])
    have h3 := r.agree _ h1 h2
    rw [Perm.inv_def, Equiv.apply_symm_apply] at h3
    rw [Perm.inv_def, Equiv.symm_apply_eq]
    exact h3.symm
  empty j hj h := r.empty (r.src⁻¹ j) h (by
    rw [Perm.inv_def, Equiv.apply_symm_apply]
    exact hj)

/-- The initial state of the reflection of an empty rectangle. -/
@[simp]
theorem transpose_src (r : EmptyRectB n) : r.transpose.src = r.src⁻¹ := rfl

/-- The final state of the reflection of an empty rectangle. -/
@[simp]
theorem transpose_tgt (r : EmptyRectB n) : r.transpose.tgt = r.tgt⁻¹ := rfl

/-- Reflecting an empty rectangle twice gives it back. -/
@[simp]
theorem transpose_transpose (r : EmptyRectB n) : r.transpose.transpose = r :=
  ext_cols (inv_inv r.src) rfl rfl

/-- Reflection in the diagonal is injective on empty rectangles. -/
theorem transpose_injective : Function.Injective (transpose : EmptyRectB n → EmptyRectB n) :=
  Function.LeftInverse.injective transpose_transpose

/-- The reflection of an empty rectangle covers the reflection of a cell exactly when the
rectangle covers the cell. -/
theorem transpose_chain (r : EmptyRectB n) (i j : Fin n) :
    r.transpose.rect.chain (j, i) = r.rect.chain (i, j) :=
  if_congr and_comm rfl rfl

/-- The juxtaposition of the reflections of two empty rectangles. -/
theorem juxt_transpose (r₁ r₂ : EmptyRectB n) (p : Fin n × Fin n) :
    juxt r₁.transpose r₂.transpose p = juxt r₁ r₂ (p.2, p.1) := by
  simp only [juxt, Pi.add_apply]
  rw [← transpose_chain r₁, ← transpose_chain r₂]

/-- The final state of an empty rectangle has the sign opposite to that of its initial state. -/
theorem sign_tgt (r : EmptyRectB n) : Perm.sign r.tgt = -Perm.sign r.src := by
  rw [r.tgt_eq, Perm.sign_mul, Perm.sign_swap r.rect.left_ne_right, mul_neg_one]

end EmptyRectB

/-- The pull-back of a sign assignment under the reflection of the torus in the diagonal,
multiplied by the sign of the initial grid state: the sign of an empty rectangle `r` is the sign
of the permutation `r.src` times the sign of the reflected rectangle.  The reflection exchanges
vertical and horizontal annuli, so the plain pull-back has the two annulus rules exchanged; the
sign of the initial state changes along every rectangle, which exchanges them back and keeps the
rule for the two decompositions of a domain.  So this is a sign assignment. -/
def SignAssignment.transpose (S : SignAssignment n) : SignAssignment n where
  sign r := Perm.sign r.src * S.sign r.transpose
  sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 := by
    have h := S.sq r₁.transpose r₂.transpose r₁'.transpose r₂'.transpose
      (by rw [EmptyRectB.transpose_tgt, EmptyRectB.transpose_src, h1])
      (by rw [EmptyRectB.transpose_tgt, EmptyRectB.transpose_src, h2])
      (by rw [EmptyRectB.transpose_src, EmptyRectB.transpose_src, h3])
      (by rw [EmptyRectB.transpose_tgt, EmptyRectB.transpose_tgt, h4])
      (by funext p; rw [EmptyRectB.juxt_transpose, EmptyRectB.juxt_transpose, h5])
      (h6.map EmptyRectB.transpose_injective)
    rw [← h1, ← h2, ← h3, r₁.sign_tgt, r₁'.sign_tgt, ← h3]
    generalize Perm.sign r₁.src = a
    generalize S.sign r₁.transpose = b at h ⊢
    generalize S.sign r₂.transpose = c at h ⊢
    generalize S.sign r₁'.transpose = d at h ⊢
    generalize S.sign r₂'.transpose = e at h ⊢
    revert a b c d e
    decide
  vert r₁ r₂ h1 h := by
    obtain ⟨a, b, hab, h⟩ := h
    have h2 := S.horiz r₁.transpose r₂.transpose
      (by rw [EmptyRectB.transpose_tgt, EmptyRectB.transpose_src, h1]) ⟨a, b, hab, by
        funext p
        rw [EmptyRectB.juxt_transpose, h]
        rfl⟩
    rw [← h1, r₁.sign_tgt]
    generalize Perm.sign r₁.src = a at h2 ⊢
    generalize S.sign r₁.transpose = b at h2 ⊢
    generalize S.sign r₂.transpose = c at h2 ⊢
    revert a b c
    decide
  horiz r₁ r₂ h1 h := by
    obtain ⟨a, b, hab, h⟩ := h
    have h2 := S.vert r₁.transpose r₂.transpose
      (by rw [EmptyRectB.transpose_tgt, EmptyRectB.transpose_src, h1]) ⟨a, b, hab, by
        funext p
        rw [EmptyRectB.juxt_transpose, h]
        rfl⟩
    rw [← h1, r₁.sign_tgt]
    generalize Perm.sign r₁.src = a at h2 ⊢
    generalize S.sign r₁.transpose = b at h2 ⊢
    generalize S.sign r₂.transpose = c at h2 ⊢
    revert a b c
    decide

end Grid
