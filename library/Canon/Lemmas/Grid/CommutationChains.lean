/-
The 2-chains of the pentagons and hexagons of a commutation of two adjacent columns of a grid
diagram, written on the cells of the diagram.
-/
import Canon.Lemmas.Grid.Juxt

/-!
# The chains of pentagons and hexagons

Let `i` and `j` be two adjacent columns of the toroidal grid of size `n`, with `j` to the right
of `i`; the vertical circle between them is the circle `j`.  A commutation of the two columns
replaces this circle by a curve that meets it in two points `a` and `b`; the point `a` lies at
the bottom of the row `ra` and the point `b` at the bottom of the row `rb`.  Pentagons and
hexagons are counted through empty rectangles with a side on the circle `j`: a pentagon is such
a rectangle whose side on the circle `j` passes the point `a` (or, for the pentagons of the
opposite direction, the point `b`), a hexagon is one whose side passes both points in the right
order.  What changes is the 2-chain attached to the rectangle, and so the decorations that it
contains.

## Main definitions

* `Grid.colShift i j a b`: the cells of the column `j` minus the cells of the column `i`, in the
  rows of the arc from `a` to `b`; `Grid.colDelta i j`: the column `j` minus the column `i`.
* `Grid.swapChain i j r`: the 2-chain of the rectangle `r` with the columns `i`, `j` exchanged.
* `Grid.PentCond j c r`, `Grid.pentChain f s c r`: the rectangle `r` has a side on the circle `j`
  that passes the bottom of the row `c`; the 2-chain of the pentagon.
* `Grid.HexCond j ra rb r`, `Grid.hexChain i j ra rb r`: the same for hexagons.
* `Grid.pentJuxtTerm`, `Grid.hexJuxtTerm`: the contributions of a juxtaposition of two empty
  rectangles to the chain-map identity of the pentagons and to the homotopy identity of the
  hexagons, as functions of the 2-chain of the juxtaposition and of the final state.

## Main results

* `Grid.swapChain_nonneg`, `Grid.pentChain_nonneg`, `Grid.hexChain_nonneg`: these 2-chains have no
  negative multiplicities.
* `Grid.pentChain_swap`: exchanging the two columns in the 2-chain of a pentagon exchanges the
  roles of the two columns.
-/

namespace Grid

variable {n : ℕ}

/-- The cells of the column `j` minus the cells of the column `i`, in the rows of the half-open
cyclic arc from `a` to `b`. -/
def colShift (i j a b : Fin n) : Fin n × Fin n → ℤ := fun p =>
  arcInd a b p.2 * ((if p.1 = j then 1 else 0) - (if p.1 = i then 1 else 0))

/-- The cells of the column `j` minus the cells of the column `i`. -/
def colDelta (i j : Fin n) : Fin n × Fin n → ℤ := fun p =>
  (if p.1 = j then 1 else 0) - (if p.1 = i then 1 else 0)

/-- The 2-chain of a rectangle with the columns `i` and `j` exchanged. -/
def swapChain (i j : Fin n) (r : RectB n) : Fin n × Fin n → ℤ := fun p =>
  r.chain (Equiv.swap i j p.1, p.2)

/-- The rectangle `r` has its right or its left side on the vertical circle `j`, and this side
passes the bottom of the row `c`. -/
def PentCond (j c : Fin n) (r : RectB n) : Prop :=
  (r.right = j ∨ r.left = j) ∧ InArc r.bottom r.top c

instance (j c : Fin n) : DecidablePred (PentCond j c) := fun r => by
  unfold PentCond; infer_instance

/-- The 2-chain of the pentagon of a rectangle `r` with a side on the circle between the columns
`f` and `s` that passes the bottom of the row `c`: in the column `f` the rows of `r` below the
row `c`, in the column `s` the rows of `r` from the row `c` on, and outside these two columns the
cells of `r`. -/
def pentChain (f s c : Fin n) (r : RectB n) : Fin n × Fin n → ℤ := fun p =>
  if p.1 = f then arcInd r.bottom c p.2 else if p.1 = s then arcInd c r.top p.2 else r.chain p

/-- The rectangle `r` has a side on the vertical circle `j` that passes the bottoms of the rows
`ra` and `rb`, in the order in which a hexagon meets them: for a right side first `rb`, then
`ra`, for a left side first `ra`, then `rb`, going upwards. -/
def HexCond (j ra rb : Fin n) (r : RectB n) : Prop :=
  (r.right = j ∧ InArc r.bottom r.top rb ∧ InArc rb r.top ra) ∨
    (r.left = j ∧ InArc r.bottom r.top ra ∧ InArc ra r.top rb)

instance (j ra rb : Fin n) : DecidablePred (HexCond j ra rb) := fun r => by
  unfold HexCond; infer_instance

/-- The 2-chain of the hexagon of a rectangle `r` with a side on the circle `j` between the
columns `i` and `j`: for a right side, the cells of `r` with the column `i` replaced by the
column `j` in the rows from `rb` to `ra`; for a left side, the cells of `r` with the column `j`
replaced by the column `i` in the rows from `ra` to `rb`. -/
def hexChain (i j ra rb : Fin n) (r : RectB n) : Fin n × Fin n → ℤ :=
  if r.right = j then r.chain + colShift i j rb ra else r.chain - colShift i j ra rb

section Terms

variable {M : Type*} [AddCommGroup M]

/-- The contribution of a juxtaposition with 2-chain `D` and final state `z` to the chain-map
identity of the pentagons through the bottom of the row `ra`, for a quantity `F` of 2-chains and
states: it vanishes unless `D` jumps by `±1` across the circle `j` in the row `ra`. -/
def pentJuxtTerm (i j ra : Fin n) (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M)
    (D : Fin n × Fin n → ℤ) (z : Equiv.Perm (Fin n)) : M :=
  if D (i, ra) - D (j, ra) = 1 then F (D + colShift i j (z j) ra) z
  else if D (i, ra) - D (j, ra) = -1 then F (D + colShift i j (z j) ra - colDelta i j) z
  else 0

/-- The contribution of a juxtaposition with 2-chain `D` and final state `z` to the homotopy
identity of the hexagons. -/
def hexJuxtTerm (i j ra rb : Fin n) (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M)
    (D : Fin n × Fin n → ℤ) (z : Equiv.Perm (Fin n)) : M :=
  if D (i, ra) - D (j, ra) = 1 ∧ D (i, rb) - D (j, rb) = 1 ∧
      InArc (finRotate n ra) (finRotate n rb) (z j) then
    F (D + colShift i j rb ra) z
  else if D (i, ra) - D (j, ra) = -1 ∧ D (i, rb) - D (j, rb) = -1 ∧
      ¬ InArc (finRotate n ra) (finRotate n rb) (z j) then
    F (D + colShift i j rb ra - colDelta i j) z
  else 0

end Terms

/-- The 2-chain of a rectangle with two columns exchanged has no negative multiplicities. -/
theorem swapChain_nonneg (i j : Fin n) (r : RectB n) (p : Fin n × Fin n) :
    0 ≤ swapChain i j r p := by
  unfold swapChain RectB.chain
  split_ifs <;> norm_num

/-- The 2-chain of a pentagon has no negative multiplicities. -/
theorem pentChain_nonneg (f s c : Fin n) (r : RectB n) (p : Fin n × Fin n) :
    0 ≤ pentChain f s c r p := by
  have ha : ∀ a b q : Fin n, 0 ≤ arcInd a b q := fun a b q => by
    unfold arcInd
    split_ifs <;> norm_num
  unfold pentChain
  split_ifs
  · exact ha _ _ _
  · exact ha _ _ _
  · unfold RectB.chain
    split_ifs <;> norm_num

/-- The 2-chain of a hexagon has no negative multiplicities. -/
theorem hexChain_nonneg {i j : Fin n} (hij : (i : ℕ) + 1 = j) (ra rb : Fin n)
    (r : RectB n) (h : HexCond j ra rb r) (p : Fin n × Fin n) : 0 ≤ hexChain i j ra rb r p := by
  have hi := i.isLt
  have hj := j.isLt
  have hl := r.left.isLt
  have hr := r.right.isLt
  have hne := r.left_ne_right
  unfold hexChain
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [if_pos h1]
    simp only [Pi.add_apply, RectB.chain_apply, colShift, arcInd]
    by_cases hpi : p.1 = i
    · have hpj : p.1 ≠ j := fun h => by rw [hpi] at h; rw [← h] at hij; omega
      have hin : InArc r.left r.right p.1 := by
        rw [hpi, h1]
        simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at hne h1 ⊢
        omega
      rw [if_pos hin, if_pos hpi, if_neg hpj]
      simp only [InArc, Fin.lt_def, Fin.le_def] at h2 h3 ⊢
      split_ifs <;> omega
    · rw [if_neg hpi]
      split_ifs <;> norm_num
  · have h1' : r.right ≠ j := fun h => hne (h1.trans h.symm)
    rw [if_neg h1']
    simp only [Pi.sub_apply, RectB.chain_apply, colShift, arcInd]
    by_cases hpj : p.1 = j
    · have hpi : p.1 ≠ i := fun h => by rw [hpj] at h; rw [h] at hij; omega
      have hin : InArc r.left r.right p.1 := by
        rw [hpj, h1]
        simp only [InArc, Fin.lt_def, Fin.le_def, ne_eq, Fin.ext_iff] at hne h1 h1' ⊢
        omega
      rw [if_pos hin, if_pos hpj, if_neg hpi]
      simp only [InArc, Fin.lt_def, Fin.le_def] at h2 h3 ⊢
      split_ifs <;> omega
    · rw [if_neg hpj]
      split_ifs <;> norm_num

/-- Exchanging the two columns in the 2-chain of a pentagon exchanges the roles of the two
columns. -/
theorem pentChain_swap {i j : Fin n} (hij : i ≠ j) (c : Fin n) (r : RectB n)
    (p : Fin n × Fin n) :
    pentChain j i c r (Equiv.swap i j p.1, p.2) = pentChain i j c r p := by
  unfold pentChain
  by_cases h1 : p.1 = i
  · rw [if_pos (by rw [h1, Equiv.swap_apply_left]), if_pos h1]
  · by_cases h2 : p.1 = j
    · rw [if_neg (by rw [h2, Equiv.swap_apply_right]; exact hij),
        if_pos (by rw [h2, Equiv.swap_apply_right]), if_neg h1, if_pos h2]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg h2, if_neg h1, if_neg h1, if_neg h2]

end Grid
