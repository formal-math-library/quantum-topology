import Canon.Lemmas.Grid.AlexanderIntegral
import Canon.Lemmas.Grid.GradingRect
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Maslov and Alexander functions do not depend on the cut

The Maslov function `Grid.Diagram.maslov` and the Alexander functions `Grid.Diagram.alexander`
of a grid diagram are defined by counting pairs of points in a fundamental square of the torus.
This file proves Lemmas 2.4 and 2.6 of Manolescu, Ozsváth, Szabó and Thurston, *On combinatorial
link Floer homology*: the two functions do not change when the torus is cut open along another
vertical or horizontal circle, that is, when the leftmost column is moved to the far right or the
top row to the bottom.  It also proves that they do not change under the reflection in the
diagonal, how they change when the two kinds of decorations are exchanged and when the diagram
is turned by a quarter turn, that the Alexander function takes half-integral values, and that a
function on grid states that does not change across empty rectangles is constant.

The proof for the vertical cut is a computation: moving the first index to the end of a sum over
ordered pairs of indices loses the pairs that begin with this index and gains the pairs that end
with it (`Grid.sum_sum_ite_rotate`).  For the Alexander function the boundary terms cancel
because every row contains one `O` and one `X` of the same component.  The horizontal cut is
reduced to the vertical one by the reflection in the diagonal.

## Main results

* `Grid.Diagram.maslov_mul_finRotate`, `Grid.Diagram.maslov_finRotate_mul`: Lemma 2.4.
* `Grid.Diagram.alexander_mul_finRotate`, `Grid.Diagram.alexander_finRotate_mul`: Lemma 2.6.
* `Grid.Diagram.maslov_inv`, `Grid.Diagram.alexander_inv`: the reflection in the diagonal.
* `Grid.Diagram.alexander_of_exchange`, `Grid.Diagram.maslov_sub_maslov_of_exchange`: the
  exchange of the two kinds of decorations.
* `Grid.Diagram.exists_int_two_mul_alexander`: twice the Alexander function is an integer.
* `Grid.Diagram.maslov_mul_neg`, `Grid.Diagram.alexander_mul_neg`: the reflection in a vertical
  line.
* `Grid.Diagram.maslov_quarter_turn`, `Grid.Diagram.alexander_quarter_turn`: the quarter turn,
  which gives a diagram of the mirror image.
* `Grid.Diagram.maslov_half_turn`, `Grid.Diagram.alexander_half_turn`: the half turn.
* `Grid.Diagram.maslov_finCycle`, `Grid.Diagram.alexander_finCycle`: the cyclic permutations of
  rows and columns, in the form of the grid move `Grid.Diagram.IsCyclicPermutation`.
* `Grid.eq_of_forall_emptyRect`: the grid states are connected by empty rectangles.
-/

namespace Grid

open Finset Equiv

variable {m : ℕ}

/-! ### Moving the first index to the end -/

/-- The cyclic shift changes the strict order of two indices only when one of them is the last
index. -/
theorem ite_lt_eq_finRotate (i j : Fin (m + 1)) :
    (if i < j then 1 else 0 : ℤ) = (if finRotate (m + 1) i < finRotate (m + 1) j then 1 else 0)
      + (if finRotate (m + 1) j = 0 then 1 else 0)
      - (if finRotate (m + 1) i = 0 then 1 else 0) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.lt_def, Fin.ext_iff, coe_finRotate, Fin.val_last, Fin.val_zero]
  by_cases hi' : (i : ℕ) = m <;> by_cases hj' : (j : ℕ) = m <;>
    simp only [hi', hj', if_true, if_false] <;> split_ifs <;> first | omega | contradiction

/-- The cyclic shift changes the weak order of two indices only when one of them is the last
index. -/
theorem ite_le_eq_finRotate (i j : Fin (m + 1)) :
    (if i ≤ j then 1 else 0 : ℤ) = (if finRotate (m + 1) i ≤ finRotate (m + 1) j then 1 else 0)
      + (if finRotate (m + 1) j = 0 then 1 else 0)
      - (if finRotate (m + 1) i = 0 then 1 else 0) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.le_def, Fin.ext_iff, coe_finRotate, Fin.val_last, Fin.val_zero]
  by_cases hi' : (i : ℕ) = m <;> by_cases hj' : (j : ℕ) = m <;>
    simp only [hi', hj', if_true, if_false] <;> split_ifs <;> first | omega | contradiction

/-- Moving the first index to the end in a sum over ordered pairs of indices. -/
theorem sum_sum_mul_finRotate (c : Fin (m + 1) → Fin (m + 1) → ℤ)
    (hc : ∀ i j, c i j = c (finRotate (m + 1) i) (finRotate (m + 1) j)
      + (if finRotate (m + 1) j = 0 then 1 else 0) - (if finRotate (m + 1) i = 0 then 1 else 0))
    (F : Fin (m + 1) → Fin (m + 1) → ℤ) :
    ∑ i, ∑ j, c i j * F (finRotate (m + 1) i) (finRotate (m + 1) j) =
      ∑ i, ∑ j, c i j * F i j + ∑ i, F i 0 - ∑ j, F 0 j := by
  set ρ := finRotate (m + 1)
  have h1 : ∑ i, ∑ j, c i j * F (ρ i) (ρ j) = ∑ a, ∑ b,
      (c a b + (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0)) * F a b := by
    rw [← Equiv.sum_comp ρ (fun a => ∑ b,
      (c a b + (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0)) * F a b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp ρ (fun b =>
      (c (ρ i) b + (if b = 0 then 1 else 0) - (if ρ i = 0 then 1 else 0)) * F (ρ i) b)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc i j]
  rw [h1]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The number of indices below a given one. -/
theorem sum_ite_lt (w : Fin (m + 1)) : ∑ v : Fin (m + 1), (if v < w then 1 else 0 : ℤ) = w := by
  rw [Finset.sum_boole, Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- The number of indices not above a given one. -/
theorem sum_ite_le (w : Fin (m + 1)) :
    ∑ v : Fin (m + 1), (if v ≤ w then 1 else 0 : ℤ) = w + 1 := by
  rw [Finset.sum_boole, Finset.filter_ge_eq_Iic, Fin.card_Iic]
  push_cast
  rfl

/-- The number of indices above a given one. -/
theorem sum_ite_gt (w : Fin (m + 1)) :
    ∑ v : Fin (m + 1), (if w < v then 1 else 0 : ℤ) = m - w := by
  rw [Finset.sum_boole, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  have := w.isLt
  omega

/-- The number of indices not below a given one. -/
theorem sum_ite_ge (w : Fin (m + 1)) :
    ∑ v : Fin (m + 1), (if w ≤ v then 1 else 0 : ℤ) = m + 1 - w := by
  rw [Finset.sum_boole, Finset.filter_le_eq_Ici, Fin.card_Ici]
  have := w.isLt
  omega

/-- A sum over two finite sets of indices as a sum over all pairs of indices. -/
theorem sum_sum_eq_sum_sum_ite {n : ℕ} (S T : Finset (Fin n)) (c R : Fin n → Fin n → Prop)
    [DecidableRel c] [DecidableRel R] :
    ∑ i ∈ S, ∑ j ∈ T, (if c i j ∧ R i j then 1 else 0 : ℤ) =
      ∑ i, ∑ j, (if c i j then 1 else 0) * (if i ∈ S ∧ j ∈ T ∧ R i j then 1 else 0) := by
  rw [← Finset.sum_ite_mem_eq S]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [if_pos hi, ← Finset.sum_ite_mem_eq T]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ T <;> by_cases h1 : c i j <;> by_cases h2 : R i j <;> simp [hi, hj, h1, h2]
  · rw [if_neg hi]
    exact (Finset.sum_eq_zero fun j _ => by simp [hi]).symm

/-- **Moving the first index to the end** in a count of pairs of indices `i ∈ S`, `j ∈ T` that
are in the order `c` and satisfy a relation `R`: the pairs with `i = 0` are lost and the pairs
with `j = 0` are gained. -/
theorem sum_sum_ite_rotate (c : Fin (m + 1) → Fin (m + 1) → Prop) [DecidableRel c]
    (hc : ∀ i j, (if c i j then 1 else 0 : ℤ) =
      (if c (finRotate (m + 1) i) (finRotate (m + 1) j) then 1 else 0)
        + (if finRotate (m + 1) j = 0 then 1 else 0)
        - (if finRotate (m + 1) i = 0 then 1 else 0))
    (S T : Finset (Fin (m + 1))) (R : Fin (m + 1) → Fin (m + 1) → Prop) [DecidableRel R] :
    ∑ i ∈ S.map (finRotate (m + 1)).symm.toEmbedding,
      ∑ j ∈ T.map (finRotate (m + 1)).symm.toEmbedding,
        (if c i j ∧ R (finRotate (m + 1) i) (finRotate (m + 1) j) then 1 else 0 : ℤ) =
      ∑ i ∈ S, ∑ j ∈ T, (if c i j ∧ R i j then 1 else 0)
        + (if (0 : Fin (m + 1)) ∈ T then ∑ i ∈ S, (if R i 0 then 1 else 0) else 0)
        - (if (0 : Fin (m + 1)) ∈ S then ∑ j ∈ T, (if R 0 j then 1 else 0) else 0) := by
  set ρ := finRotate (m + 1)
  rw [sum_sum_eq_sum_sum_ite, sum_sum_eq_sum_sum_ite]
  have h := sum_sum_mul_finRotate (fun i j => if c i j then 1 else 0) hc
    (fun a b => if a ∈ S ∧ b ∈ T ∧ R a b then 1 else 0)
  simp only [Finset.mem_map_equiv, Equiv.symm_symm]
  rw [h]
  congr 2
  · split_ifs with h0
    · rw [← Finset.sum_ite_mem_eq S]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> by_cases h2 : R i 0 <;> simp [hi, h0, h2]
    · exact Finset.sum_eq_zero fun i _ => by simp [h0]
  · split_ifs with h0
    · rw [← Finset.sum_ite_mem_eq T]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ T <;> by_cases h2 : R 0 j <;> simp [hj, h0, h2]
    · exact Finset.sum_eq_zero fun j _ => by simp [h0]

/-! ### The counts `I(A, B)` after moving the leftmost column to the far right -/

section Rotate

variable (x y σ τ : Perm (Fin (m + 1))) (s t : Finset (Fin (m + 1)))

/-- `I(x, y)` after moving the leftmost column to the far right. -/
theorem pairCount_statePoints_statePoints_rotate :
    (pairCount (statePointsB (x * finRotate (m + 1))) (statePointsB (y * finRotate (m + 1))) : ℤ) =
      pairCount (statePointsB x) (statePointsB y) + y 0 - (m - x 0) := by
  rw [pairCount_statePoints_statePoints, pairCount_statePoints_statePoints]
  have h := sum_sum_ite_rotate (fun i j => i < j) ite_lt_eq_finRotate univ univ
    (fun a b => x a < y b)
  rw [Finset.map_univ_equiv] at h
  simp only [Finset.mem_univ, if_true] at h
  rw [Equiv.sum_comp x (fun v => if v < y 0 then (1 : ℤ) else 0), sum_ite_lt,
    Equiv.sum_comp y (fun v => if x 0 < v then (1 : ℤ) else 0), sum_ite_gt] at h
  exact h

/-- `I(x, O)` after moving the leftmost column to the far right. -/
theorem pairCount_statePoints_markPoints_rotate :
    (pairCount (statePointsB (x * finRotate (m + 1)))
        (markPoints (σ * finRotate (m + 1)) (s.map (finRotate (m + 1)).symm.toEmbedding)) : ℤ) =
      pairCount (statePointsB x) (markPoints σ s)
        + (if (0 : Fin (m + 1)) ∈ s then (σ 0 : ℤ) + 1 else 0)
        - ∑ j ∈ s, (if x 0 ≤ σ j then 1 else 0) := by
  rw [pairCount_statePoints_markPoints, pairCount_statePoints_markPoints]
  have h := sum_sum_ite_rotate (fun i j => i ≤ j) ite_le_eq_finRotate univ s
    (fun a b => x a ≤ σ b)
  rw [Finset.map_univ_equiv] at h
  simp only [Finset.mem_univ, if_true] at h
  rw [Equiv.sum_comp x (fun v => if v ≤ σ 0 then (1 : ℤ) else 0), sum_ite_le] at h
  exact h

/-- `I(O, x)` after moving the leftmost column to the far right. -/
theorem pairCount_markPoints_statePoints_rotate :
    (pairCount (markPoints (σ * finRotate (m + 1)) (s.map (finRotate (m + 1)).symm.toEmbedding))
        (statePointsB (x * finRotate (m + 1))) : ℤ) =
      pairCount (markPoints σ s) (statePointsB x)
        + ∑ i ∈ s, (if σ i < x 0 then 1 else 0)
        - (if (0 : Fin (m + 1)) ∈ s then (m : ℤ) - σ 0 else 0) := by
  rw [pairCount_markPoints_statePoints, pairCount_markPoints_statePoints]
  have h := sum_sum_ite_rotate (fun i j => i < j) ite_lt_eq_finRotate s univ
    (fun a b => σ a < x b)
  rw [Finset.map_univ_equiv] at h
  simp only [Finset.mem_univ, if_true] at h
  rw [Equiv.sum_comp x (fun v => if σ 0 < v then (1 : ℤ) else 0), sum_ite_gt] at h
  exact h

/-- `I(O, O')` after moving the leftmost column to the far right. -/
theorem pairCount_markPoints_markPoints_rotate :
    (pairCount (markPoints (σ * finRotate (m + 1)) (s.map (finRotate (m + 1)).symm.toEmbedding))
        (markPoints (τ * finRotate (m + 1)) (t.map (finRotate (m + 1)).symm.toEmbedding)) : ℤ) =
      pairCount (markPoints σ s) (markPoints τ t)
        + (if (0 : Fin (m + 1)) ∈ t then ∑ i ∈ s, (if σ i < τ 0 then 1 else 0) else 0)
        - (if (0 : Fin (m + 1)) ∈ s then ∑ j ∈ t, (if σ 0 < τ j then 1 else 0) else 0) := by
  rw [pairCount_markPoints_markPoints, pairCount_markPoints_markPoints]
  exact sum_sum_ite_rotate (fun i j => i < j) ite_lt_eq_finRotate s t (fun a b => σ a < τ b)

/-- `I(x, O) + I(O, x)` after moving the leftmost column to the far right. -/
theorem symPairCount_statePoints_markPoints_rotate :
    symPairCount (statePointsB (x * finRotate (m + 1)))
        (markPoints (σ * finRotate (m + 1)) (s.map (finRotate (m + 1)).symm.toEmbedding)) =
      symPairCount (statePointsB x) (markPoints σ s)
        + (if (0 : Fin (m + 1)) ∈ s then 2 * (σ 0 : ℤ) + 1 - m else 0)
        + ∑ j ∈ s, ((if σ j < x 0 then 1 else 0) - (if x 0 ≤ σ j then 1 else 0)) := by
  unfold symPairCount
  rw [pairCount_statePoints_markPoints_rotate, pairCount_markPoints_statePoints_rotate,
    Finset.sum_sub_distrib]
  split_ifs <;> ring

/-- `I(O', O) + I(O, O')` after moving the leftmost column to the far right, for all the
decorations `O'` of one kind. -/
theorem symPairCount_markPoints_markPoints_rotate :
    symPairCount (markPoints (τ * finRotate (m + 1)) univ)
        (markPoints (σ * finRotate (m + 1)) (s.map (finRotate (m + 1)).symm.toEmbedding)) =
      symPairCount (markPoints τ univ) (markPoints σ s)
        + (if (0 : Fin (m + 1)) ∈ s then 2 * (σ 0 : ℤ) - m else 0)
        + ∑ j ∈ s, ((if σ j < τ 0 then 1 else 0) - (if τ 0 < σ j then 1 else 0)) := by
  unfold symPairCount
  rw [show markPoints (τ * finRotate (m + 1)) univ = markPoints (τ * finRotate (m + 1))
    (univ.map (finRotate (m + 1)).symm.toEmbedding) by rw [Finset.map_univ_equiv]]
  rw [pairCount_markPoints_markPoints_rotate, pairCount_markPoints_markPoints_rotate,
    Finset.sum_sub_distrib]
  simp only [Finset.mem_univ, if_true]
  rw [Equiv.sum_comp τ (fun v => if v < σ 0 then (1 : ℤ) else 0), sum_ite_lt,
    Equiv.sum_comp τ (fun v => if σ 0 < v then (1 : ℤ) else 0), sum_ite_gt]
  split_ifs <;> ring

end Rotate

/-- Four times the Alexander function of a component, as a function of the two permutations of
a grid diagram, of the state and of the set `s` of the columns of the component. -/
def alexanderNum {n : ℕ} (O X x : Perm (Fin n)) (s : Finset (Fin n)) : ℤ :=
  2 * (symPairCount (statePointsB x) (markPoints X s)
      - symPairCount (statePointsB x) (markPoints O s))
    - (symPairCount (markPoints X univ) (markPoints X s)
      - symPairCount (markPoints X univ) (markPoints O s))
    - (symPairCount (markPoints O univ) (markPoints X s)
      - symPairCount (markPoints O univ) (markPoints O s))
    - 2 * ((s.card : ℤ) - 1)

/-- The Alexander function is a quarter of `Grid.alexanderNum`. -/
theorem Diagram.alexander_eq_mkRat {n : ℕ} (G : Diagram n) (x : Perm (Fin n))
    (c : G.Component) : G.alexander x c = mkRat (alexanderNum G.O G.X x (G.columns c)) 4 :=
  rfl

/-- Moving the leftmost column to the far right does not change `Grid.alexanderNum`, for a set
of columns that meets every row in as many `O`s as `X`s. -/
theorem alexanderNum_rotate (O X x : Perm (Fin (m + 1))) (s : Finset (Fin (m + 1)))
    (hrow : ∀ f : Fin (m + 1) → ℤ, ∑ j ∈ s, f (O j) = ∑ j ∈ s, f (X j)) :
    alexanderNum (O * finRotate (m + 1)) (X * finRotate (m + 1)) (x * finRotate (m + 1))
      (s.map (finRotate (m + 1)).symm.toEmbedding) = alexanderNum O X x s := by
  unfold alexanderNum
  rw [symPairCount_statePoints_markPoints_rotate, symPairCount_statePoints_markPoints_rotate,
    symPairCount_markPoints_markPoints_rotate, symPairCount_markPoints_markPoints_rotate,
    symPairCount_markPoints_markPoints_rotate, symPairCount_markPoints_markPoints_rotate,
    Finset.card_map]
  have h1 := hrow fun v => (if v < x 0 then 1 else 0) - (if x 0 ≤ v then 1 else 0)
  have h2 := hrow fun v => (if v < X 0 then 1 else 0) - (if X 0 < v then 1 else 0)
  have h3 := hrow fun v => (if v < O 0 then 1 else 0) - (if O 0 < v then 1 else 0)
  split_ifs <;> linarith

/-! ### Reflection in the diagonal -/

section Transpose

variable {n : ℕ}

/-- Exchanging the two coordinates of all points does not change `I(A, B)`. -/
theorem pairCount_image_swap (A B : Finset (ℕ × ℕ)) :
    pairCount (A.image Prod.swap) (B.image Prod.swap) = pairCount A B := by
  have h1 := pairCount_image_image A B Prod.swap_injective Prod.swap_injective
  have h2 := pairCount_image_image A B (f := id) (g := id) Function.injective_id
    Function.injective_id
  rw [Finset.image_id, Finset.image_id] at h2
  have h3 : (pairCount (A.image Prod.swap) (B.image Prod.swap) : ℤ) = pairCount A B := by
    rw [h1, h2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact if_congr and_comm rfl rfl
  exact_mod_cast h3

/-- The points of the inverse of a state are the points of the state with their coordinates
exchanged. -/
theorem statePoints_inv (x : Perm (Fin n)) :
    statePointsB x⁻¹ = (statePointsB x).image Prod.swap := by
  unfold statePointsB
  rw [Finset.image_image]
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Prod.swap_prod_mk]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨x⁻¹ i, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x i, by simp⟩

/-- The decorations recorded by the inverse permutation, in the rows of the decorations of the
columns `s`, are the decorations of the columns `s` with their coordinates exchanged. -/
theorem markPoints_inv (σ : Perm (Fin n)) (s : Finset (Fin n)) :
    markPoints σ⁻¹ (s.image σ) = (markPoints σ s).image Prod.swap := by
  unfold markPoints
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun j _ => ?_
  simp

/-- All the decorations recorded by the inverse permutation are all the decorations with their
coordinates exchanged. -/
theorem markPoints_inv_univ (σ : Perm (Fin n)) :
    markPoints σ⁻¹ univ = (markPoints σ univ).image Prod.swap := by
  rw [← markPoints_inv, Finset.image_univ_equiv]

/-- Reflecting the decorations and the state in the diagonal does not change
`Grid.alexanderNum`, for a set of columns whose `O`s and `X`s lie in the same rows. -/
theorem alexanderNum_inv (O X x : Perm (Fin n)) (s : Finset (Fin n))
    (hs : s.image O = s.image X) :
    alexanderNum O⁻¹ X⁻¹ x⁻¹ (s.image O) = alexanderNum O X x s := by
  unfold alexanderNum
  rw [statePoints_inv, markPoints_inv_univ, markPoints_inv_univ, markPoints_inv O s, hs,
    markPoints_inv X s, Finset.card_image_of_injective _ X.injective]
  simp only [symPairCount, pairCount_image_swap]

end Transpose

/-- An index lies in the image of a set of indices under a permutation exactly when its
preimage lies in the set. -/
theorem mem_image_perm {n : ℕ} (σ : Perm (Fin n)) (s : Finset (Fin n)) (k : Fin n) :
    k ∈ s.image σ ↔ σ.symm k ∈ s := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
    rwa [Equiv.symm_apply_apply]
  · intro h
    exact Finset.mem_image.2 ⟨σ.symm k, h, Equiv.apply_symm_apply _ _⟩

namespace Diagram

section Components

variable {n : ℕ}

/-- The rows of the `O`s of a component are the rows of its `X`s. -/
theorem image_O_columns (G : Diagram n) (c : G.Component) :
    (G.columns c).image G.O = (G.columns c).image G.X := by
  ext k
  rw [mem_image_perm, mem_image_perm, G.mem_columns, G.mem_columns,
    ← G.comp_next (G.O.symm k), G.next_apply, Equiv.apply_symm_apply]

/-- After moving the leftmost column of a diagram to the far right, two columns carry the same
component exactly when the columns they come from do. -/
theorem comp_eq_comp_iff_of_mul_finRotate {G G' : Diagram n}
    (hO : G'.O = G.O * finRotate n) (hX : G'.X = G.X * finRotate n) (i j : Fin n) :
    G'.comp i = G'.comp j ↔ G.comp (finRotate n i) = G.comp (finRotate n j) := by
  have h : G'.next = (finRotate n)⁻¹ * G.next * (finRotate n)⁻¹⁻¹ := by
    unfold next
    rw [hO, hX]
    group
  rw [G'.comp_eq_comp_iff, G.comp_eq_comp_iff, h, Equiv.Perm.sameCycle_conj, inv_inv]

/-- The columns of a component after moving the leftmost column of a diagram to the far
right. -/
theorem columns_of_mul_finRotate {G G' : Diagram n}
    (hO : G'.O = G.O * finRotate n) (hX : G'.X = G.X * finRotate n) (i : Fin n) :
    G'.columns (G'.comp i) =
      (G.columns (G.comp (finRotate n i))).map (finRotate n).symm.toEmbedding := by
  ext k
  rw [Finset.mem_map_equiv, Equiv.symm_symm, G'.mem_columns, G.mem_columns,
    comp_eq_comp_iff_of_mul_finRotate hO hX]

/-- The columns of a component of the reflection of a diagram in the diagonal are the rows of
the component. -/
theorem columns_of_inv {G G' : Diagram n} (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹) (i : Fin n) :
    G'.columns (G'.comp (G.O i)) = (G.columns (G.comp i)).image G.O := by
  have h : G'.next = G.O * G.next⁻¹ * G.O⁻¹ := by
    unfold next
    rw [hO, hX]
    group
  ext k
  rw [mem_image_perm, G'.mem_columns, G.mem_columns, G'.comp_eq_comp_iff, G.comp_eq_comp_iff,
    h, Equiv.Perm.sameCycle_conj, Equiv.Perm.sameCycle_inv, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]

/-- Every diagram has a reflection in the diagonal. -/
theorem exists_inv (G : Diagram n) : ∃ H : Diagram n, H.O = G.O⁻¹ ∧ H.X = G.X⁻¹ :=
  ⟨⟨G.O⁻¹, G.X⁻¹, fun i h => G.O_ne_X (G.O⁻¹ i) (by
    conv_rhs => rw [h]
    simp)⟩, rfl, rfl⟩

end Components

/-! ### Independence of the cut -/

/-- Moving the leftmost column of a diagram and of a generator to the far right does not change
the Maslov function (positive grid number). -/
theorem maslov_mul_finRotate_succ (G G' : Diagram (m + 1))
    (hO : G'.O = G.O * finRotate (m + 1)) (x : Perm (Fin (m + 1))) :
    G'.maslov (x * finRotate (m + 1)) = G.maslov x := by
  unfold maslov symPairCount
  rw [hO, show markPoints (G.O * finRotate (m + 1)) univ = markPoints (G.O * finRotate (m + 1))
    (univ.map (finRotate (m + 1)).symm.toEmbedding) by rw [Finset.map_univ_equiv]]
  rw [pairCount_statePoints_statePoints_rotate, pairCount_statePoints_markPoints_rotate,
    pairCount_markPoints_statePoints_rotate, pairCount_markPoints_markPoints_rotate]
  simp only [Finset.mem_univ, if_true]
  rw [Equiv.sum_comp G.O (fun v => if x 0 ≤ v then (1 : ℤ) else 0), sum_ite_ge,
    Equiv.sum_comp G.O (fun v => if v < x 0 then (1 : ℤ) else 0), sum_ite_lt,
    Equiv.sum_comp G.O (fun v => if v < G.O 0 then (1 : ℤ) else 0), sum_ite_lt,
    Equiv.sum_comp G.O (fun v => if G.O 0 < v then (1 : ℤ) else 0), sum_ite_gt]
  ring

variable {n : ℕ}

/-- **Lemma 2.4 of Manolescu, Ozsváth, Szabó and Thurston, vertical cut.** Moving the leftmost
column of a diagram and of a generator to the far right does not change the Maslov function. -/
theorem maslov_mul_finRotate (G G' : Diagram n) (hO : G'.O = G.O * finRotate n)
    (x : Perm (Fin n)) : G'.maslov (x * finRotate n) = G.maslov x := by
  cases n with
  | zero =>
    have h : G' = G := by
      cases G
      cases G'
      congr 1
      exact Subsingleton.elim _ _
    rw [h, Subsingleton.elim (x * finRotate 0) x]
  | succ m => exact maslov_mul_finRotate_succ G G' hO x

/-- **Lemma 2.6 of Manolescu, Ozsváth, Szabó and Thurston, vertical cut.** Moving the leftmost
column of a diagram and of a generator to the far right does not change the Alexander function
of any component. -/
theorem alexander_mul_finRotate (G G' : Diagram n) (hO : G'.O = G.O * finRotate n)
    (hX : G'.X = G.X * finRotate n) (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander (x * finRotate n) (G'.comp i) = G.alexander x (G.comp (finRotate n i)) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [alexander_eq_mkRat, alexander_eq_mkRat, columns_of_mul_finRotate hO hX, hO, hX,
      alexanderNum_rotate _ _ _ _ (G.sum_columns_O_eq_sum_columns_X _)]

/-- Reflecting a diagram and a generator in the diagonal does not change the Maslov
function. -/
theorem maslov_inv (G G' : Diagram n) (hO : G'.O = G.O⁻¹) (x : Perm (Fin n)) :
    G'.maslov x⁻¹ = G.maslov x := by
  unfold maslov symPairCount
  rw [hO, statePoints_inv, markPoints_inv_univ]
  simp only [pairCount_image_swap]

/-- Reflecting a diagram and a generator in the diagonal does not change the Alexander function
of any component. -/
theorem alexander_inv (G G' : Diagram n) (hO : G'.O = G.O⁻¹) (hX : G'.X = G.X⁻¹)
    (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander x⁻¹ (G'.comp (G.O i)) = G.alexander x (G.comp i) := by
  rw [alexander_eq_mkRat, alexander_eq_mkRat, columns_of_inv hO hX, hO, hX,
    alexanderNum_inv _ _ _ _ (G.image_O_columns _)]

/-- **Lemma 2.4 of Manolescu, Ozsváth, Szabó and Thurston, horizontal cut.** Moving the top row
of a diagram and of a generator to the bottom does not change the Maslov function. -/
theorem maslov_finRotate_mul (G G' : Diagram n) (hO : G'.O = finRotate n * G.O)
    (x : Perm (Fin n)) : G'.maslov (finRotate n * x) = G.maslov x := by
  obtain ⟨H, hHO, -⟩ := G.exists_inv
  obtain ⟨H', hHO', -⟩ := G'.exists_inv
  have h : H.O = H'.O * finRotate n := by
    rw [hHO, hHO', hO, mul_inv_rev, inv_mul_cancel_right]
  have h1 := maslov_mul_finRotate H' H h (finRotate n * x)⁻¹
  rw [mul_inv_rev, inv_mul_cancel_right] at h1
  rw [← maslov_inv G H hHO x, ← maslov_inv G' H' hHO' (finRotate n * x), mul_inv_rev, h1]

/-- **Lemma 2.6 of Manolescu, Ozsváth, Szabó and Thurston, horizontal cut.** Moving the top row
of a diagram and of a generator to the bottom does not change the Alexander function of any
component. -/
theorem alexander_finRotate_mul (G G' : Diagram n) (hO : G'.O = finRotate n * G.O)
    (hX : G'.X = finRotate n * G.X) (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander (finRotate n * x) (G'.comp i) = G.alexander x (G.comp i) := by
  obtain ⟨H, hHO, hHX⟩ := G.exists_inv
  obtain ⟨H', hHO', hHX'⟩ := G'.exists_inv
  have h : H.O = H'.O * finRotate n := by
    rw [hHO, hHO', hO, mul_inv_rev, inv_mul_cancel_right]
  have h' : H.X = H'.X * finRotate n := by
    rw [hHX, hHX', hX, mul_inv_rev, inv_mul_cancel_right]
  have h1 := alexander_mul_finRotate H' H h h' (finRotate n * x)⁻¹ (G.O i)
  rw [mul_inv_rev, inv_mul_cancel_right] at h1
  have h2 : finRotate n (G.O i) = G'.O i := by rw [hO, Equiv.Perm.mul_apply]
  rw [← alexander_inv G H hHO hHX x i, ← alexander_inv G' H' hHO' hHX' (finRotate n * x) i,
    mul_inv_rev, h1, h2]

end Diagram

/-! ### Exchanging the two kinds of decorations -/

section Exchange

variable {n : ℕ}

/-- Exchanging the two permutations changes the sign of `Grid.alexanderNum` plus
`2 * (s.card - 1)`. -/
theorem alexanderNum_exchange (O X x : Perm (Fin n)) (s : Finset (Fin n)) :
    alexanderNum X O x s = -alexanderNum O X x s - 4 * ((s.card : ℤ) - 1) := by
  unfold alexanderNum
  ring

namespace Diagram

/-- Exchanging the two kinds of decorations of a diagram does not change the components of its
link. -/
theorem comp_eq_comp_iff_of_exchange {G G' : Diagram n} (hO : G'.O = G.X) (hX : G'.X = G.O)
    (i j : Fin n) : G'.comp i = G'.comp j ↔ G.comp i = G.comp j := by
  have h : G'.next = G.next⁻¹ := by
    unfold next
    rw [hO, hX, mul_inv_rev, inv_inv]
  rw [G'.comp_eq_comp_iff, G.comp_eq_comp_iff, h, Equiv.Perm.sameCycle_inv]

/-- Exchanging the two kinds of decorations of a diagram, which reverses the orientation of its
link, changes the sign of the symmetrised Alexander function `A + (n_c - 1) / 2` of every
component `c`, where `n_c` is the number of `O`s on `c`. -/
theorem alexander_of_exchange (G G' : Diagram n) (hO : G'.O = G.X) (hX : G'.X = G.O)
    (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander x (G'.comp i) = -G.alexander x (G.comp i) - ((G.numO (G.comp i) : ℚ) - 1) := by
  have hc : G'.columns (G'.comp i) = G.columns (G.comp i) := by
    ext k
    rw [G'.mem_columns, G.mem_columns, comp_eq_comp_iff_of_exchange hO hX]
  rw [alexander_eq_mkRat, alexander_eq_mkRat, hc, hO, hX, alexanderNum_exchange,
    Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  unfold numO
  push_cast
  ring

/-- The counts `I(x, O) + I(O, x)` of the decorations of the components add up to the count of
all decorations. -/
theorem sum_symPairCount_statePoints_columns (G : Diagram n) (x σ : Perm (Fin n)) :
    ∑ c, symPairCount (statePointsB x) (markPoints σ (G.columns c)) =
      symPairCount (statePointsB x) (markPoints σ univ) := by
  have key : ∀ s : Finset (Fin n), symPairCount (statePointsB x) (markPoints σ s) =
      ∑ j ∈ s, (∑ i, (if i ≤ j ∧ x i ≤ σ j then (1 : ℤ) else 0)
        + ∑ i, (if j < i ∧ σ j < x i then (1 : ℤ) else 0)) := by
    intro s
    unfold symPairCount
    rw [pairCount_statePoints_markPoints, pairCount_markPoints_statePoints, Finset.sum_comm,
      ← Finset.sum_add_distrib]
  simp only [key]
  exact Finset.sum_fiberwise univ G.comp _

/-- The counts `I(O', O) + I(O, O')` of the decorations of the components against all
decorations of one kind add up to the count of all decorations. -/
theorem sum_symPairCount_markPoints_columns (G : Diagram n) (τ σ : Perm (Fin n)) :
    ∑ c, symPairCount (markPoints τ univ) (markPoints σ (G.columns c)) =
      symPairCount (markPoints τ univ) (markPoints σ univ) := by
  have key : ∀ s : Finset (Fin n), symPairCount (markPoints τ univ) (markPoints σ s) =
      ∑ j ∈ s, (∑ i, (if i < j ∧ τ i < σ j then (1 : ℤ) else 0)
        + ∑ i, (if j < i ∧ σ j < τ i then (1 : ℤ) else 0)) := by
    intro s
    unfold symPairCount
    rw [pairCount_markPoints_markPoints, pairCount_markPoints_markPoints, Finset.sum_comm,
      ← Finset.sum_add_distrib]
  simp only [key]
  exact Finset.sum_fiberwise univ G.comp _

/-- The numbers of columns of the components add up to the grid number. -/
theorem sum_card_columns (G : Diagram n) : ∑ c, (G.columns c).card = n := by
  simp only [Finset.card_eq_sum_ones]
  rw [show ∑ c, ∑ _i ∈ G.columns c, 1 = ∑ _i : Fin n, 1 from Finset.sum_fiberwise univ G.comp _]
  simp

/-- Exchanging the two kinds of decorations changes the Maslov function by twice the sum of the
Alexander functions of the components plus `n - ℓ`, where `ℓ` is the number of components. -/
theorem maslov_sub_maslov_of_exchange (G G' : Diagram n) (hO : G'.O = G.X) (x : Perm (Fin n)) :
    ((G.maslov x - G'.maslov x : ℤ) : ℚ) =
      2 * ∑ c, G.alexander x c + ((n : ℚ) - Fintype.card G.Component) := by
  have hsum : ∑ c, alexanderNum G.O G.X x (G.columns c) =
      2 * (G.maslov x - G'.maslov x) - 2 * ((n : ℤ) - Fintype.card G.Component) := by
    have h1 := G.sum_symPairCount_statePoints_columns x G.X
    have h2 := G.sum_symPairCount_statePoints_columns x G.O
    have h3 := G.sum_symPairCount_markPoints_columns G.X G.X
    have h4 := G.sum_symPairCount_markPoints_columns G.X G.O
    have h5 := G.sum_symPairCount_markPoints_columns G.O G.X
    have h6 := G.sum_symPairCount_markPoints_columns G.O G.O
    have h7 : ∑ c, ((G.columns c).card : ℤ) = n := by
      exact_mod_cast G.sum_card_columns
    unfold alexanderNum maslov
    rw [hO]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3, h4, h5, h6, h7,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold symPairCount
    ring
  have h8 : ∑ c, G.alexander x c =
      ((∑ c, alexanderNum G.O G.X x (G.columns c) : ℤ) : ℚ) / 4 := by
    rw [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [alexander_eq_mkRat, Rat.mkRat_eq_div, div_eq_mul_inv]
    norm_num
  rw [h8, hsum]
  push_cast
  ring

end Diagram

end Exchange

/-! ### Half-integrality of the Alexander function -/

/-- The decorations of one kind that lie strictly to the lower left or strictly to the upper
right of the square in column `j` and row `r`: their number has the parity of
`m - j - r`, corrected by the decoration of column `j` and by the decoration of row `r`. -/
theorem sum_ite_lower_left_add_upper_right (τ : Perm (Fin (m + 1))) (j r : Fin (m + 1)) :
    ∑ i, ((if i < j ∧ τ i < r then 1 else 0 : ℤ) + (if j < i ∧ r < τ i then 1 else 0)) =
      2 * ∑ i, (if i < j ∧ τ i < r then 1 else 0 : ℤ) + ((m : ℤ) - j - r)
        + (if τ j < r then 1 else 0) - (if j < τ.symm r then 1 else 0) := by
  have h : ∀ i, (if j < i ∧ r < τ i then 1 else 0 : ℤ) =
      (if j < i then 1 else 0) - (if i = τ.symm r then (if j < i then 1 else 0) else 0)
        - (if τ i < r then 1 else 0) + (if i < j ∧ τ i < r then 1 else 0)
        + (if i = j then (if τ i < r then 1 else 0) else 0) := by
    intro i
    have e : i = τ.symm r ↔ τ i = r := by rw [Equiv.eq_symm_apply]
    simp only [e, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> omega
  rw [Finset.sum_add_distrib]
  simp_rw [h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [sum_ite_gt, Equiv.sum_comp τ (fun v => if v < r then (1 : ℤ) else 0), sum_ite_lt]
  ring

/-- `I(O', O) + I(O, O')` for all the decorations `O'` of one kind, up to an even number. -/
theorem symPairCount_markPoints_univ_markPoints (τ σ : Perm (Fin (m + 1)))
    (s : Finset (Fin (m + 1))) :
    symPairCount (markPoints τ univ) (markPoints σ s) =
      2 * ∑ j ∈ s, ∑ i, (if i < j ∧ τ i < σ j then 1 else 0 : ℤ)
        + ∑ j ∈ s, ((m : ℤ) - j - σ j)
        + ∑ j ∈ s, (if τ j < σ j then 1 else 0 : ℤ)
        - ∑ j ∈ s, (if j < τ.symm (σ j) then 1 else 0 : ℤ) := by
  unfold symPairCount
  rw [pairCount_markPoints_markPoints, pairCount_markPoints_markPoints, Finset.sum_comm,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  exact sum_ite_lower_left_add_upper_right τ j (σ j)

/-- For a set of columns that meets every row in as many `O`s as `X`s, the number
`2 J(X + O, X_s - O_s)` is even. -/
theorem even_symPairCount_markPoints_sub (O X : Perm (Fin (m + 1))) (s : Finset (Fin (m + 1)))
    (hne : ∀ j ∈ s, O j ≠ X j)
    (hrow : ∀ f : Fin (m + 1) → ℤ, ∑ j ∈ s, f (O j) = ∑ j ∈ s, f (X j)) :
    Even (symPairCount (markPoints X univ) (markPoints X s)
      - symPairCount (markPoints X univ) (markPoints O s)
      + (symPairCount (markPoints O univ) (markPoints X s)
      - symPairCount (markPoints O univ) (markPoints O s))) := by
  rw [symPairCount_markPoints_univ_markPoints, symPairCount_markPoints_univ_markPoints,
    symPairCount_markPoints_univ_markPoints, symPairCount_markPoints_univ_markPoints]
  -- the rows of the `O`s of `s` are the rows of its `X`s
  have h1 : ∑ j ∈ s, ((m : ℤ) - j - O j) = ∑ j ∈ s, ((m : ℤ) - j - X j) := by
    have := hrow fun v => (v : ℤ)
    simp only [Finset.sum_sub_distrib]
    rw [this]
  -- in every column of `s` one decoration is above the other
  have h2 : ∑ j ∈ s, (if O j < X j then 1 else 0 : ℤ) =
      s.card - ∑ j ∈ s, (if X j < O j then 1 else 0 : ℤ) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (hne j hj) with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  -- in every row of `s` one decoration is to the left of the other
  have h3 : ∑ j ∈ s, (if j < X.symm (O j) then 1 else 0 : ℤ) =
      s.card - ∑ j ∈ s, (if j < O.symm (X j) then 1 else 0 : ℤ) := by
    have := hrow fun v => if O.symm v < X.symm v then 1 else 0
    simp only [Equiv.symm_apply_apply] at this
    rw [this, eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne' : O.symm (X j) ≠ j := fun h => hne j hj ((Equiv.symm_apply_eq O).1 h).symm
    rcases lt_or_gt_of_ne hne' with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
  simp only [Equiv.symm_apply_apply, lt_self_iff_false, if_false, Finset.sum_const_zero]
  rw [h1, h2, h3]
  refine ⟨∑ j ∈ s, ∑ i, (if i < j ∧ X i < X j then 1 else 0 : ℤ)
    - ∑ j ∈ s, ∑ i, (if i < j ∧ X i < O j then 1 else 0 : ℤ)
    + ∑ j ∈ s, ∑ i, (if i < j ∧ O i < X j then 1 else 0 : ℤ)
    - ∑ j ∈ s, ∑ i, (if i < j ∧ O i < O j then 1 else 0 : ℤ)
    + s.card - ∑ j ∈ s, (if X j < O j then 1 else 0 : ℤ)
    - ∑ j ∈ s, (if j < O.symm (X j) then 1 else 0 : ℤ), ?_⟩
  ring

/-- Four times the Alexander function is an even integer, for a set of columns that meets every
row in as many `O`s as `X`s. -/
theorem even_alexanderNum {n : ℕ} (O X x : Perm (Fin n)) (s : Finset (Fin n))
    (hne : ∀ j ∈ s, O j ≠ X j)
    (hrow : ∀ f : Fin n → ℤ, ∑ j ∈ s, f (O j) = ∑ j ∈ s, f (X j)) :
    Even (alexanderNum O X x s) := by
  cases n with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun j => j.elim0
    subst hs
    exact ⟨1, by simp [alexanderNum, symPairCount, pairCount, markPoints]⟩
  | succ m =>
    obtain ⟨k, hk⟩ := even_symPairCount_markPoints_sub O X s hne hrow
    refine ⟨symPairCount (statePointsB x) (markPoints X s)
      - symPairCount (statePointsB x) (markPoints O s) - k - ((s.card : ℤ) - 1), ?_⟩
    unfold alexanderNum
    linarith

namespace Diagram

/-- **The Alexander function takes half-integral values**: twice the Alexander function of any
component of any grid diagram is an integer. -/
theorem exists_int_two_mul_alexander {n : ℕ} (G : Diagram n) (x : Perm (Fin n))
    (c : G.Component) : ∃ a : ℤ, 2 * G.alexander x c = a := by
  obtain ⟨k, hk⟩ := even_alexanderNum G.O G.X x (G.columns c) (fun j _ => G.O_ne_X j)
    (G.sum_columns_O_eq_sum_columns_X c)
  refine ⟨k, ?_⟩
  rw [alexander_eq_mkRat, hk, Rat.mkRat_eq_div]
  push_cast
  ring

end Diagram

/-! ### Reflection in a vertical line -/

/-- The value of the negative of an index. -/
theorem val_neg_fin (a : Fin (m + 1)) :
    ((-a : Fin (m + 1)) : ℕ) = if (a : ℕ) = 0 then 0 else m + 1 - a := by
  rw [Fin.val_neg']
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Negation reverses the strict order of two indices, except for the index zero. -/
theorem ite_neg_lt_neg (a b : Fin (m + 1)) :
    (if -a < -b then 1 else 0 : ℤ) = (if b < a then 1 else 0)
      + 1 * (if a = 0 then 1 else 0) + (-1) * (if b = 0 then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.lt_def, Fin.ext_iff, val_neg_fin, Fin.val_zero]
  split_ifs <;> omega

/-- The order of the negative of an index and the reverse of another one. -/
theorem ite_neg_le_rev (a b : Fin (m + 1)) :
    (if -a ≤ Fin.rev b then 1 else 0 : ℤ) = (if b < a then 1 else 0)
      + 1 * (if a = 0 then 1 else 0) + 0 * (if b = 0 then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, val_neg_fin, Fin.val_rev, Fin.val_zero]
  split_ifs <;> omega

/-- The order of the reverse of an index and the negative of another one. -/
theorem ite_rev_lt_neg (b a : Fin (m + 1)) :
    (if Fin.rev b < -a then 1 else 0 : ℤ) = (if a ≤ b then 1 else 0)
      + 0 * (if b = 0 then 1 else 0) + (-1) * (if a = 0 then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, val_neg_fin, Fin.val_rev, Fin.val_zero]
  split_ifs <;> omega

/-- A count of pairs of indices `a ∈ S`, `b ∈ T` in an order `c` that differs from an order `d`
only when one of the indices is zero. -/
theorem sum_sum_ite_and_add (c d : Fin (m + 1) → Fin (m + 1) → Prop) [DecidableRel c]
    [DecidableRel d] (α β : ℤ)
    (hc : ∀ a b, (if c a b then 1 else 0 : ℤ) = (if d a b then 1 else 0)
      + α * (if a = 0 then 1 else 0) + β * (if b = 0 then 1 else 0))
    (S T : Finset (Fin (m + 1))) (R : Fin (m + 1) → Fin (m + 1) → Prop) [DecidableRel R] :
    ∑ a ∈ S, ∑ b ∈ T, (if c a b ∧ R a b then 1 else 0 : ℤ) =
      ∑ a ∈ S, ∑ b ∈ T, (if d a b ∧ R a b then 1 else 0)
        + α * (if (0 : Fin (m + 1)) ∈ S then ∑ b ∈ T, (if R 0 b then 1 else 0) else 0)
        + β * (if (0 : Fin (m + 1)) ∈ T then ∑ a ∈ S, (if R a 0 then 1 else 0) else 0) := by
  have h : ∀ a b, (if c a b ∧ R a b then 1 else 0 : ℤ) = (if d a b ∧ R a b then 1 else 0)
      + α * (if a = 0 then (if R 0 b then 1 else 0) else 0)
      + β * (if b = 0 then (if R a 0 then 1 else 0) else 0) := by
    intro a b
    have := hc a b
    by_cases hR : R a b
    · simp only [hR, and_true]
      rw [this]
      congr 2
      · by_cases ha : a = 0
        · subst ha
          simp [hR]
        · simp [ha]
      · by_cases hb : b = 0
        · subst hb
          simp [hR]
        · simp [hb]
    · have ha : (if a = 0 then (if R 0 b then 1 else 0) else 0 : ℤ) = 0 := by
        by_cases ha : a = 0
        · subst ha
          simp [hR]
        · simp [ha]
      have hb : (if b = 0 then (if R a 0 then 1 else 0) else 0 : ℤ) = 0 := by
        by_cases hb : b = 0
        · subst hb
          simp [hR]
        · simp [hb]
      simp [hR, ha, hb]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  · congr 1
    have : ∀ a ∈ S, ∑ b ∈ T, (if a = 0 then (if R 0 b then 1 else 0) else 0 : ℤ) =
        if a = 0 then ∑ b ∈ T, (if R 0 b then 1 else 0) else 0 := by
      intro a _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' S 0 fun _ => ∑ b ∈ T, if R 0 b then 1 else 0]
  · have : ∀ a ∈ S, ∑ b ∈ T, (if b = 0 then (if R a 0 then 1 else 0) else 0 : ℤ) =
        if (0 : Fin (m + 1)) ∈ T then (if R a 0 then 1 else 0) else 0 := by
      intro a _
      rw [Finset.sum_ite_eq' T 0 fun _ => if R a 0 then (1 : ℤ) else 0]
    rw [Finset.sum_congr rfl this]
    split_ifs <;> simp

section Reflect

variable (x y σ τ : Perm (Fin (m + 1))) (s t : Finset (Fin (m + 1)))

/-- `I(x, y)` after the reflection in a vertical line. -/
theorem pairCount_statePoints_statePoints_neg :
    (pairCount (statePointsB (x * Equiv.neg (Fin (m + 1))))
        (statePointsB (y * Equiv.neg (Fin (m + 1)))) : ℤ) =
      ∑ a, ∑ b, (if b < a ∧ x a < y b then 1 else 0) + ((m : ℤ) - x 0) - y 0 := by
  rw [pairCount_statePoints_statePoints]
  have e : ∑ i, ∑ j, (if i < j ∧ (x * Equiv.neg (Fin (m + 1))) i <
      (y * Equiv.neg (Fin (m + 1))) j then 1 else 0 : ℤ) =
      ∑ a, ∑ b, (if -a < -b ∧ x a < y b then 1 else 0) := by
    rw [← Equiv.sum_comp (Equiv.neg (Fin (m + 1)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp (Equiv.neg (Fin (m + 1)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Equiv.Perm.mul_apply]
  rw [e, sum_sum_ite_and_add (fun a b => -a < -b) (fun a b => b < a) 1 (-1) ite_neg_lt_neg
    univ univ (fun a b => x a < y b)]
  simp only [Finset.mem_univ, if_true]
  rw [Equiv.sum_comp y (fun v => if x 0 < v then (1 : ℤ) else 0), sum_ite_gt,
    Equiv.sum_comp x (fun v => if v < y 0 then (1 : ℤ) else 0), sum_ite_lt]
  ring

/-- `I(x, O)` after the reflection in a vertical line. -/
theorem pairCount_statePoints_markPoints_neg :
    (pairCount (statePointsB (x * Equiv.neg (Fin (m + 1))))
        (markPoints (σ * Fin.revPerm) (s.map Fin.revPerm.toEmbedding)) : ℤ) =
      ∑ a, ∑ b ∈ s, (if b < a ∧ x a ≤ σ b then 1 else 0)
        + ∑ b ∈ s, (if x 0 ≤ σ b then 1 else 0) := by
  rw [pairCount_statePoints_markPoints]
  have e : ∑ i, ∑ j ∈ s.map Fin.revPerm.toEmbedding,
      (if i ≤ j ∧ (x * Equiv.neg (Fin (m + 1))) i ≤
        (σ * Fin.revPerm : Perm (Fin (m + 1))) j then 1 else 0 : ℤ) =
      ∑ a, ∑ b ∈ s, (if -a ≤ Fin.rev b ∧ x a ≤ σ b then 1 else 0) := by
    rw [← Equiv.sum_comp (Equiv.neg (Fin (m + 1)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Equiv.Perm.mul_apply]
  rw [e, sum_sum_ite_and_add (fun a b => -a ≤ Fin.rev b) (fun a b => b < a) 1 0 ite_neg_le_rev
    univ s (fun a b => x a ≤ σ b)]
  simp

/-- `I(O, x)` after the reflection in a vertical line. -/
theorem pairCount_markPoints_statePoints_neg :
    (pairCount (markPoints (σ * Fin.revPerm) (s.map Fin.revPerm.toEmbedding))
        (statePointsB (x * Equiv.neg (Fin (m + 1)))) : ℤ) =
      ∑ b ∈ s, ∑ a, (if a ≤ b ∧ σ b < x a then 1 else 0)
        - ∑ b ∈ s, (if σ b < x 0 then 1 else 0) := by
  rw [pairCount_markPoints_statePoints]
  have e : ∑ i ∈ s.map Fin.revPerm.toEmbedding, ∑ j,
      (if i < j ∧ (σ * Fin.revPerm : Perm (Fin (m + 1))) i <
        (x * Equiv.neg (Fin (m + 1))) j then 1 else 0 : ℤ) =
      ∑ b ∈ s, ∑ a, (if Fin.rev b < -a ∧ σ b < x a then 1 else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (Equiv.neg (Fin (m + 1)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Equiv.Perm.mul_apply]
  rw [e, sum_sum_ite_and_add (fun b a => Fin.rev b < -a) (fun b a => a ≤ b) 0 (-1)
    ite_rev_lt_neg s univ (fun b a => σ b < x a)]
  simp
  ring

/-- `I(O, O')` after the reflection in a vertical line. -/
theorem pairCount_markPoints_markPoints_rev :
    (pairCount (markPoints (τ * Fin.revPerm) (s.map Fin.revPerm.toEmbedding))
        (markPoints (σ * Fin.revPerm) (t.map Fin.revPerm.toEmbedding)) : ℤ) =
      ∑ a ∈ s, ∑ b ∈ t, (if b < a ∧ τ a < σ b then 1 else 0) := by
  rw [pairCount_markPoints_markPoints, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Equiv.Perm.mul_apply, Fin.rev_lt_rev]

/-- `I(x, O) + I(O, x)` after the reflection in a vertical line. -/
theorem symPairCount_statePoints_markPoints_neg :
    symPairCount (statePointsB (x * Equiv.neg (Fin (m + 1))))
        (markPoints (σ * Fin.revPerm) (s.map Fin.revPerm.toEmbedding)) =
      ((m : ℤ) + 1) * s.card - symPairCount (statePointsB x) (markPoints σ s)
        + ∑ b ∈ s, ((if x 0 ≤ σ b then 1 else 0) - (if σ b < x 0 then 1 else 0)) := by
  unfold symPairCount
  rw [pairCount_statePoints_markPoints_neg, pairCount_markPoints_statePoints_neg,
    pairCount_statePoints_markPoints, pairCount_markPoints_statePoints, Finset.sum_sub_distrib]
  have h : ∑ a, ∑ b ∈ s, (if b < a ∧ x a ≤ σ b then 1 else 0 : ℤ)
      + ∑ b ∈ s, ∑ a, (if a ≤ b ∧ σ b < x a then 1 else 0 : ℤ)
      + (∑ a, ∑ b ∈ s, (if a ≤ b ∧ x a ≤ σ b then 1 else 0 : ℤ)
      + ∑ b ∈ s, ∑ a, (if b < a ∧ σ b < x a then 1 else 0 : ℤ)) = ((m : ℤ) + 1) * s.card := by
    rw [Finset.sum_comm (s := univ) (t := s), Finset.sum_comm (s := univ) (t := s),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h1 : ∀ b ∈ s, (∑ a, (if b < a ∧ x a ≤ σ b then 1 else 0 : ℤ)
        + ∑ a, (if a ≤ b ∧ σ b < x a then 1 else 0 : ℤ)
        + (∑ a, (if a ≤ b ∧ x a ≤ σ b then 1 else 0 : ℤ)
        + ∑ a, (if b < a ∧ σ b < x a then 1 else 0 : ℤ))) = (m : ℤ) + 1 := by
      intro b _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h2 : ∀ a ∈ (univ : Finset (Fin (m + 1))), ((if b < a ∧ x a ≤ σ b then 1 else 0 : ℤ)
          + (if a ≤ b ∧ σ b < x a then 1 else 0)
          + ((if a ≤ b ∧ x a ≤ σ b then 1 else 0) + (if b < a ∧ σ b < x a then 1 else 0))) = 1 := by
        intro a _
        simp only [Fin.lt_def, Fin.le_def]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl h2]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- `I(O', O) + I(O, O')` after the reflection in a vertical line, for all the decorations `O'`
of one kind. -/
theorem symPairCount_markPoints_markPoints_rev :
    symPairCount (markPoints (τ * Fin.revPerm) univ)
        (markPoints (σ * Fin.revPerm) (s.map Fin.revPerm.toEmbedding)) =
      ((m : ℤ) - 1) * s.card + ∑ b ∈ s, (if τ b = σ b then 1 else 0)
        - symPairCount (markPoints τ univ) (markPoints σ s) := by
  unfold symPairCount
  rw [show markPoints (τ * Fin.revPerm) univ = markPoints (τ * Fin.revPerm)
    ((univ : Finset (Fin (m + 1))).map Fin.revPerm.toEmbedding) by rw [Finset.map_univ_equiv]]
  rw [pairCount_markPoints_markPoints_rev, pairCount_markPoints_markPoints_rev,
    pairCount_markPoints_markPoints, pairCount_markPoints_markPoints]
  have h : ∑ a, ∑ b ∈ s, (if b < a ∧ τ a < σ b then 1 else 0 : ℤ)
      + ∑ b ∈ s, ∑ a, (if a < b ∧ σ b < τ a then 1 else 0 : ℤ)
      + (∑ a, ∑ b ∈ s, (if a < b ∧ τ a < σ b then 1 else 0 : ℤ)
      + ∑ b ∈ s, ∑ a, (if b < a ∧ σ b < τ a then 1 else 0 : ℤ)) =
      ((m : ℤ) - 1) * s.card + ∑ b ∈ s, (if τ b = σ b then 1 else 0) := by
    rw [Finset.sum_comm (s := univ) (t := s), Finset.sum_comm (s := univ) (t := s),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h1 : ∀ b ∈ s, (∑ a, (if b < a ∧ τ a < σ b then 1 else 0 : ℤ)
        + ∑ a, (if a < b ∧ σ b < τ a then 1 else 0 : ℤ)
        + (∑ a, (if a < b ∧ τ a < σ b then 1 else 0 : ℤ)
        + ∑ a, (if b < a ∧ σ b < τ a then 1 else 0 : ℤ))) =
        ((m : ℤ) - 1) + (if τ b = σ b then 1 else 0) := by
      intro b _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h2 : ∀ a ∈ (univ : Finset (Fin (m + 1))), ((if b < a ∧ τ a < σ b then 1 else 0 : ℤ)
          + (if a < b ∧ σ b < τ a then 1 else 0)
          + ((if a < b ∧ τ a < σ b then 1 else 0) + (if b < a ∧ σ b < τ a then 1 else 0))) =
          1 - (if a = b then 1 else 0) - (if a = τ.symm (σ b) then 1 else 0)
            + (if a = b then (if τ b = σ b then 1 else 0) else 0) := by
        intro a _
        have e : a = τ.symm (σ b) ↔ τ a = σ b := by rw [Equiv.eq_symm_apply]
        by_cases hab : a = b
        · subst hab
          simp [e]
        · have := Fin.val_ne_of_ne hab
          simp only [e, hab, if_false, Fin.lt_def, Fin.ext_iff]
          split_ifs <;> omega
      rw [Finset.sum_congr rfl h2]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- The number of pairs of indices in strict order. -/
theorem two_mul_sum_sum_lt (m : ℕ) :
    2 * ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), (if u < v then 1 else 0 : ℤ) =
      ((m : ℤ) + 1) * m := by
  have h := two_mul_sum_sum_le (m + 1)
  have h1 : ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), (if u < v then 1 else 0 : ℤ) =
      ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), (if u ≤ v then 1 else 0 : ℤ) - (m + 1) := by
    have h2 : ∀ u v : Fin (m + 1), (if u < v then 1 else 0 : ℤ) =
        (if u ≤ v then 1 else 0) - (if v = u then 1 else 0) := by
      intro u v
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
      split_ifs <;> omega
    simp_rw [h2, Finset.sum_sub_distrib]
    simp
  rw [h1]
  push_cast at h
  linarith

/-- `I(x, x)` after the reflection in a vertical line. -/
theorem pairCount_statePoints_self_neg :
    (pairCount (statePointsB (x * Equiv.neg (Fin (m + 1))))
        (statePointsB (x * Equiv.neg (Fin (m + 1)))) : ℤ) =
      ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), (if u < v then 1 else 0 : ℤ)
        - pairCount (statePointsB x) (statePointsB x) + m - 2 * x 0 := by
  rw [pairCount_statePoints_statePoints_neg, pairCount_statePoints_statePoints]
  have h : ∑ a, ∑ b, (if b < a ∧ x a < x b then 1 else 0 : ℤ)
      + ∑ a, ∑ b, (if a < b ∧ x a < x b then 1 else 0 : ℤ) =
      ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), (if u < v then 1 else 0 : ℤ) := by
    rw [← Equiv.sum_comp x (fun u => ∑ v : Fin (m + 1), (if u < v then 1 else 0 : ℤ)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp x (fun v => (if x a < v then 1 else 0 : ℤ)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      simp
    · have := Fin.val_ne_of_ne hab
      simp only [Fin.lt_def]
      split_ifs <;> omega
  linarith

/-- `I(O, O)` after the reflection in a vertical line. -/
theorem pairCount_markPoints_self_rev :
    (pairCount (markPoints (σ * Fin.revPerm) univ) (markPoints (σ * Fin.revPerm) univ) : ℤ) =
      ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), (if u < v then 1 else 0 : ℤ)
        - pairCount (markPoints σ univ) (markPoints σ univ) := by
  rw [show markPoints (σ * Fin.revPerm) univ = markPoints (σ * Fin.revPerm)
    ((univ : Finset (Fin (m + 1))).map Fin.revPerm.toEmbedding) by rw [Finset.map_univ_equiv]]
  rw [pairCount_markPoints_markPoints_rev, pairCount_markPoints_markPoints]
  have h : ∑ a, ∑ b, (if b < a ∧ σ a < σ b then 1 else 0 : ℤ)
      + ∑ a, ∑ b, (if a < b ∧ σ a < σ b then 1 else 0 : ℤ) =
      ∑ u : Fin (m + 1), ∑ v : Fin (m + 1), (if u < v then 1 else 0 : ℤ) := by
    rw [← Equiv.sum_comp σ (fun u => ∑ v : Fin (m + 1), (if u < v then 1 else 0 : ℤ)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ (fun v => (if σ a < v then 1 else 0 : ℤ)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · subst hab
      simp
    · have := Fin.val_ne_of_ne hab
      simp only [Fin.lt_def]
      split_ifs <;> omega
  linarith

end Reflect

/-- The reflection in a vertical line changes the sign of `Grid.alexanderNum` plus
`2 * (s.card - 1)`, for a set of columns that meets every row in as many `O`s as `X`s. -/
theorem alexanderNum_neg (O X x : Perm (Fin (m + 1))) (s : Finset (Fin (m + 1)))
    (hne : ∀ j ∈ s, O j ≠ X j)
    (hrow : ∀ f : Fin (m + 1) → ℤ, ∑ j ∈ s, f (O j) = ∑ j ∈ s, f (X j)) :
    alexanderNum (O * Fin.revPerm) (X * Fin.revPerm) (x * Equiv.neg (Fin (m + 1)))
      (s.map Fin.revPerm.toEmbedding) = -alexanderNum O X x s - 4 * ((s.card : ℤ) - 1) := by
  unfold alexanderNum
  rw [symPairCount_statePoints_markPoints_neg, symPairCount_statePoints_markPoints_neg,
    symPairCount_markPoints_markPoints_rev, symPairCount_markPoints_markPoints_rev,
    symPairCount_markPoints_markPoints_rev, symPairCount_markPoints_markPoints_rev,
    Finset.card_map]
  have h1 := hrow fun v => (if x 0 ≤ v then 1 else 0) - (if v < x 0 then 1 else 0)
  have h2 : ∑ b ∈ s, (if X b = O b then 1 else 0 : ℤ) = 0 :=
    Finset.sum_eq_zero fun b hb => if_neg fun h => hne b hb h.symm
  have h3 : ∑ b ∈ s, (if O b = X b then 1 else 0 : ℤ) = 0 :=
    Finset.sum_eq_zero fun b hb => if_neg (hne b hb)
  simp only [if_true, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h2, h3]
  linarith

namespace Diagram

/-- The reflection of a diagram and of a generator in a vertical line changes the sign of the
symmetrised Maslov function `M + (n - 1) / 2`. -/
theorem maslov_mul_neg (G G' : Diagram (m + 1)) (hO : G'.O = G.O * Fin.revPerm)
    (x : Perm (Fin (m + 1))) :
    G'.maslov (x * Equiv.neg (Fin (m + 1))) = -G.maslov x - m := by
  unfold maslov
  rw [hO, pairCount_statePoints_self_neg, pairCount_markPoints_self_rev,
    show markPoints (G.O * Fin.revPerm) univ = markPoints (G.O * Fin.revPerm)
      ((univ : Finset (Fin (m + 1))).map Fin.revPerm.toEmbedding) by rw [Finset.map_univ_equiv],
    symPairCount_statePoints_markPoints_neg, Finset.sum_sub_distrib,
    Equiv.sum_comp G.O (fun v => if x 0 ≤ v then (1 : ℤ) else 0), sum_ite_ge,
    Equiv.sum_comp G.O (fun v => if v < x 0 then (1 : ℤ) else 0), sum_ite_lt]
  have h := two_mul_sum_sum_lt m
  simp only [Finset.card_univ, Fintype.card_fin]
  push_cast
  linarith

/-- After the reflection of a diagram in a vertical line, two columns carry the same component
exactly when the columns they come from do. -/
theorem comp_eq_comp_iff_of_mul_revPerm {n : ℕ} {G G' : Diagram n}
    (hO : G'.O = G.O * Fin.revPerm) (hX : G'.X = G.X * Fin.revPerm) (i j : Fin n) :
    G'.comp i = G'.comp j ↔ G.comp (Fin.rev i) = G.comp (Fin.rev j) := by
  have h : G'.next =
      (Fin.revPerm : Perm (Fin n))⁻¹ * G.next * (Fin.revPerm : Perm (Fin n))⁻¹⁻¹ := by
    unfold next
    rw [hO, hX]
    group
  rw [G'.comp_eq_comp_iff, G.comp_eq_comp_iff, h, Equiv.Perm.sameCycle_conj, inv_inv,
    Fin.revPerm_apply, Fin.revPerm_apply]

/-- The columns of a component after the reflection of a diagram in a vertical line. -/
theorem columns_of_mul_revPerm {n : ℕ} {G G' : Diagram n}
    (hO : G'.O = G.O * Fin.revPerm) (hX : G'.X = G.X * Fin.revPerm) (i : Fin n) :
    G'.columns (G'.comp i) = (G.columns (G.comp (Fin.rev i))).map Fin.revPerm.toEmbedding := by
  ext k
  rw [Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply, G'.mem_columns, G.mem_columns,
    comp_eq_comp_iff_of_mul_revPerm hO hX]

/-- The reflection of a diagram and of a generator in a vertical line changes the sign of the
symmetrised Alexander function `A + (n_c - 1) / 2` of every component `c`, where `n_c` is the
number of `O`s on `c`. -/
theorem alexander_mul_neg (G G' : Diagram (m + 1)) (hO : G'.O = G.O * Fin.revPerm)
    (hX : G'.X = G.X * Fin.revPerm) (x : Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    G'.alexander (x * Equiv.neg (Fin (m + 1))) (G'.comp i) =
      -G.alexander x (G.comp (Fin.rev i)) - ((G.numO (G.comp (Fin.rev i)) : ℚ) - 1) := by
  rw [alexander_eq_mkRat, alexander_eq_mkRat, columns_of_mul_revPerm hO hX, hO, hX,
    alexanderNum_neg _ _ _ _ (fun j _ => G.O_ne_X j) (G.sum_columns_O_eq_sum_columns_X _),
    Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  unfold numO
  push_cast
  ring

/-- **Turning a diagram by a quarter turn**, which gives a diagram of the mirror image, changes
the sign of the symmetrised Maslov function `M + (n - 1) / 2`: the square in column `i` and row
`j` goes to the square in column `n - 1 - j` and row `i`, and the point `(i, j)` of a generator
to the point `(-j, i)`. -/
theorem maslov_quarter_turn (G G' : Diagram (m + 1)) (hO : G'.O = G.O⁻¹ * Fin.revPerm)
    (x : Perm (Fin (m + 1))) :
    G'.maslov (x⁻¹ * Equiv.neg (Fin (m + 1))) = -G.maslov x - m := by
  obtain ⟨H, hHO, -⟩ := G.exists_inv
  rw [maslov_mul_neg H G' (by rw [hO, hHO]) x⁻¹, maslov_inv G H hHO x]

/-- **Turning a diagram by a quarter turn** changes the sign of the symmetrised Alexander
function `A + (n_c - 1) / 2` of every component `c`, where `n_c` is the number of `O`s
on `c`. -/
theorem alexander_quarter_turn (G G' : Diagram (m + 1)) (hO : G'.O = G.O⁻¹ * Fin.revPerm)
    (hX : G'.X = G.X⁻¹ * Fin.revPerm) (x : Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    G'.alexander (x⁻¹ * Equiv.neg (Fin (m + 1))) (G'.comp (Fin.rev (G.O i))) =
      -G.alexander x (G.comp i) - ((G.numO (G.comp i) : ℚ) - 1) := by
  obtain ⟨H, hHO, hHX⟩ := G.exists_inv
  have hn : H.numO (H.comp (G.O i)) = G.numO (G.comp i) := by
    unfold numO
    rw [columns_of_inv hHO hHX, Finset.card_image_of_injective _ G.O.injective]
  rw [alexander_mul_neg H G' (by rw [hO, hHO]) (by rw [hX, hHX]) x⁻¹, Fin.rev_rev,
    alexander_inv G H hHO hHX x i, hn]

end Diagram

section Turn

variable {n : ℕ}

namespace Diagram

/-! ### Reflection in a horizontal line, the half turn and cyclic permutations -/

/-- Every diagram can be composed with two permutations of the rows and of the columns. -/
theorem exists_mul_mul (G : Diagram n) (ρ κ : Perm (Fin n)) :
    ∃ H : Diagram n, H.O = ρ * G.O * κ ∧ H.X = ρ * G.X * κ :=
  ⟨⟨ρ * G.O * κ, ρ * G.X * κ, fun i h => G.O_ne_X (κ i) (ρ.injective h)⟩, rfl, rfl⟩

/-- The reflection of a diagram and of a generator in a horizontal line changes the sign of the
symmetrised Maslov function `M + (n - 1) / 2`. -/
theorem maslov_neg_mul (G G' : Diagram (m + 1)) (hO : G'.O = Fin.revPerm * G.O)
    (x : Perm (Fin (m + 1))) :
    G'.maslov (Equiv.neg (Fin (m + 1)) * x) = -G.maslov x - m := by
  obtain ⟨H, hHO, -⟩ := G.exists_inv
  obtain ⟨H', hHO', -⟩ := G'.exists_inv
  have h : H'.O = H.O * Fin.revPerm := by
    rw [hHO, hHO', hO, mul_inv_rev]
    rfl
  have h1 := maslov_mul_neg H H' h x⁻¹
  rw [maslov_inv G H hHO x] at h1
  rw [← maslov_inv G' H' hHO' (Equiv.neg (Fin (m + 1)) * x), mul_inv_rev, ← h1]
  rfl

/-- The reflection of a diagram and of a generator in a horizontal line changes the sign of the
symmetrised Alexander function `A + (n_c - 1) / 2` of every component `c`, where `n_c` is the
number of `O`s on `c`. -/
theorem alexander_neg_mul (G G' : Diagram (m + 1)) (hO : G'.O = Fin.revPerm * G.O)
    (hX : G'.X = Fin.revPerm * G.X) (x : Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    G'.alexander (Equiv.neg (Fin (m + 1)) * x) (G'.comp i) =
      -G.alexander x (G.comp i) - ((G.numO (G.comp i) : ℚ) - 1) := by
  obtain ⟨H, hHO, hHX⟩ := G.exists_inv
  obtain ⟨H', hHO', hHX'⟩ := G'.exists_inv
  have h : H'.O = H.O * Fin.revPerm := by
    rw [hHO, hHO', hO, mul_inv_rev]
    rfl
  have h' : H'.X = H.X * Fin.revPerm := by
    rw [hHX, hHX', hX, mul_inv_rev]
    rfl
  have hn : H.numO (H.comp (G.O i)) = G.numO (G.comp i) := by
    unfold numO
    rw [columns_of_inv hHO hHX, Finset.card_image_of_injective _ G.O.injective]
  have h1 := alexander_mul_neg H H' h h' x⁻¹ (G'.O i)
  have h2 : Fin.rev (G'.O i) = G.O i := by
    rw [hO, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
  rw [h2, alexander_inv G H hHO hHX x i, hn] at h1
  rw [← alexander_inv G' H' hHO' hHX' (Equiv.neg (Fin (m + 1)) * x) i, mul_inv_rev, ← h1]
  rfl

/-- **The half turn.** Turning a diagram and a generator by a half turn does not change the
Maslov function: the square in column `i` and row `j` goes to the square in column `n - 1 - i`
and row `n - 1 - j`, and the point `(i, j)` of a generator to the point `(-i, -j)`. -/
theorem maslov_half_turn (G G' : Diagram n) (hO : G'.O = Fin.revPerm * G.O * Fin.revPerm)
    (x : Perm (Fin n)) :
    G'.maslov (Equiv.neg (Fin n) * x * Equiv.neg (Fin n)) = G.maslov x := by
  cases n with
  | zero =>
    unfold maslov
    rw [Subsingleton.elim G'.O G.O, Subsingleton.elim (Equiv.neg (Fin 0) * x * Equiv.neg (Fin 0)) x]
  | succ m =>
    obtain ⟨H, hHO, -⟩ := G.exists_mul_mul 1 Fin.revPerm
    rw [one_mul] at hHO
    have h1 := maslov_mul_neg G H hHO x
    have h2 := maslov_neg_mul H G' (by rw [hO, hHO, mul_assoc]) (x * Equiv.neg (Fin (m + 1)))
    rw [← mul_assoc] at h2
    rw [h2, h1]
    ring

/-- **The half turn.** Turning a diagram and a generator by a half turn does not change the
Alexander function of any component. -/
theorem alexander_half_turn (G G' : Diagram n) (hO : G'.O = Fin.revPerm * G.O * Fin.revPerm)
    (hX : G'.X = Fin.revPerm * G.X * Fin.revPerm) (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander (Equiv.neg (Fin n) * x * Equiv.neg (Fin n)) (G'.comp i) =
      G.alexander x (G.comp (Fin.rev i)) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    obtain ⟨H, hHO, hHX⟩ := G.exists_mul_mul 1 Fin.revPerm
    rw [one_mul] at hHO hHX
    have hn : H.numO (H.comp i) = G.numO (G.comp (Fin.rev i)) := by
      unfold numO
      rw [columns_of_mul_revPerm hHO hHX, Finset.card_map]
    have h1 := alexander_mul_neg G H hHO hHX x i
    have h2 := alexander_neg_mul H G' (by rw [hO, hHO, mul_assoc]) (by rw [hX, hHX, mul_assoc])
      (x * Equiv.neg (Fin (m + 1))) i
    rw [← mul_assoc] at h2
    rw [h2, h1, hn]
    ring

/-- Moving the `k` leftmost columns of a diagram and of a generator to the far right does not
change the Maslov function. -/
theorem maslov_mul_finRotate_pow (k : ℕ) (G G' : Diagram n) (hO : G'.O = G.O * finRotate n ^ k)
    (x : Perm (Fin n)) : G'.maslov (x * finRotate n ^ k) = G.maslov x := by
  induction k generalizing G' with
  | zero =>
    rw [pow_zero, mul_one] at hO ⊢
    unfold maslov
    rw [hO]
  | succ k ih =>
    obtain ⟨H, hHO, -⟩ := G.exists_mul_mul 1 (finRotate n ^ k)
    rw [one_mul] at hHO
    rw [pow_succ, ← mul_assoc, maslov_mul_finRotate H G' (by rw [hO, hHO, pow_succ, mul_assoc]),
      ih H hHO]

/-- Moving the `k` leftmost columns of a diagram and of a generator to the far right does not
change the Alexander function of any component. -/
theorem alexander_mul_finRotate_pow (k : ℕ) (G G' : Diagram n)
    (hO : G'.O = G.O * finRotate n ^ k) (hX : G'.X = G.X * finRotate n ^ k) (x : Perm (Fin n))
    (i : Fin n) :
    G'.alexander (x * finRotate n ^ k) (G'.comp i) =
      G.alexander x (G.comp ((finRotate n ^ k) i)) := by
  induction k generalizing G' i with
  | zero =>
    rw [pow_zero, mul_one] at hO hX ⊢
    have hc : G'.columns (G'.comp i) = G.columns (G.comp i) := by
      ext j
      rw [G'.mem_columns, G.mem_columns, G'.comp_eq_comp_iff, G.comp_eq_comp_iff]
      unfold next
      rw [hO, hX]
    rw [alexander_eq_mkRat, alexander_eq_mkRat, hO, hX, hc]
    rfl
  | succ k ih =>
    obtain ⟨H, hHO, hHX⟩ := G.exists_mul_mul 1 (finRotate n ^ k)
    rw [one_mul] at hHO hHX
    rw [pow_succ, ← mul_assoc, alexander_mul_finRotate H G' (by rw [hO, hHO, pow_succ, mul_assoc])
      (by rw [hX, hHX, pow_succ, mul_assoc]), ih H hHO hHX, Equiv.Perm.mul_apply]

/-- Moving the `k` top rows of a diagram and of a generator to the bottom does not change the
Maslov function. -/
theorem maslov_finRotate_pow_mul (k : ℕ) (G G' : Diagram n) (hO : G'.O = finRotate n ^ k * G.O)
    (x : Perm (Fin n)) : G'.maslov (finRotate n ^ k * x) = G.maslov x := by
  induction k generalizing G' with
  | zero =>
    rw [pow_zero, one_mul] at hO ⊢
    unfold maslov
    rw [hO]
  | succ k ih =>
    obtain ⟨H, hHO, -⟩ := G.exists_mul_mul (finRotate n ^ k) 1
    rw [mul_one] at hHO
    rw [pow_succ', mul_assoc, maslov_finRotate_mul H G' (by rw [hO, hHO, pow_succ', mul_assoc]),
      ih H hHO]

/-- Moving the `k` top rows of a diagram and of a generator to the bottom does not change the
Alexander function of any component. -/
theorem alexander_finRotate_pow_mul (k : ℕ) (G G' : Diagram n)
    (hO : G'.O = finRotate n ^ k * G.O) (hX : G'.X = finRotate n ^ k * G.X) (x : Perm (Fin n))
    (i : Fin n) :
    G'.alexander (finRotate n ^ k * x) (G'.comp i) = G.alexander x (G.comp i) := by
  induction k generalizing G' with
  | zero =>
    rw [pow_zero, one_mul] at hO hX ⊢
    have hc : G'.columns (G'.comp i) = G.columns (G.comp i) := by
      ext j
      rw [G'.mem_columns, G.mem_columns, G'.comp_eq_comp_iff, G.comp_eq_comp_iff]
      unfold next
      rw [hO, hX]
    rw [alexander_eq_mkRat, alexander_eq_mkRat, hO, hX, hc]
  | succ k ih =>
    obtain ⟨H, hHO, hHX⟩ := G.exists_mul_mul (finRotate n ^ k) 1
    rw [mul_one] at hHO hHX
    rw [pow_succ', mul_assoc, alexander_finRotate_mul H G' (by rw [hO, hHO, pow_succ', mul_assoc])
      (by rw [hX, hHX, pow_succ', mul_assoc]), ih H hHO hHX]

/-- The cyclic shift by `a` is the `a`-th power of the cyclic shift by one. -/
theorem finCycle_eq_finRotate_pow (a : Fin n) : finCycle a = finRotate n ^ (a : ℕ) := by
  ext i
  rw [finCycle_eq_finRotate_iterate, Equiv.Perm.iterate_eq_pow]

/-- **Cyclic permutations keep the Maslov function.** For the cyclic permutation of a diagram
by `a` rows and `b` columns, in the form of `Grid.Diagram.IsCyclicPermutation`, and the same
cyclic permutation of a generator. -/
theorem maslov_finCycle (G G' : Diagram n) (a b : Fin n)
    (hO : G'.O = finCycle a * G.O * finCycle b) (x : Perm (Fin n)) :
    G'.maslov (finCycle a * x * finCycle b) = G.maslov x := by
  obtain ⟨H, hHO, -⟩ := G.exists_mul_mul (finCycle a) 1
  rw [mul_one] at hHO
  rw [finCycle_eq_finRotate_pow b] at hO ⊢
  rw [maslov_mul_finRotate_pow _ H G' (by rw [hO, hHO])]
  rw [finCycle_eq_finRotate_pow a] at hHO ⊢
  exact maslov_finRotate_pow_mul _ G H hHO x

/-- **Cyclic permutations keep the Alexander functions.** For the cyclic permutation of a
diagram by `a` rows and `b` columns, in the form of `Grid.Diagram.IsCyclicPermutation`, and the
same cyclic permutation of a generator: the component of the column `i` of the new diagram is
the component of the column `i + b` of the old one. -/
theorem alexander_finCycle (G G' : Diagram n) (a b : Fin n)
    (hO : G'.O = finCycle a * G.O * finCycle b) (hX : G'.X = finCycle a * G.X * finCycle b)
    (x : Perm (Fin n)) (i : Fin n) :
    G'.alexander (finCycle a * x * finCycle b) (G'.comp i) =
      G.alexander x (G.comp (finCycle b i)) := by
  obtain ⟨H, hHO, hHX⟩ := G.exists_mul_mul (finCycle a) 1
  rw [mul_one] at hHO hHX
  have hb := finCycle_eq_finRotate_pow b
  rw [hb] at hO hX ⊢
  rw [alexander_mul_finRotate_pow _ H G' (by rw [hO, hHO]) (by rw [hX, hHX])]
  rw [finCycle_eq_finRotate_pow a] at hHO hHX ⊢
  exact alexander_finRotate_pow_mul _ G H hHO hHX x _

end Diagram

end Turn

/-! ### The grid states are connected by empty rectangles -/

/-- From every grid state an empty rectangle between two neighbouring vertical circles leads to
the state with the two points on these circles exchanged. -/
theorem exists_emptyRect_swap_castSucc_succ (x : Perm (Fin (m + 1))) (i : Fin m) :
    ∃ r : EmptyRectB (m + 1), r.src = x ∧ r.tgt = x * swap i.castSucc i.succ := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  refine ⟨{ src := x
            tgt := x * swap i.castSucc i.succ
            rect := ⟨i.castSucc, i.succ, x i.castSucc, x i.succ, hne,
              fun h => hne (x.injective h)⟩
            src_left := rfl
            src_right := rfl
            tgt_left := by simp
            tgt_right := by simp
            agree := fun j h1 h2 => by
              simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
            empty := fun j hj => by
              exfalso
              unfold InOpenArc at hj
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj
              omega }, rfl, rfl⟩

/-- **The grid states are connected by empty rectangles**: a function on the grid states that
takes the same value at the two ends of every empty rectangle is constant. -/
theorem eq_of_forall_emptyRect {n : ℕ} {α : Type*} (φ : Perm (Fin n) → α)
    (h : ∀ r : EmptyRectB n, φ r.src = φ r.tgt) (x y : Perm (Fin n)) : φ x = φ y := by
  suffices key : ∀ x : Perm (Fin n), φ x = φ 1 by rw [key x, key y]
  intro x
  cases n with
  | zero => rw [Subsingleton.elim x 1]
  | succ m =>
    refine Submonoid.induction_of_closure_eq_top_right (Equiv.Perm.mclosure_swap_castSucc_succ m)
      x rfl fun x s hs ih => ?_
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨r, hr1, hr2⟩ := exists_emptyRect_swap_castSucc_succ x i
    rw [← hr2, ← h r, hr1, ih]

end Grid
