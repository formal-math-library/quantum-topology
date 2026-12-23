/-
The Maslov and Alexander functions of a grid diagram after a commutation.
-/
import Canon.Lemmas.Grid.GradingCut

/-!
# The Maslov and Alexander functions under grid moves

A commutation of a grid diagram exchanges the decorations of two adjacent columns `i` and
`j = i + 1`.  The grid states of the two diagrams are the same permutations, and this file
compares the Maslov function `Grid.Diagram.maslov` and the Alexander functions
`Grid.Diagram.alexander` of the two diagrams at the same state `x`: the differences depend only
on the rows of the four decorations of the two columns and on the row `x j` of the point of `x`
on the vertical circle between them.  Together with the change of the two functions across an
empty rectangle, these identities give the degrees of the maps that count pentagons.

## Main results

* `Grid.Diagram.maslov_mul_swap`: the Maslov function changes by `1` or `-1`.
* `Grid.Diagram.alexander_mul_swap`: the Alexander function of every component.
* `Grid.Diagram.maslov_mul_swap_of_inArc`, `Grid.Diagram.alexander_mul_swap_of_inArc`: the same
  differences for two columns whose decorations are not interleaved, in terms of a row `ra`
  that separates the decorations of the two columns on the vertical circle.
* `Grid.Diagram.columns_of_mul_right`: the components after a permutation of the columns.
-/

namespace Grid

open Finset Equiv

variable {n : ℕ}

/-! ### Exchanging two adjacent columns -/

/-- A sum over pairs of indices of a term that vanishes except at one pair. -/
theorem sum_sum_ite_eq_and_eq (S T : Finset (Fin n)) (u v : Fin n) (w : ℤ) :
    ∑ a ∈ S, ∑ b ∈ T, (if a = u ∧ b = v then w else 0) = if u ∈ S ∧ v ∈ T then w else 0 := by
  have h : ∀ a ∈ S, ∑ b ∈ T, (if a = u ∧ b = v then w else 0) =
      if a = u then (if v ∈ T then w else 0) else 0 := by
    intro a _
    by_cases ha : a = u
    · simp only [ha, true_and, if_true]
      exact Finset.sum_ite_eq' T v fun _ => w
    · simp [ha]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' S u fun _ => if v ∈ T then w else 0]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ T <;> simp [hu, hv]

/-- A count of pairs of indices `a ∈ S`, `b ∈ T` in an order `c` that differs from an order `d`
only at two pairs of indices. -/
theorem sum_sum_ite_and_add_pair (c d : Fin n → Fin n → Prop) [DecidableRel c] [DecidableRel d]
    (α β : ℤ) (u v u' v' : Fin n)
    (hc : ∀ a b, (if c a b then 1 else 0 : ℤ) = (if d a b then 1 else 0)
      + α * (if a = u ∧ b = v then 1 else 0) + β * (if a = u' ∧ b = v' then 1 else 0))
    (S T : Finset (Fin n)) (R : Fin n → Fin n → Prop) [DecidableRel R] :
    ∑ a ∈ S, ∑ b ∈ T, (if c a b ∧ R a b then 1 else 0 : ℤ) =
      ∑ a ∈ S, ∑ b ∈ T, (if d a b ∧ R a b then 1 else 0)
        + α * (if u ∈ S ∧ v ∈ T then (if R u v then 1 else 0) else 0)
        + β * (if u' ∈ S ∧ v' ∈ T then (if R u' v' then 1 else 0) else 0) := by
  have h : ∀ a b, (if c a b ∧ R a b then 1 else 0 : ℤ) = (if d a b ∧ R a b then 1 else 0)
      + α * (if a = u ∧ b = v then (if R u v then 1 else 0) else 0)
      + β * (if a = u' ∧ b = v' then (if R u' v' then 1 else 0) else 0) := by
    intro a b
    have := hc a b
    have e1 : (if a = u ∧ b = v then (if R u v then 1 else 0) else 0 : ℤ) =
        if a = u ∧ b = v then (if R a b then 1 else 0) else 0 := by
      by_cases h1 : a = u ∧ b = v
      · obtain ⟨rfl, rfl⟩ := h1
        rfl
      · simp [h1]
    have e2 : (if a = u' ∧ b = v' then (if R u' v' then 1 else 0) else 0 : ℤ) =
        if a = u' ∧ b = v' then (if R a b then 1 else 0) else 0 := by
      by_cases h1 : a = u' ∧ b = v'
      · obtain ⟨rfl, rfl⟩ := h1
        rfl
      · simp [h1]
    rw [e1, e2]
    by_cases hR : R a b
    · simp only [hR, and_true, if_true]
      exact this
    · simp [hR]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_sum_ite_eq_and_eq, sum_sum_ite_eq_and_eq]

section Swap

variable {i j : Fin n} (hij : i < j) (hj : (j : ℕ) ≤ i + 1)
include hij hj

/-- The exchange of two adjacent indices changes the weak order of two indices only when the
first is the larger of the two exchanged indices. -/
theorem ite_le_swap (a b : Fin n) :
    (if a ≤ swap i j b then 1 else 0 : ℤ) = (if a ≤ b then 1 else 0)
      + 1 * (if a = j ∧ b = i then 1 else 0) + (-1) * (if a = j ∧ b = j then 1 else 0) := by
  rw [Equiv.swap_apply_def]
  simp only [Fin.lt_def] at hij
  simp only [Fin.le_def, Fin.ext_iff]
  split_ifs <;> omega

/-- The exchange of two adjacent indices changes the strict order of two indices only when the
second is the larger of the two exchanged indices. -/
theorem ite_swap_lt (b a : Fin n) :
    (if swap i j b < a then 1 else 0 : ℤ) = (if b < a then 1 else 0)
      + (-1) * (if b = i ∧ a = j then 1 else 0) + 1 * (if b = j ∧ a = j then 1 else 0) := by
  rw [Equiv.swap_apply_def]
  simp only [Fin.lt_def] at hij
  simp only [Fin.lt_def, Fin.ext_iff]
  split_ifs <;> omega

/-- The exchange of two adjacent indices changes the strict order of two indices only when they
are the two exchanged indices. -/
theorem ite_swap_lt_swap (a b : Fin n) :
    (if swap i j a < swap i j b then 1 else 0 : ℤ) = (if a < b then 1 else 0)
      + (-1) * (if a = i ∧ b = j then 1 else 0) + 1 * (if a = j ∧ b = i then 1 else 0) := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.lt_def] at hij
  simp only [Fin.lt_def, Fin.ext_iff]
  split_ifs <;> omega

variable (x σ τ : Perm (Fin n)) (s t : Finset (Fin n))

/-- `I(x, O)` after the exchange of two adjacent columns. -/
theorem pairCount_statePoints_markPoints_swap :
    (pairCount (statePointsB x) (markPoints (σ * swap i j) (s.map (swap i j).toEmbedding)) : ℤ) =
      pairCount (statePointsB x) (markPoints σ s)
        + (if i ∈ s then (if x j ≤ σ i then 1 else 0) else 0)
        - (if j ∈ s then (if x j ≤ σ j then 1 else 0) else 0) := by
  rw [pairCount_statePoints_markPoints, pairCount_statePoints_markPoints]
  have e : ∑ a, ∑ b ∈ s.map (swap i j).toEmbedding,
      (if a ≤ b ∧ x a ≤ (σ * swap i j) b then 1 else 0 : ℤ) =
      ∑ a, ∑ b ∈ s, (if a ≤ swap i j b ∧ x a ≤ σ b then 1 else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Equiv.Perm.mul_apply]
  rw [e, sum_sum_ite_and_add_pair (fun a b => a ≤ swap i j b) (fun a b => a ≤ b) 1 (-1) j i j j
    (ite_le_swap hij hj) univ s (fun a b => x a ≤ σ b)]
  simp only [Finset.mem_univ, true_and]
  ring

/-- `I(O, x)` after the exchange of two adjacent columns. -/
theorem pairCount_markPoints_statePoints_swap :
    (pairCount (markPoints (σ * swap i j) (s.map (swap i j).toEmbedding)) (statePointsB x) : ℤ) =
      pairCount (markPoints σ s) (statePointsB x)
        - (if i ∈ s then (if σ i < x j then 1 else 0) else 0)
        + (if j ∈ s then (if σ j < x j then 1 else 0) else 0) := by
  rw [pairCount_markPoints_statePoints, pairCount_markPoints_statePoints]
  have e : ∑ b ∈ s.map (swap i j).toEmbedding, ∑ a,
      (if b < a ∧ (σ * swap i j) b < x a then 1 else 0 : ℤ) =
      ∑ b ∈ s, ∑ a, (if swap i j b < a ∧ σ b < x a then 1 else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp [Equiv.Perm.mul_apply]
  rw [e, sum_sum_ite_and_add_pair (fun b a => swap i j b < a) (fun b a => b < a) (-1) 1 i j j j
    (ite_swap_lt hij hj) s univ (fun b a => σ b < x a)]
  simp only [Finset.mem_univ, and_true]
  ring

/-- `I(O, O')` after the exchange of two adjacent columns. -/
theorem pairCount_markPoints_markPoints_swap :
    (pairCount (markPoints (τ * swap i j) (s.map (swap i j).toEmbedding))
        (markPoints (σ * swap i j) (t.map (swap i j).toEmbedding)) : ℤ) =
      pairCount (markPoints τ s) (markPoints σ t)
        - (if i ∈ s ∧ j ∈ t then (if τ i < σ j then 1 else 0) else 0)
        + (if j ∈ s ∧ i ∈ t then (if τ j < σ i then 1 else 0) else 0) := by
  rw [pairCount_markPoints_markPoints, pairCount_markPoints_markPoints]
  have e : ∑ a ∈ s.map (swap i j).toEmbedding, ∑ b ∈ t.map (swap i j).toEmbedding,
      (if a < b ∧ (τ * swap i j) a < (σ * swap i j) b then 1 else 0 : ℤ) =
      ∑ a ∈ s, ∑ b ∈ t, (if swap i j a < swap i j b ∧ τ a < σ b then 1 else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Equiv.Perm.mul_apply]
  rw [e, sum_sum_ite_and_add_pair (fun a b => swap i j a < swap i j b) (fun a b => a < b) (-1) 1
    i j j i (ite_swap_lt_swap hij hj) s t (fun a b => τ a < σ b)]
  ring

/-- The exchange of two adjacent columns `i` and `j = i + 1` changes `Grid.alexanderNum` of a
set `s` of columns, at a state `x`, by a term for each of the two columns that lies in `s`; the
terms compare the rows of the four decorations with each other and with the row `x j` of the
point of `x` on the vertical circle between the two columns. -/
theorem alexanderNum_mul_swap (O X : Perm (Fin n)) :
    alexanderNum (O * swap i j) (X * swap i j) x (s.map (swap i j).toEmbedding) =
      alexanderNum O X x s
        + (if i ∈ s then
            4 * ((if O i < x j then 1 else 0) - (if X i < x j then 1 else 0))
            - (((if X j < X i then 1 else 0) - (if X i < X j then 1 else 0))
              - ((if X j < O i then 1 else 0) - (if O i < X j then 1 else 0)))
            - (((if O j < X i then 1 else 0) - (if X i < O j then 1 else 0))
              - ((if O j < O i then 1 else 0) - (if O i < O j then 1 else 0))) else 0)
        + (if j ∈ s then
            -4 * ((if O j < x j then 1 else 0) - (if X j < x j then 1 else 0))
            + (((if X i < X j then 1 else 0) - (if X j < X i then 1 else 0))
              - ((if X i < O j then 1 else 0) - (if O j < X i then 1 else 0)))
            + (((if O i < X j then 1 else 0) - (if X j < O i then 1 else 0))
              - ((if O i < O j then 1 else 0) - (if O j < O i then 1 else 0))) else 0) := by
  have hu : ∀ ρ : Perm (Fin n), markPoints (ρ * swap i j) univ =
      markPoints (ρ * swap i j) ((univ : Finset (Fin n)).map (swap i j).toEmbedding) := by
    intro ρ
    rw [Finset.map_univ_equiv]
  unfold alexanderNum symPairCount
  rw [hu O, hu X, Finset.card_map]
  simp only [pairCount_statePoints_markPoints_swap hij hj,
    pairCount_markPoints_statePoints_swap hij hj, pairCount_markPoints_markPoints_swap hij hj,
    Finset.mem_univ, true_and, and_true]
  have e1 : ∀ u v : Fin n, (if u ≤ v then 1 else 0 : ℤ) = 1 - (if v < u then 1 else 0) := by
    intro u v
    simp only [Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  rw [e1 (x j) (X i), e1 (x j) (O i), e1 (x j) (X j), e1 (x j) (O j)]
  by_cases hi : i ∈ s <;> by_cases hjs : j ∈ s <;> simp only [hi, hjs, if_true, if_false] <;> ring

end Swap

namespace Diagram

/-- After a permutation of the columns of a diagram, two columns carry the same component
exactly when the columns they come from do. -/
theorem comp_eq_comp_iff_of_mul_right {G G' : Diagram n} (κ : Perm (Fin n))
    (hO : G'.O = G.O * κ) (hX : G'.X = G.X * κ) (k l : Fin n) :
    G'.comp k = G'.comp l ↔ G.comp (κ k) = G.comp (κ l) := by
  have h : G'.next = κ⁻¹ * G.next * κ⁻¹⁻¹ := by
    unfold next
    rw [hO, hX]
    group
  rw [G'.comp_eq_comp_iff, G.comp_eq_comp_iff, h, Equiv.Perm.sameCycle_conj, inv_inv]

/-- The columns of a component after a permutation of the columns of a diagram. -/
theorem columns_of_mul_right {G G' : Diagram n} (κ : Perm (Fin n))
    (hO : G'.O = G.O * κ) (hX : G'.X = G.X * κ) (k : Fin n) :
    G'.columns (G'.comp k) = (G.columns (G.comp (κ k))).map κ.symm.toEmbedding := by
  ext l
  rw [Finset.mem_map_equiv, Equiv.symm_symm, G'.mem_columns, G.mem_columns,
    comp_eq_comp_iff_of_mul_right κ hO hX]

section Swap

variable {i j : Fin n} (hij : i < j) (hj : (j : ℕ) ≤ i + 1)
include hij hj

/-- **The Maslov function after the exchange of two adjacent columns** `i` and `j = i + 1`, at
the same state `x`: it changes by `1` or `-1`, according to the place of the row `x j` of the
point of `x` on the vertical circle between the two columns among the rows of the two `O`s. -/
theorem maslov_mul_swap (G G' : Diagram n) (hO : G'.O = G.O * swap i j) (x : Perm (Fin n)) :
    G'.maslov x = G.maslov x
      + 2 * ((if G.O i < x j then 1 else 0) - (if G.O j < x j then 1 else 0))
      + ((if G.O j < G.O i then 1 else 0) - (if G.O i < G.O j then 1 else 0)) := by
  have hu : markPoints (G.O * swap i j) univ =
      markPoints (G.O * swap i j) ((univ : Finset (Fin n)).map (swap i j).toEmbedding) := by
    rw [Finset.map_univ_equiv]
  unfold maslov symPairCount
  rw [hO, hu, pairCount_statePoints_markPoints_swap hij hj,
    pairCount_markPoints_statePoints_swap hij hj, pairCount_markPoints_markPoints_swap hij hj]
  have e1 : ∀ u v : Fin n, (if u ≤ v then 1 else 0 : ℤ) = 1 - (if v < u then 1 else 0) := by
    intro u v
    simp only [Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  simp only [Finset.mem_univ, and_self, if_true]
  rw [e1 (x j) (G.O i), e1 (x j) (G.O j)]
  ring

/-- **The Alexander function after the exchange of two adjacent columns** `i` and `j = i + 1`,
at the same state `x`, for the component of the column `k` of the new diagram, which is the
component of the column `swap i j k` of the old one: four times the Alexander function changes
by a term for each of the two columns that lies on the component. -/
theorem alexander_mul_swap (G G' : Diagram n) (hO : G'.O = G.O * swap i j)
    (hX : G'.X = G.X * swap i j) (x : Perm (Fin n)) (k : Fin n) :
    4 * G'.alexander x (G'.comp k) = 4 * G.alexander x (G.comp (swap i j k))
      + (((if G.comp i = G.comp (swap i j k) then
            4 * ((if G.O i < x j then 1 else 0) - (if G.X i < x j then 1 else 0))
            - (((if G.X j < G.X i then 1 else 0) - (if G.X i < G.X j then 1 else 0))
              - ((if G.X j < G.O i then 1 else 0) - (if G.O i < G.X j then 1 else 0)))
            - (((if G.O j < G.X i then 1 else 0) - (if G.X i < G.O j then 1 else 0))
              - ((if G.O j < G.O i then 1 else 0) - (if G.O i < G.O j then 1 else 0))) else 0)
        + (if G.comp j = G.comp (swap i j k) then
            -4 * ((if G.O j < x j then 1 else 0) - (if G.X j < x j then 1 else 0))
            + (((if G.X i < G.X j then 1 else 0) - (if G.X j < G.X i then 1 else 0))
              - ((if G.X i < G.O j then 1 else 0) - (if G.O j < G.X i then 1 else 0)))
            + (((if G.O i < G.X j then 1 else 0) - (if G.X j < G.O i then 1 else 0))
              - ((if G.O i < G.O j then 1 else 0) - (if G.O j < G.O i then 1 else 0)))
          else 0) : ℤ) : ℚ) := by
  rw [alexander_eq_mkRat, alexander_eq_mkRat, columns_of_mul_right (swap i j) hO hX, hO, hX,
    Equiv.symm_swap, alexanderNum_mul_swap hij hj, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  simp only [G.mem_columns]
  push_cast
  ring

end Swap

end Diagram

/-! ### The exchange of two columns whose decorations are not interleaved -/

/-- Two rows `u` and `v` on the two complementary arcs between the rows `rb` and `ra`, and a
row `h`: the linear order of `u`, `v` and `h` in terms of the arc from `h` to `ra`. -/
theorem ite_lt_sub_ite_lt_of_inArc {u v h ra rb : Fin n} (hv : InArc ra rb v)
    (hu : InArc rb ra u) :
    2 * ((if u < h then 1 else 0) - (if v < h then 1 else 0))
        + ((if v < u then 1 else 0) - (if u < v then 1 else 0)) =
      (1 : ℤ) + 2 * ((if InArc h ra v then 1 else 0) - (if InArc h ra u then 1 else 0)) := by
  unfold InArc at *
  simp only [Fin.lt_def, Fin.le_def] at *
  split_ifs <;> omega

namespace Diagram

section Cut

variable {i j : Fin n} (hij : i < j) (hj : (j : ℕ) ≤ i + 1) (G G' : Diagram n)
  (hO : G'.O = G.O * swap i j) {ra rb : Fin n}
include hij hj hO

/-- **The Maslov function after a commutation of columns, through a cut row.** The
columns `i` and `j = i + 1` are exchanged, the `O` of column `j` lies on the arc of rows from
`ra` to `rb` and the `O` of column `i` on the arc from `rb` to `ra`; `x j` is the row of the
point of the state `x` on the vertical circle between the two columns. -/
theorem maslov_mul_swap_of_inArc (hOj : InArc ra rb (G.O j)) (hOi : InArc rb ra (G.O i))
    (x : Perm (Fin n)) :
    G'.maslov x = G.maslov x + 1
      + 2 * ((if InArc (x j) ra (G.O j) then 1 else 0)
        - (if InArc (x j) ra (G.O i) then 1 else 0)) := by
  rw [maslov_mul_swap hij hj G G' hO x]
  have h := ite_lt_sub_ite_lt_of_inArc (h := x j) hOj hOi
  linarith

variable (hX : G'.X = G.X * swap i j)
include hX

/-- **The Alexander functions after a commutation of columns, through a cut row.** The
columns `i` and `j = i + 1` are exchanged, the decorations of column `j` lie on the arc of rows
from `ra` to `rb` and those of column `i` on the arc from `rb` to `ra`; `x j` is the row of the
point of the state `x` on the vertical circle between the two columns.  The Alexander function
of a component changes by a term for each of the two columns that lies on it. -/
theorem alexander_mul_swap_of_inArc (hOj : InArc ra rb (G.O j)) (hXj : InArc ra rb (G.X j))
    (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i)) (x : Perm (Fin n)) (k : Fin n) :
    G'.alexander x (G'.comp k) = G.alexander x (G.comp (swap i j k))
      + (((if G.comp i = G.comp (swap i j k) then
            (if InArc (x j) ra (G.X i) then 1 else 0) - (if InArc (x j) ra (G.O i) then 1 else 0)
          else 0)
        - (if G.comp j = G.comp (swap i j k) then
            (if InArc (x j) ra (G.X j) then 1 else 0) - (if InArc (x j) ra (G.O j) then 1 else 0)
          else 0) : ℤ) : ℚ) := by
  have h := alexander_mul_swap hij hj G G' hO hX x k
  have h1 := ite_lt_sub_ite_lt_of_inArc (h := x j) hXj hOi
  have h2 := ite_lt_sub_ite_lt_of_inArc (h := x j) hXj hXi
  have h3 := ite_lt_sub_ite_lt_of_inArc (h := x j) hOj hOi
  have h4 := ite_lt_sub_ite_lt_of_inArc (h := x j) hOj hXi
  by_cases hi : G.comp i = G.comp (swap i j k) <;> by_cases hjc : G.comp j = G.comp (swap i j k)
    <;> simp only [hi, hjc, if_true, if_false] at h ⊢ <;> push_cast at h ⊢
    <;> have h1' := congrArg (Int.cast : ℤ → ℚ) h1
    <;> have h2' := congrArg (Int.cast : ℤ → ℚ) h2
    <;> have h3' := congrArg (Int.cast : ℤ → ℚ) h3
    <;> have h4' := congrArg (Int.cast : ℤ → ℚ) h4
    <;> push_cast at h1' h2' h3' h4' <;> linarith

end Cut

end Diagram

end Grid
