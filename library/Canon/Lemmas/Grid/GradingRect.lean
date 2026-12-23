import Canon.Grid.Rect
import Canon.Grid.Grading
import Canon.Lemmas.Grid.Diagram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# The Maslov and Alexander functions across a rectangle

For an empty rectangle `r` from the grid state `x` to the grid state `y` and a grid diagram `G`:

* `Grid.Diagram.maslov_src`: `M(x) = M(y) + 1 - 2 ∑ᵢ Oᵢ(r)` (Lemma 2.5 of Manolescu, Ozsváth,
  Szabó and Thurston);
* `Grid.Diagram.alexander_src_sub_tgt`: `A_c(x) - A_c(y) = ∑ᵢ (Xᵢ(r) - Oᵢ(r))`, the sum being
  over the columns of the component `c`.

The proof does not cut the torus open at a corner of the rectangle.  The pair counts are written
as double sums of products of indicator functions; the change from `x` to `y` is then bilinear in
the functions `[a ≤ i] - [b ≤ i]`, which differ from the indicators of the cyclic intervals by
constants, and the constants cancel.
-/

namespace Grid

variable {n : ℕ}

section PairCount

/-- `I(A, B)` for the images of two finite sets under injective maps, as a double sum. -/
theorem pairCount_image_image {α β : Type*} (s : Finset α) (t : Finset β)
    {f : α → ℕ × ℕ} {g : β → ℕ × ℕ} (hf : Function.Injective f) (hg : Function.Injective g) :
    (pairCount (s.image f) (t.image g) : ℤ) =
      ∑ i ∈ s, ∑ j ∈ t, if (f i).1 < (g j).1 ∧ (f i).2 < (g j).2 then 1 else 0 := by
  classical
  unfold pairCount
  rw [← Finset.prodMap_image_product, Finset.filter_image,
    Finset.card_image_of_injective _ (hf.prodMap hg), Finset.natCast_card_filter,
    Finset.sum_product]
  rfl

/-- `I(x, y)` for two grid states. -/
theorem pairCount_statePoints_statePoints (x y : Equiv.Perm (Fin n)) :
    (pairCount (statePointsB x) (statePointsB y) : ℤ) =
      ∑ i, ∑ j, if i < j ∧ x i < y j then 1 else 0 := by
  unfold statePointsB
  rw [pairCount_image_image]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [Fin.lt_def]
    omega
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)

/-- `I(x, O)` for a grid state and a set of decorations. -/
theorem pairCount_statePoints_markPoints (x σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    (pairCount (statePointsB x) (markPoints σ s) : ℤ) =
      ∑ i, ∑ j ∈ s, if i ≤ j ∧ x i ≤ σ j then 1 else 0 := by
  unfold statePointsB markPoints
  rw [pairCount_image_image]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [Fin.le_def]
    omega
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)

/-- `I(O, x)` for a set of decorations and a grid state. -/
theorem pairCount_markPoints_statePoints (x σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    (pairCount (markPoints σ s) (statePointsB x) : ℤ) =
      ∑ i ∈ s, ∑ j, if i < j ∧ σ i < x j then 1 else 0 := by
  unfold statePointsB markPoints
  rw [pairCount_image_image]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [Fin.lt_def]
    omega
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  · intro i j h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext (by omega)

end PairCount

section Step

/-- The function `[a ≤ i] - [b ≤ i]` of `i`, with values in `{-1, 0, 1}`. -/
def stepDiff (a b i : Fin n) : ℤ := (if a ≤ i then 1 else 0) - (if b ≤ i then 1 else 0)

/-- `[a ≤ i] - [b ≤ i]` is the indicator of the cyclic interval from `a` to `b`, minus `1` when
that interval passes through the cut (`b < a`). -/
theorem stepDiff_eq {a b : Fin n} (hab : a ≠ b) (i : Fin n) :
    stepDiff a b i = (if InArc a b i then 1 else 0) - (if b < a then 1 else 0) := by
  have hne : a ≠ b := hab
  unfold stepDiff InArc
  split_ifs <;> omega

/-- The sum of `[a ≤ i] - [b ≤ i]` over a set of indices, through the cyclic interval. -/
theorem sum_stepDiff_mul_stepDiff {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    ∑ j ∈ s, stepDiff a b j * stepDiff c d (σ j) =
      ∑ j ∈ s, (if InArc a b j ∧ InArc c d (σ j) then 1 else 0)
        - (if d < c then 1 else 0) * ∑ j ∈ s, (if InArc a b j then 1 else 0)
        - (if b < a then 1 else 0) * ∑ j ∈ s, (if InArc c d (σ j) then 1 else 0)
        + (if b < a then 1 else 0) * (if d < c then 1 else 0) * s.card := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stepDiff_eq hab, stepDiff_eq hcd, ite_and]
  split_ifs <;> simp

/-- Away from the four corner indices, the alternating sum of the strict corner counts is the
product of the two step differences. -/
theorem strictCorner_eq_stepDiff_mul {a b c d j v : Fin n} (hja : j ≠ a) (hjb : j ≠ b)
    (hvc : v ≠ c) (hvd : v ≠ d) :
    ((if a < j ∧ c < v then 1 else 0) + (if b < j ∧ d < v then 1 else 0)
      - (if a < j ∧ d < v then 1 else 0) - (if b < j ∧ c < v then 1 else 0) : ℤ) =
      stepDiff a b j * stepDiff c d v := by
  have e1 : a < j ↔ a ≤ j := ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hja)⟩
  have e2 : b < j ↔ b ≤ j := ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hjb)⟩
  have e3 : c < v ↔ c ≤ v := ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hvc)⟩
  have e4 : d < v ↔ d ≤ v := ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hvd)⟩
  unfold stepDiff
  simp only [e1, e2, e3, e4]
  by_cases h1 : a ≤ j <;> by_cases h2 : b ≤ j <;> by_cases h3 : c ≤ v <;> by_cases h4 : d ≤ v <;>
    simp [h1, h2, h3, h4]

/-- At the two corner indices the alternating sums of the strict corner counts and the products
of the step differences have the same total. -/
theorem strictCorner_corners {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (((if a < a ∧ c < c then 1 else 0) + (if b < a ∧ d < c then 1 else 0)
        - (if a < a ∧ d < c then 1 else 0) - (if b < a ∧ c < c then 1 else 0) : ℤ)
        - stepDiff a b a * stepDiff c d c)
      + (((if a < b ∧ c < d then 1 else 0) + (if b < b ∧ d < d then 1 else 0)
        - (if a < b ∧ d < d then 1 else 0) - (if b < b ∧ c < d then 1 else 0) : ℤ)
        - stepDiff a b b * stepDiff c d d) = 0 := by
  unfold stepDiff
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hcd with h' | h' <;>
    simp [h, h', h.le, h'.le, h.not_gt, h'.not_gt, h.not_ge, h'.not_ge]

/-- The alternating sum of the strict corner counts, in the other direction, is the product of
the two step differences. -/
theorem strictCorner_eq_stepDiff_mul' (a b c d i v : Fin n) :
    ((if i < a ∧ v < c then 1 else 0) + (if i < b ∧ v < d then 1 else 0)
      - (if i < a ∧ v < d then 1 else 0) - (if i < b ∧ v < c then 1 else 0) : ℤ) =
      stepDiff a b i * stepDiff c d v := by
  unfold stepDiff
  simp only [← not_le]
  by_cases h1 : a ≤ i <;> by_cases h2 : b ≤ i <;> by_cases h3 : c ≤ v <;> by_cases h4 : d ≤ v <;>
    simp [h1, h2, h3, h4]

end Step

section Rectangle

variable (r : EmptyRectB n)

/-- A sum over the points of the initial state minus the same sum over the points of the final
state of a rectangle: only the four corners contribute. -/
theorem EmptyRectB.sum_src_sub_sum_tgt (F : Fin n → Fin n → ℤ) :
    ∑ i, F i (r.src i) - ∑ i, F i (r.tgt i) =
      F r.rect.left r.rect.bottom + F r.rect.right r.rect.top
        - F r.rect.left r.rect.top - F r.rect.right r.rect.bottom := by
  rw [← Finset.sum_sub_distrib,
    Fintype.sum_eq_add r.rect.left r.rect.right r.rect.left_ne_right]
  · rw [r.src_left, r.src_right, r.tgt_left, r.tgt_right]
    ring
  · rintro i ⟨h1, h2⟩
    rw [r.agree i h1 h2, sub_self]

/-- The points of the initial state lying on the cells of the rectangle: only the lower left
corner. -/
theorem EmptyRectB.sum_inArc_src :
    ∑ j, (if InArc r.rect.left r.rect.right j ∧ InArc r.rect.bottom r.rect.top (r.src j)
      then 1 else 0 : ℤ) = 1 := by
  rw [Fintype.sum_eq_single r.rect.left]
  · rw [r.src_left, if_pos]
    have h1 := r.rect.left_ne_right
    have h2 := r.rect.bottom_ne_top
    unfold InArc
    omega
  · intro j hj
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have hne : r.src j ≠ r.rect.bottom := by
      rw [← r.src_left]
      exact fun h => hj (r.src.injective h)
    have h3 := r.empty j
    have h4 := r.rect.left_ne_right
    unfold InArc at h1 h2
    unfold InOpenArc at h3
    omega

/-- No point of the final state lies on the cells of the rectangle. -/
theorem EmptyRectB.sum_inArc_tgt :
    ∑ j, (if InArc r.rect.left r.rect.right j ∧ InArc r.rect.bottom r.rect.top (r.tgt j)
      then 1 else 0 : ℤ) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  rintro ⟨h1, h2⟩
  by_cases hj : j = r.rect.left
  · rw [hj, r.tgt_left] at h2
    unfold InArc at h2
    omega
  · have hjr : j ≠ r.rect.right := by
      rintro rfl
      unfold InArc at h1
      omega
    rw [r.agree j hj hjr] at h2
    have hne : r.src j ≠ r.rect.bottom := by
      rw [← r.src_left]
      exact fun h => hj (r.src.injective h)
    have h3 := r.empty j
    unfold InArc at h1 h2
    unfold InOpenArc at h3
    omega

/-- The change, from the initial to the final state of a rectangle, of the number of points
of the state weakly below and to the left of a decoration plus the number strictly above and to
the right of it. -/
theorem EmptyRectB.sum_mark_src_sub_tgt (i₀ j₀ : Fin n) :
    (∑ i, (if i ≤ i₀ ∧ r.src i ≤ j₀ then 1 else 0 : ℤ)
        + ∑ i, (if i₀ < i ∧ j₀ < r.src i then 1 else 0 : ℤ))
      - (∑ i, (if i ≤ i₀ ∧ r.tgt i ≤ j₀ then 1 else 0 : ℤ)
        + ∑ i, (if i₀ < i ∧ j₀ < r.tgt i then 1 else 0 : ℤ)) =
      2 * (stepDiff r.rect.left r.rect.right i₀ * stepDiff r.rect.bottom r.rect.top j₀) := by
  have h1 := r.sum_src_sub_sum_tgt fun i v => if i ≤ i₀ ∧ v ≤ j₀ then 1 else 0
  have h2 := r.sum_src_sub_sum_tgt fun i v => if i₀ < i ∧ j₀ < v then 1 else 0
  have h3 : ∀ p q p' q' : ℤ, p + q - (p' + q') = (p - p') + (q - q') := fun _ _ _ _ => by ring
  rw [h3, h1, h2]
  unfold stepDiff
  simp only [← not_le]
  by_cases e1 : r.rect.left ≤ i₀ <;> by_cases e2 : r.rect.right ≤ i₀ <;>
    by_cases e3 : r.rect.bottom ≤ j₀ <;> by_cases e4 : r.rect.top ≤ j₀ <;>
    simp [e1, e2, e3, e4]

/-- The change of `I(x, O) + I(O, x)` from the initial to the final state of a rectangle, for
a set of decorations. -/
theorem EmptyRectB.symPairCount_markPoints_sub (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    symPairCount (statePointsB r.src) (markPoints σ s)
        - symPairCount (statePointsB r.tgt) (markPoints σ s) =
      2 * ∑ j ∈ s, stepDiff r.rect.left r.rect.right j *
        stepDiff r.rect.bottom r.rect.top (σ j) := by
  unfold symPairCount
  rw [pairCount_statePoints_markPoints, pairCount_markPoints_statePoints,
    pairCount_statePoints_markPoints, pairCount_markPoints_statePoints,
    Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_comm (s := Finset.univ) (t := s),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact r.sum_mark_src_sub_tgt j (σ j)

/-- The change of `I(x, x)` from the initial to the final state of a rectangle. -/
theorem EmptyRectB.pairCount_statePoints_sub :
    (pairCount (statePointsB r.src) (statePointsB r.src) : ℤ)
        - pairCount (statePointsB r.tgt) (statePointsB r.tgt) =
      ∑ j, stepDiff r.rect.left r.rect.right j * stepDiff r.rect.bottom r.rect.top (r.src j)
        + ∑ j, stepDiff r.rect.left r.rect.right j *
          stepDiff r.rect.bottom r.rect.top (r.tgt j) := by
  have hab := r.rect.left_ne_right
  have hcd := r.rect.bottom_ne_top
  have key : ∀ p q m : ℤ, p - q = (p - m) + (m - q) := fun _ _ _ => by ring
  rw [key _ _ (pairCount (statePointsB r.tgt) (statePointsB r.src) : ℤ)]
  congr 1
  · rw [pairCount_statePoints_statePoints, pairCount_statePoints_statePoints,
      Finset.sum_comm, Finset.sum_comm (f := fun i j => if i < j ∧ r.tgt i < r.src j then 1 else 0),
      ← Finset.sum_sub_distrib]
    have h1 : ∀ j, (∑ i, (if i < j ∧ r.src i < r.src j then 1 else 0 : ℤ))
        - ∑ i, (if i < j ∧ r.tgt i < r.src j then 1 else 0 : ℤ) =
        (if r.rect.left < j ∧ r.rect.bottom < r.src j then 1 else 0)
          + (if r.rect.right < j ∧ r.rect.top < r.src j then 1 else 0)
          - (if r.rect.left < j ∧ r.rect.top < r.src j then 1 else 0)
          - (if r.rect.right < j ∧ r.rect.bottom < r.src j then 1 else 0) := fun j =>
      r.sum_src_sub_sum_tgt fun i v => if i < j ∧ v < r.src j then 1 else 0
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      Fintype.sum_eq_add r.rect.left r.rect.right hab]
    · rw [r.src_left, r.src_right]
      exact strictCorner_corners hab hcd
    · rintro j ⟨hj1, hj2⟩
      have hc : r.src j ≠ r.rect.bottom := by
        rw [← r.src_left]
        exact fun h => hj1 (r.src.injective h)
      have hd : r.src j ≠ r.rect.top := by
        rw [← r.src_right]
        exact fun h => hj2 (r.src.injective h)
      rw [strictCorner_eq_stepDiff_mul hj1 hj2 hc hd, sub_self]
  · rw [pairCount_statePoints_statePoints, pairCount_statePoints_statePoints,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := r.sum_src_sub_sum_tgt fun j v => if i < j ∧ r.tgt i < v then 1 else 0
    rw [h2]
    exact strictCorner_eq_stepDiff_mul' _ _ _ _ i (r.tgt i)

end Rectangle

namespace Diagram

variable (G : Diagram n) (r : EmptyRectB n)

/-- **Lemma 2.5 of the source.** For an empty rectangle `r` from `x` to `y`:
`M(x) = M(y) + 1 - 2 ∑ᵢ Oᵢ(r)`, where `Oᵢ(r)` is the number of times (`0` or `1`) the `O` of
column `i` lies in `r`. -/
theorem maslov_src :
    G.maslov r.src = G.maslov r.tgt + 1 - 2 * ∑ i, r.rect.chain (i, G.O i) := by
  have hab := r.rect.left_ne_right
  have hcd := r.rect.bottom_ne_top
  have h1 := r.pairCount_statePoints_sub
  have h2 := r.symPairCount_markPoints_sub G.O Finset.univ
  have hH : ∀ σ : Equiv.Perm (Fin n),
      ∑ j, (if InArc r.rect.bottom r.rect.top (σ j) then 1 else 0 : ℤ) =
        ∑ v, (if InArc r.rect.bottom r.rect.top v then 1 else 0 : ℤ) :=
    fun σ => Equiv.sum_comp σ fun v => (if InArc r.rect.bottom r.rect.top v then 1 else 0 : ℤ)
  rw [sum_stepDiff_mul_stepDiff hab hcd r.src Finset.univ,
    sum_stepDiff_mul_stepDiff hab hcd r.tgt Finset.univ, r.sum_inArc_src, r.sum_inArc_tgt,
    hH, hH] at h1
  rw [sum_stepDiff_mul_stepDiff hab hcd G.O Finset.univ, hH] at h2
  have hchain : ∑ i, r.rect.chain (i, G.O i) =
      ∑ j, (if InArc r.rect.left r.rect.right j ∧ InArc r.rect.bottom r.rect.top (G.O j)
        then 1 else 0 : ℤ) := rfl
  rw [hchain]
  unfold maslov
  linear_combination h1 - h2

/-- Along a component, the decorations `O` and the decorations `X` occupy the same rows. -/
theorem sum_columns_O_eq_sum_columns_X (c : G.Component) (f : Fin n → ℤ) :
    ∑ j ∈ G.columns c, f (G.O j) = ∑ j ∈ G.columns c, f (G.X j) := by
  refine Finset.sum_equiv G.next (fun i => ?_) (fun i _ => ?_)
  · rw [G.mem_columns, G.mem_columns, G.comp_next]
  · rw [G.next_apply, Equiv.apply_symm_apply]

/-- **The Alexander function across a rectangle.** For an empty rectangle `r` from `x` to `y`
and a component `c`: `A_c(x) - A_c(y) = ∑ᵢ (Xᵢ(r) - Oᵢ(r))`, the sum being over the columns
`i` whose decorations lie on `c`. -/
theorem alexander_src_sub_tgt (c : G.Component) :
    G.alexander r.src c - G.alexander r.tgt c =
      ((∑ i ∈ G.columns c, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) : ℤ) : ℚ) := by
  have hab := r.rect.left_ne_right
  have hcd := r.rect.bottom_ne_top
  have hX := r.symPairCount_markPoints_sub G.X (G.columns c)
  have hO := r.symPairCount_markPoints_sub G.O (G.columns c)
  rw [sum_stepDiff_mul_stepDiff hab hcd] at hX hO
  have hrow := G.sum_columns_O_eq_sum_columns_X c
    fun v => if InArc r.rect.bottom r.rect.top v then 1 else 0
  have hchain : ∑ i ∈ G.columns c, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) =
      ∑ j ∈ G.columns c, (if InArc r.rect.left r.rect.right j ∧
          InArc r.rect.bottom r.rect.top (G.X j) then 1 else 0 : ℤ)
        - ∑ j ∈ G.columns c, (if InArc r.rect.left r.rect.right j ∧
          InArc r.rect.bottom r.rect.top (G.O j) then 1 else 0 : ℤ) := by
    rw [Finset.sum_sub_distrib]
    rfl
  rw [hchain]
  unfold alexander
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div, ← sub_div, div_eq_iff (by norm_num)]
  have key : ∀ p q p' q' e e' : ℤ,
      (2 * (p - q) - e - e' - 2 * ((G.numO c : ℤ) - 1))
        - (2 * (p' - q') - e - e' - 2 * ((G.numO c : ℤ) - 1)) =
      2 * ((p - p') - (q - q')) := fun _ _ _ _ _ _ => by ring
  rw [← Int.cast_sub, key, hX, hO, hrow]
  push_cast
  ring

end Diagram

end Grid
