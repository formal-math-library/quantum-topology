/-
The bidegree of the pentagon map of a commutation of two adjacent columns of a grid diagram.
-/
import Canon.Lemmas.Grid.CommutationChains
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.GradingMoves

/-!
# The bidegree of the pentagon map of a commutation

Let `G'` be the grid diagram obtained from `G` by exchanging the adjacent columns `i` and `j`,
with `j` to the right of `i`, and let `ra`, `rb` be two rows such that the decorations of the
column `j` lie in the rows from `ra` to `rb` and those of the column `i` in the rows from `rb` to
`ra`.  A pentagon through the bottom of the row `ra` from the state `x` of `G` to the state `y`
of `G'` is recorded by an empty rectangle from `x` to `y` with a side on the circle `j` that
passes the bottom of the row `ra`, and by its 2-chain `C` on the cells of `G`
(`Grid.pentChain j i ra`).

## Main results

* `Grid.EmptyRectB.exists_pentChain_eq`: the 2-chain of the pentagon in the columns `i` and `j`,
  in terms of the 2-chain of the rectangle.
* `Grid.Diagram.maslov_tgt_of_pentCond`: `M'(y) = M(x) + 2 ∑ₗ Oₗ(C)`, for the Maslov function `M`
  of `G` and `M'` of `G'`.
* `Grid.Diagram.alexander_tgt_of_pentCond`: `A'(y) = A(x) - ∑ₗ (Xₗ(C) - Oₗ(C))` in every
  component, the sum being over the columns of `G` whose decorations lie on the component.
* `Grid.Diagram.generatorDegree_pentChain_fst`, `Grid.Diagram.generatorDegree_pentChain_snd`: the
  generator of `G'` at the state `y` whose exponents are those of `m + O(C)` with the variables
  of the columns `i` and `j` exchanged has the Maslov grading of the generator `U^m x` of `G`,
  and its Alexander gradings are those of `U^m x` lowered by the multiplicities of `C` at the
  `X`s.
* `Grid.Diagram.generatorDegree_pentChain_of_forall_comp`: if `C` contains no `X`, the two
  generators have the same bidegree, for any multi-grading `t` of `G` and the matching
  multi-grading of `G'`.
-/

namespace Grid

open Finset Equiv

variable {n : ℕ} {i j : Fin n}

/-- A sum of a function that vanishes outside two different indices. -/
theorem sum_eq_ite_add_ite {M : Type*} [AddCommMonoid M] (hij : i ≠ j) (s : Finset (Fin n))
    (f : Fin n → M) (hf : ∀ l, l ≠ i → l ≠ j → f l = 0) :
    ∑ l ∈ s, f l = (if i ∈ s then f i else 0) + (if j ∈ s then f j else 0) := by
  have h : ∀ l ∈ s, f l = (if l = i then f i else 0) + (if l = j then f j else 0) := by
    intro l _
    by_cases h1 : l = i
    · subst h1
      rw [if_pos rfl, if_neg hij, add_zero]
    · by_cases h2 : l = j
      · subst h2
        rw [if_neg h1, if_pos rfl, zero_add]
      · rw [if_neg h1, if_neg h2, hf l h1 h2, add_zero]
  rw [sum_congr rfl h, sum_add_distrib, sum_ite_eq', sum_ite_eq']

/-- In the two columns next to the circle `j`, the 2-chain of a pentagon through the bottom of
the row `ra` is the 2-chain of its rectangle with the two columns exchanged, changed by the rows
from the point of the initial state on the circle `j` up to the row `ra`, and by a constant. -/
theorem EmptyRectB.exists_pentChain_eq (hij : (i : ℕ) + 1 = j) {ra : Fin n} (r : EmptyRectB n)
    (hr : PentCond j ra r.rect) :
    ∃ ε : ℤ, ∀ ρ,
      pentChain j i ra r.rect (i, ρ) = r.rect.chain (j, ρ) - arcInd (r.src j) ra ρ + ε ∧
      pentChain j i ra r.rect (j, ρ) = r.rect.chain (i, ρ) + arcInd (r.src j) ra ρ - ε := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hlr := r.rect.left_ne_right
  have hbt := r.rect.bottom_ne_top
  obtain ⟨hside | hside, harc⟩ := hr
  · have hsrc : r.src j = r.rect.top := by rw [← hside]; exact r.src_right
    refine ⟨1, fun ρ => ?_⟩
    rw [hsrc]
    simp only [pentChain, if_neg hne, if_true, RectB.chain, arcInd, hside]
    unfold InArc at *
    simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
    constructor <;> split_ifs <;> omega
  · have hsrc : r.src j = r.rect.bottom := by rw [← hside]; exact r.src_left
    refine ⟨0, fun ρ => ?_⟩
    rw [hsrc]
    simp only [pentChain, if_neg hne, if_true, RectB.chain, arcInd, hside]
    unfold InArc at *
    simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *
    constructor <;> split_ifs <;> omega

namespace Diagram

/-- The exponents of the 2-chain of a pentagon are its multiplicities at the `O`s. -/
theorem coe_chainExponent_pentChain (G : Diagram n) (f s c : Fin n) (q : RectB n) (l : Fin n) :
    ((G.chainExponent (pentChain f s c q) l : ℕ) : ℤ) = pentChain f s c q (l, G.O l) :=
  Int.toNat_of_nonneg (pentChain_nonneg f s c q _)

section Pentagon

variable (hij : (i : ℕ) + 1 = j) (G G' : Diagram n) (hO : G'.O = G.O * swap i j)
  {ra rb : Fin n} (r : EmptyRectB n) (hr : PentCond j ra r.rect)

include hij hO hr

/-- **The Maslov grading across a pentagon.**  For a pentagon from the state `x` of `G` to the
state `y` of the commuted diagram `G'`, with 2-chain `C` on the cells of `G`:
`M'(y) = M(x) + 2 ∑ₗ Oₗ(C)`. -/
theorem maslov_tgt_of_pentCond (hOj : InArc ra rb (G.O j)) (hOi : InArc rb ra (G.O i)) :
    G'.maslov r.tgt = G.maslov r.src + 2 * ∑ c, pentChain j i ra r.rect (c, G.O c) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have h1 := G'.maslov_src r
  have h2 := maslov_mul_swap_of_inArc hlt (by omega) G G' hO hOj hOi r.src
  have h3 : ∑ c, r.rect.chain (c, G'.O c) = ∑ c, r.rect.chain (swap i j c, G.O c) := by
    rw [← Equiv.sum_comp (swap i j) fun c => r.rect.chain (swap i j c, G.O c)]
    refine sum_congr rfl fun c _ => ?_
    rw [swap_apply_self, hO, Perm.mul_apply]
  obtain ⟨ε, hε⟩ := r.exists_pentChain_eq hij hr
  have h4 := sum_eq_ite_add_ite hne univ
    (fun c => r.rect.chain (swap i j c, G.O c) - pentChain j i ra r.rect (c, G.O c))
    fun l hl1 hl2 => by
      rw [swap_apply_of_ne_of_ne hl1 hl2, pentChain, if_neg hl2, if_neg hl1, sub_self]
  rw [sum_sub_distrib, if_pos (mem_univ _), if_pos (mem_univ _), swap_apply_left,
    swap_apply_right, (hε (G.O i)).1, (hε (G.O j)).2] at h4
  unfold arcInd at h4
  linarith

/-- **The Alexander gradings across a pentagon.**  For a pentagon from the state `x` of `G` to
the state `y` of the commuted diagram `G'`, with 2-chain `C` on the cells of `G`, and the
component of `G'` through the column `k`, which is the component of `G` through the column that
`k` is exchanged with: `A'(y) = A(x) - ∑ₗ (Xₗ(C) - Oₗ(C))`, the sum being over the columns `l`
of `G` whose decorations lie on the component. -/
theorem alexander_tgt_of_pentCond (hX : G'.X = G.X * swap i j) (hOj : InArc ra rb (G.O j))
    (hXj : InArc ra rb (G.X j)) (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i))
    (k : Fin n) :
    G'.alexander r.tgt (G'.comp k) = G.alexander r.src (G.comp (swap i j k)) -
      ((∑ l ∈ G.columns (G.comp (swap i j k)),
        (pentChain j i ra r.rect (l, G.X l) - pentChain j i ra r.rect (l, G.O l)) : ℤ) : ℚ) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have h1 := G'.alexander_src_sub_tgt r (G'.comp k)
  have h2 := alexander_mul_swap_of_inArc hlt (by omega) G G' hO hX hOj hXj hOi hXi r.src k
  have h3 : ∑ l ∈ G'.columns (G'.comp k), (r.rect.chain (l, G'.X l) - r.rect.chain (l, G'.O l)) =
      ∑ l ∈ G.columns (G.comp (swap i j k)),
        (r.rect.chain (swap i j l, G.X l) - r.rect.chain (swap i j l, G.O l)) := by
    rw [columns_of_mul_right (swap i j) hO hX k, sum_map]
    refine sum_congr rfl fun l _ => ?_
    rw [hO, hX, Perm.mul_apply, Perm.mul_apply, symm_swap, coe_toEmbedding, swap_apply_self]
  obtain ⟨ε, hε⟩ := r.exists_pentChain_eq hij hr
  have h4 := sum_eq_ite_add_ite hne (G.columns (G.comp (swap i j k)))
    (fun l => r.rect.chain (swap i j l, G.X l) - r.rect.chain (swap i j l, G.O l) -
      (pentChain j i ra r.rect (l, G.X l) - pentChain j i ra r.rect (l, G.O l)))
    fun l hl1 hl2 => by
      rw [swap_apply_of_ne_of_ne hl1 hl2, pentChain, pentChain, if_neg hl2, if_neg hl1,
        if_neg hl2, if_neg hl1, sub_self]
  simp only [G.mem_columns] at h4
  rw [sum_sub_distrib, swap_apply_left, swap_apply_right,
    (hε (G.X i)).1, (hε (G.O i)).1, (hε (G.X j)).2, (hε (G.O j)).2] at h4
  unfold arcInd at h4
  rw [h3] at h1
  have h5 := congrArg (Int.cast : ℤ → ℚ) h4
  by_cases hci : G.comp i = G.comp (swap i j k) <;>
    by_cases hcj : G.comp j = G.comp (swap i j k) <;>
    simp only [hci, hcj, if_true, if_false] at h2 h5 <;>
    push_cast at h1 h2 h5 ⊢ <;> linarith

/-- **A pentagon preserves the Maslov grading**: the generator `U^m x` of `G` and the generator
of the commuted diagram `G'` that a pentagon from `x` assigns to it have the same Maslov
grading. -/
theorem generatorDegree_pentChain_fst (hOj : InArc ra rb (G.O j)) (hOi : InArc rb ra (G.O i))
    (m : Fin n → ℕ) :
    (G'.generatorDegree
        (r.tgt, (m + G.chainExponent (pentChain j i ra r.rect)) ∘ swap i j)).1 =
      (G.generatorDegree (r.src, m)).1 := by
  have h1 := maslov_tgt_of_pentCond hij G G' hO r hr hOj hOi
  have h2 := Equiv.sum_comp (swap i j)
    fun l => (((m + G.chainExponent (pentChain j i ra r.rect)) l : ℕ) : ℤ)
  unfold generatorDegree
  simp only [Function.comp_apply, Pi.add_apply, Nat.cast_add, sum_add_distrib,
    G.coe_chainExponent_pentChain] at h2 ⊢
  rw [h2, h1]
  ring

/-- **A pentagon lowers the Alexander gradings by its multiplicities at the `X`s**: the
Alexander grading, in the component of `G'` through the column `k`, of the generator of the
commuted diagram `G'` that a pentagon from `x` with 2-chain `C` assigns to the generator `U^m x`
of `G` is the Alexander grading of `U^m x` in the component of `G` through the column
`swap i j k`, minus the sum of the multiplicities of `C` at the `X`s of that component. -/
theorem generatorDegree_pentChain_snd (hX : G'.X = G.X * swap i j) (hOj : InArc ra rb (G.O j))
    (hXj : InArc ra rb (G.X j)) (hOi : InArc rb ra (G.O i)) (hXi : InArc rb ra (G.X i))
    (m : Fin n → ℕ) (k : Fin n) :
    (G'.generatorDegree
        (r.tgt, (m + G.chainExponent (pentChain j i ra r.rect)) ∘ swap i j)).2 (G'.comp k) =
      (G.generatorDegree (r.src, m)).2 (G.comp (swap i j k)) -
        ((∑ l ∈ G.columns (G.comp (swap i j k)), pentChain j i ra r.rect (l, G.X l) : ℤ) : ℚ) := by
  have h1 := alexander_tgt_of_pentCond hij G G' hO r hr hX hOj hXj hOi hXi k
  have he : ∀ l, ((G.chainExponent (pentChain j i ra r.rect) l : ℕ) : ℚ) =
      ((pentChain j i ra r.rect (l, G.O l) : ℤ) : ℚ) := fun l => by
    rw [← G.coe_chainExponent_pentChain]; rfl
  unfold generatorDegree
  simp only
  rw [columns_of_mul_right (swap i j) hO hX k, sum_map, h1]
  simp only [Function.comp_apply, Pi.add_apply, Nat.cast_add, sum_add_distrib, symm_swap,
    coe_toEmbedding, swap_apply_self, he, sum_sub_distrib, Int.cast_sub, Int.cast_sum]
  ring

end Pentagon

/-- **A pentagon preserves the bidegree, for any multi-grading.**  Let `t` be a function on the
components of `G` and `t'` the matching function on the components of the commuted diagram `G'`.
If the generator `U^m x` of `G` has Maslov grading `d` and Alexander multi-grading `t`, then the
generator of `G'` that a pentagon without `X` from `x` through the bottom of the row `ra`
assigns to it has Maslov grading `d` and Alexander multi-grading `t'`. -/
theorem generatorDegree_pentChain_of_forall_comp (hij : (i : ℕ) + 1 = j) (G G' : Diagram n)
    (hO : G'.O = G.O * swap i j) (hX : G'.X = G.X * swap i j) {ra rb : Fin n}
    (hOj : InArc ra rb (G.O j)) (hXj : InArc ra rb (G.X j)) (hOi : InArc rb ra (G.O i))
    (hXi : InArc rb ra (G.X i)) (r : EmptyRectB n) (hr : PentCond j ra r.rect)
    (hr0 : ∀ c, pentChain j i ra r.rect (c, G.X c) = 0) (m : Fin n → ℕ) (d : ℤ)
    (t : G.Component → ℚ) (t' : G'.Component → ℚ)
    (ht : ∀ c, t' (G'.comp (swap i j c)) = t (G.comp c))
    (h : G.generatorDegree (r.src, m) = (d, t)) :
    G'.generatorDegree (r.tgt, (m + G.chainExponent (pentChain j i ra r.rect)) ∘ swap i j) =
      (d, t') := by
  refine Prod.ext ?_ (funext fun c' => ?_)
  · rw [generatorDegree_pentChain_fst hij G G' hO r hr hOj hOi m, h]
  · obtain ⟨k, rfl⟩ := G'.comp_surjective c'
    have hk := ht (swap i j k)
    rw [swap_apply_self] at hk
    rw [generatorDegree_pentChain_snd hij G G' hO r hr hX hOj hXj hOi hXi m k, h]
    simp only [hr0, sum_const_zero, Int.cast_zero, sub_zero]
    exact hk.symm

end Diagram

end Grid
