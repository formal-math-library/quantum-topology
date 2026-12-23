/-
The counts of empty rectangles by their multiplicities at the block of a stabilization satisfy the
relations of the algebra of the filtered stabilization maps.
-/
import Canon.Lemmas.Grid.FilteredStabilizationAlgebra
import Canon.Lemmas.Grid.StabilizationMaps
import Canon.Lemmas.Grid.StabilizationShapes

/-!
# The counts by kinds satisfy the algebra of the filtered stabilization maps

The ten operators `Grid.Diagram.stabOp` that do not vanish, counting the empty rectangles by the
cells that they contain among four cells in two columns `p`, `q` and the rows of the `O` and of
the `X` of `p`, satisfy the relations `Grid.StabRelations` of
`Canon.Lemmas.Grid.FilteredStabilizationAlgebra`; at the block of a stabilization, with the
projection `Grid.pointProj` to the generators through the centre of the block, they satisfy
`Grid.StabBlockOne` or `Grid.StabBlockTwo` according to the pattern of the block.

## Main results

* `Grid.Diagram.stabOp_eq_zero`: the six other operators vanish.
* `Grid.Diagram.stabRelations`: the quadratic relations.
* `Grid.Diagram.rectOp_empty_eq_stabOp`: the count of all empty rectangles in terms of the ten
  operators.
* `Grid.pointProj`: the projection to the generators through a lattice point, and how to read
  on it that an operator kills, or maps into, the generators through the point or the others.
* `Grid.Diagram.BlockOne.stabBlockOne`, `Grid.Diagram.BlockTwo.stabBlockTwo`: the two patterns.
-/

open Finset MonomialGenerators

namespace Grid

/-- The 2-chain of a rectangle is a product: its multiplicities at the four cells in two columns
and two rows satisfy the relation of a `2 × 2` determinant. -/
theorem RectB.chain_mul_chain {n : ℕ} (r : RectB n) (a b c d : Fin n) :
    r.chain (a, c) * r.chain (b, d) = r.chain (a, d) * r.chain (b, c) := by
  simp only [RectB.chain]
  split_ifs <;> simp_all

namespace Diagram

variable {n : ℕ} (G : Diagram n) {k : Type*} [CommRing k]

/-- A sum over the sixteen families of multiplicities `0` or `1` at four cells. -/
theorem sum_kinds {M : Type*} [AddCommMonoid M] (f : ℤ × ℤ × ℤ × ℤ → M) :
    ∑ β ∈ kinds, f β =
      f (0, 0, 0, 0) + f (0, 0, 0, 1) + f (0, 0, 1, 0) + f (0, 0, 1, 1) + f (0, 1, 0, 0) +
        f (0, 1, 0, 1) + f (0, 1, 1, 0) + f (0, 1, 1, 1) + f (1, 0, 0, 0) + f (1, 0, 0, 1) +
        f (1, 0, 1, 0) + f (1, 0, 1, 1) + f (1, 1, 0, 0) + f (1, 1, 0, 1) + f (1, 1, 1, 0) +
        f (1, 1, 1, 1) := by
  simp only [kinds, Finset.sum_product, Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
    not_false_eq_true, Finset.sum_singleton]
  abel

/-- The operator `stabOp` vanishes unless its multiplicities are `0` or `1` and satisfy the
relation of a `2 × 2` determinant: a rectangle that contains two opposite cells of the four
contains all of them. -/
theorem stabOp_eq_zero (S : EmptyRectB n → ℤˣ) (p q : Fin n) {a : ℤ × ℤ × ℤ × ℤ}
    (h : ¬ ((a.1 = 0 ∨ a.1 = 1) ∧ (a.2.1 = 0 ∨ a.2.1 = 1) ∧ (a.2.2.1 = 0 ∨ a.2.2.1 = 1) ∧
      (a.2.2.2 = 0 ∨ a.2.2.2 = 1) ∧ a.1 * a.2.2.2 = a.2.1 * a.2.2.1)) :
    G.stabOp k S p q a = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ t
  rw [single_eq_smul_single_one, map_smul, stabOp_single, LinearMap.zero_apply]
  convert smul_zero t
  refine Finset.sum_eq_zero fun r _ => if_neg fun hr => h ?_
  have h0 := r.rect.chain_eq_zero_or_eq_one
  rw [← hr]
  exact ⟨h0 _, h0 _, h0 _, h0 _, r.rect.chain_mul_chain p q (G.O p) (G.X p)⟩

/-- The operator `stabOp` on the right-hand side, for a total of multiplicities without a row or
a column. -/
theorem stabConst_eq_zero (p q : Fin n) {α : ℤ × ℤ × ℤ × ℤ} (h1 : α ≠ (1, 0, 1, 0))
    (h2 : α ≠ (0, 1, 0, 1)) (h3 : α ≠ (1, 1, 0, 0)) (h4 : α ≠ (0, 0, 1, 1)) (h5 : α ≠ 0) :
    G.stabConst k p q α = 0 := by
  rw [stabConst, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

/-- The right-hand side for the row of the `O` of the column `p`. -/
theorem stabConst_row_O (p q : Fin n) : G.stabConst k p q (1, 0, 1, 0) = 1 := by
  rw [stabConst, if_pos rfl]
  rfl

/-- The right-hand side for the row of the `X` of the column `p`. -/
theorem stabConst_row_X (p q : Fin n) :
    G.stabConst k p q (0, 1, 0, 1) = mulVar k (Equiv.Perm (Fin n)) (G.O.symm (G.X p)) := by
  rw [stabConst, if_neg (by decide), if_pos rfl]

/-- The right-hand side for the column `p`. -/
theorem stabConst_column_p (p q : Fin n) : G.stabConst k p q (1, 1, 0, 0) = -1 := by
  rw [stabConst, if_neg (by decide), if_neg (by decide), if_pos rfl]
  rfl

/-- The right-hand side for the column `q`. -/
theorem stabConst_column_q (p q : Fin n) :
    G.stabConst k p q (0, 0, 1, 1) = -mulVar k (Equiv.Perm (Fin n)) q := by
  rw [stabConst, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]

/-- **The count of all empty rectangles in terms of the ten operators**: those through the `O`
of the column `p` are multiplied by the variable of `p`. -/
theorem rectOp_empty_eq_stabOp (S : EmptyRectB n → ℤˣ) (p q : Fin n) :
    (G.rectOp k S ∅ : Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)) =
      G.stabOp k S p q (0, 0, 0, 0) + G.stabOp k S p q (0, 1, 0, 0) +
        G.stabOp k S p q (0, 0, 1, 0) + G.stabOp k S p q (0, 0, 0, 1) +
        G.stabOp k S p q (0, 1, 0, 1) + G.stabOp k S p q (0, 0, 1, 1) +
        mulVar k (Equiv.Perm (Fin n)) p * (G.stabOp k S p q (1, 0, 0, 0) +
          G.stabOp k S p q (1, 0, 1, 0) + G.stabOp k S p q (1, 1, 0, 0) +
          G.stabOp k S p q (1, 1, 1, 1)) := by
  rw [G.rectOp_empty_eq_sum S p q, sum_kinds]
  simp (disch := decide) only [if_pos, if_neg, stabOp_eq_zero, LinearMap.comp_zero, add_zero,
    Module.End.mul_eq_comp, LinearMap.comp_add]
  abel

section Relations

variable {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) {p q : Fin n} (hpq : p ≠ q)
include hS hpq

/-- The composites of two operators `stabOp` with a prescribed total of multiplicities, the
sum over the sixteen families written out. -/
theorem stabOp_comp_sum' (α : ℤ × ℤ × ℤ × ℤ) :
    G.stabOp k S p q (α - (0, 0, 0, 0)) ∘ₗ G.stabOp k S p q (0, 0, 0, 0) +
      G.stabOp k S p q (α - (0, 0, 0, 1)) ∘ₗ G.stabOp k S p q (0, 0, 0, 1) +
      G.stabOp k S p q (α - (0, 0, 1, 0)) ∘ₗ G.stabOp k S p q (0, 0, 1, 0) +
      G.stabOp k S p q (α - (0, 0, 1, 1)) ∘ₗ G.stabOp k S p q (0, 0, 1, 1) +
      G.stabOp k S p q (α - (0, 1, 0, 0)) ∘ₗ G.stabOp k S p q (0, 1, 0, 0) +
      G.stabOp k S p q (α - (0, 1, 0, 1)) ∘ₗ G.stabOp k S p q (0, 1, 0, 1) +
      G.stabOp k S p q (α - (0, 1, 1, 0)) ∘ₗ G.stabOp k S p q (0, 1, 1, 0) +
      G.stabOp k S p q (α - (0, 1, 1, 1)) ∘ₗ G.stabOp k S p q (0, 1, 1, 1) +
      G.stabOp k S p q (α - (1, 0, 0, 0)) ∘ₗ G.stabOp k S p q (1, 0, 0, 0) +
      G.stabOp k S p q (α - (1, 0, 0, 1)) ∘ₗ G.stabOp k S p q (1, 0, 0, 1) +
      G.stabOp k S p q (α - (1, 0, 1, 0)) ∘ₗ G.stabOp k S p q (1, 0, 1, 0) +
      G.stabOp k S p q (α - (1, 0, 1, 1)) ∘ₗ G.stabOp k S p q (1, 0, 1, 1) +
      G.stabOp k S p q (α - (1, 1, 0, 0)) ∘ₗ G.stabOp k S p q (1, 1, 0, 0) +
      G.stabOp k S p q (α - (1, 1, 0, 1)) ∘ₗ G.stabOp k S p q (1, 1, 0, 1) +
      G.stabOp k S p q (α - (1, 1, 1, 0)) ∘ₗ G.stabOp k S p q (1, 1, 1, 0) +
      G.stabOp k S p q (α - (1, 1, 1, 1)) ∘ₗ G.stabOp k S p q (1, 1, 1, 1) =
      G.stabConst k p q α := by
  rw [← G.stabOp_comp_sum hS hpq α, sum_kinds]

/-- **The relations between the ten operators.**  For signs that can serve and two different
columns `p`, `q`, the ten operators `stabOp` that do not vanish, the variable of `p`, the
variable of the `O` in the row of the `X` of `p` and the variable of `q` satisfy
`Grid.StabRelations`. -/
theorem stabRelations :
    StabRelations (R := Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k))
      (G.stabOp k S p q (0, 0, 0, 0)) (G.stabOp k S p q (1, 0, 0, 0))
      (G.stabOp k S p q (0, 1, 0, 0)) (G.stabOp k S p q (0, 0, 1, 0))
      (G.stabOp k S p q (0, 0, 0, 1)) (G.stabOp k S p q (0, 1, 0, 1))
      (G.stabOp k S p q (1, 0, 1, 0)) (G.stabOp k S p q (1, 1, 0, 0))
      (G.stabOp k S p q (0, 0, 1, 1)) (G.stabOp k S p q (1, 1, 1, 1))
      (mulVar k (Equiv.Perm (Fin n)) p) (mulVar k (Equiv.Perm (Fin n)) (G.O.symm (G.X p)))
      (mulVar k (Equiv.Perm (Fin n)) q) := by
  refine
    { V1_Oo := G.mulVar_comp_stabOp S p q _ p
      V1_P := G.mulVar_comp_stabOp S p q _ p
      V1_Bo := G.mulVar_comp_stabOp S p q _ p
      V1_Le := G.mulVar_comp_stabOp S p q _ p
      V1_Ri := G.mulVar_comp_stabOp S p q _ p
      V1_In := G.mulVar_comp_stabOp S p q _ p
      W_Le := G.mulVar_comp_stabOp S p q _ q
      rel_0100 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (0, 1, 0, 0)).trans ?_)
      rel_0101 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (0, 1, 0, 1)).trans ?_)
      rel_0011 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (0, 0, 1, 1)).trans ?_)
      rel_1100 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 1, 0, 0)).trans ?_)
      rel_1010 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 0, 1, 0)).trans ?_)
      rel_1110 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 1, 1, 0)).trans ?_)
      rel_1011 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 0, 1, 1)).trans ?_)
      rel_1101 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 1, 0, 1)).trans ?_)
      rel_0201 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (0, 2, 0, 1)).trans ?_)
      rel_1200 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 2, 0, 0)).trans ?_)
      rel_1211 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 2, 1, 1)).trans ?_)
      rel_0022 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (0, 0, 2, 2)).trans ?_)
      rel_2200 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (2, 2, 0, 0)).trans ?_)
      rel_2020 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (2, 0, 2, 0)).trans ?_)
      rel_2100 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (2, 1, 0, 0)).trans ?_)
      rel_2010 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (2, 0, 1, 0)).trans ?_)
      rel_0112 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (0, 1, 1, 2)).trans ?_)
      rel_1201 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 2, 0, 1)).trans ?_)
      rel_1021 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 0, 2, 1)).trans ?_)
      rel_2110 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (2, 1, 1, 0)).trans ?_)
      rel_1122 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 1, 2, 2)).trans ?_)
      rel_2211 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (2, 2, 1, 1)).trans ?_)
      rel_2121 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (2, 1, 2, 1)).trans ?_)
      rel_1111 := Eq.trans ?_ ((G.stabOp_comp_sum' hS hpq (1, 1, 1, 1)).trans ?_) }
  all_goals
    simp (disch := decide) only [Prod.mk_sub_mk, sub_zero, sub_self, zero_sub, Int.reduceSub,
      Int.reduceNeg, Prod.zero_eq_mk, stabOp_eq_zero, LinearMap.zero_comp, LinearMap.comp_zero,
      add_zero, zero_add, stabConst_eq_zero, stabConst_row_O, stabConst_row_X,
      stabConst_column_p, stabConst_column_q, Module.End.mul_eq_comp] <;> abel

end Relations

end Diagram

/-! ### The projection to the generators through a lattice point -/

section PointProj

variable {n : ℕ} (k : Type*) [CommRing k]

open Classical in
/-- The projection of the free module on the generators `U^m x` to the span of the generators
whose grid state contains the lattice point on the vertical circle `a` and the horizontal
circle `b`, along the span of the other generators. -/
noncomputable def pointProj (a b : Fin n) :
    Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  (Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 a = b}).subtype ∘ₗ
    Finsupp.restrictDom k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 a = b}

variable {k} (a b : Fin n)

/-- The projection maps into the span of the generators through the point. -/
theorem pointProj_mem (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    pointProj k a b z ∈ pointSubmodule k a b :=
  Submodule.coe_mem _

/-- The projection fixes the span of the generators through the point. -/
theorem pointProj_of_mem_pointSubmodule {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ pointSubmodule k a b) : pointProj k a b z = z := by
  classical
  exact congrArg Subtype.val (LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (M := k)
    (R := k) {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | g.1 a = b}) ⟨z, hz⟩)

/-- The projection kills the span of the generators off the point. -/
theorem pointProj_of_mem_pointComplement {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ pointComplement k a b) : pointProj k a b z = 0 :=
  eq_zero_of_mem_point a b _ (pointProj_mem a b z) (by
    classical
    rw [pointComplement, Finsupp.mem_supported] at hz ⊢
    intro g hg
    have hg' : g ∈ (z.filter fun g => g ∈ {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
        g.1 a = b}).support := hg
    rw [Finsupp.support_filter, Finset.mem_filter] at hg'
    exact hz (Finset.mem_coe.2 hg'.1))

/-- A chain and its projection differ by a chain on the generators off the point. -/
theorem sub_pointProj_mem (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    z - pointProj k a b z ∈ pointComplement k a b := by
  obtain ⟨i, hi, m, hm, rfl⟩ := exists_add_of_point a b z
  rw [map_add, pointProj_of_mem_pointSubmodule a b hi, pointProj_of_mem_pointComplement a b hm,
    add_zero, add_sub_cancel_left]
  exact hm

variable {a b} {T : Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)}

/-- The projection is idempotent. -/
theorem pointProj_mul_self : pointProj k a b * pointProj k a b = pointProj k a b :=
  LinearMap.ext fun z => pointProj_of_mem_pointSubmodule a b (pointProj_mem a b z)

/-- An operator with values in the span of the generators off the point is killed by the
projection. -/
theorem pointProj_mul_eq_zero (h : ∀ z, T z ∈ pointComplement k a b) :
    pointProj k a b * T = 0 :=
  LinearMap.ext fun z => pointProj_of_mem_pointComplement a b (h z)

/-- An operator with values in the span of the generators through the point is fixed by the
projection. -/
theorem pointProj_mul_eq_self (h : ∀ z, T z ∈ pointSubmodule k a b) :
    pointProj k a b * T = T :=
  LinearMap.ext fun z => pointProj_of_mem_pointSubmodule a b (h z)

/-- An operator that vanishes on the span of the generators through the point kills the
projection. -/
theorem mul_pointProj_eq_zero (h : ∀ z ∈ pointSubmodule k a b, T z = 0) :
    T * pointProj k a b = 0 :=
  LinearMap.ext fun z => h _ (pointProj_mem a b z)

/-- An operator that vanishes on the span of the generators off the point is not changed by the
projection. -/
theorem mul_pointProj_eq_self (h : ∀ z ∈ pointComplement k a b, T z = 0) :
    T * pointProj k a b = T :=
  LinearMap.ext fun z => by
    have h1 := h _ (sub_pointProj_mem a b z)
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm

/-- An operator that preserves the span of the generators through the point and the span of the
others commutes with the projection. -/
theorem pointProj_mul_comm (h1 : ∀ z ∈ pointSubmodule k a b, T z ∈ pointSubmodule k a b)
    (h2 : ∀ z ∈ pointComplement k a b, T z ∈ pointComplement k a b) :
    pointProj k a b * T = T * pointProj k a b :=
  LinearMap.ext fun z => by
    have h3 := pointProj_of_mem_pointSubmodule a b (h1 _ (pointProj_mem a b z))
    have h4 := pointProj_of_mem_pointComplement a b (h2 _ (sub_pointProj_mem a b z))
    rw [map_sub, map_sub, sub_eq_zero] at h4
    exact h4.trans h3

end PointProj

namespace Diagram

/-! ### The two patterns of the block of a stabilization -/

section Patterns

variable {n : ℕ} {k : Type*} [CommRing k] {G' : Diagram (n + 1)} {p : Fin (n + 1)} {c j : Fin n}
  {S : EmptyRectB (n + 1) → ℤˣ}

/-- The shapes of the counts that hold for both patterns of the block, from their behaviour on
the generators through the centre of the block and on the others. -/
theorem stabShape_of_forall
    (hD0I : ∀ z ∈ pointSubmodule k c.succ j.succ,
      G'.stabOp k S p (p.succAbove c) (0, 0, 0, 0) z ∈ pointSubmodule k c.succ j.succ)
    (hD0N : ∀ z ∈ pointComplement k c.succ j.succ,
      G'.stabOp k S p (p.succAbove c) (0, 0, 0, 0) z ∈ pointComplement k c.succ j.succ)
    (hN : ∀ a ∈ ({(0, 1, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)} :
      Finset (ℤ × ℤ × ℤ × ℤ)), ∀ z,
        G'.stabOp k S p (p.succAbove c) a z ∈ pointComplement k c.succ j.succ)
    (hI : ∀ a ∈ ({(0, 1, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 1, 1, 1)} :
      Finset (ℤ × ℤ × ℤ × ℤ)), ∀ z ∈ pointSubmodule k c.succ j.succ,
        G'.stabOp k S p (p.succAbove c) a z = 0) :
    StabShape (R := Module.End k ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k))
      (pointProj k c.succ j.succ) (G'.stabOp k S p (p.succAbove c) (0, 0, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 1, 0, 1))
      (G'.stabOp k S p (p.succAbove c) (1, 0, 1, 0))
      (G'.stabOp k S p (p.succAbove c) (1, 1, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 0, 1, 1))
      (G'.stabOp k S p (p.succAbove c) (1, 1, 1, 1))
      (mulVar k (Equiv.Perm (Fin (n + 1))) p)
      (mulVar k (Equiv.Perm (Fin (n + 1))) (G'.O.symm (G'.X p)))
      (mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove c)) where
  e_e := pointProj_mul_self
  e_D0 := pointProj_mul_comm hD0I hD0N
  e_To := pointProj_mul_eq_zero (hN _ (by decide))
  To_e := mul_pointProj_eq_zero (hI _ (by decide))
  e_Bo := pointProj_mul_eq_zero (hN _ (by decide))
  Bo_e := mul_pointProj_eq_zero (hI _ (by decide))
  e_Le := pointProj_mul_eq_zero (hN _ (by decide))
  Le_e := mul_pointProj_eq_zero (hI _ (by decide))
  e_Ri := pointProj_mul_eq_zero (hN _ (by decide))
  Ri_e := mul_pointProj_eq_zero (hI _ (by decide))
  e_In := pointProj_mul_eq_zero (hN _ (by decide))
  In_e := mul_pointProj_eq_zero (hI _ (by decide))
  V1_e := (pointProj_mul_comm (fun z hz => mulVar_mem_pointSubmodule _ _ _ z hz)
    fun z hz => mulVar_mem_pointComplement _ _ _ z hz).symm
  V2_e := (pointProj_mul_comm (fun z hz => mulVar_mem_pointSubmodule _ _ _ z hz)
    fun z hz => mulVar_mem_pointComplement _ _ _ z hz).symm
  W_e := (pointProj_mul_comm (fun z hz => mulVar_mem_pointSubmodule _ _ _ z hz)
    fun z hz => mulVar_mem_pointComplement _ _ _ z hz).symm

/-- **The first pattern.**  At a block of the first pattern, for signs that can serve, the ten
counts of empty rectangles by the cells of the block, the projection to the generators through
the centre of the block and the three variables satisfy `Grid.StabBlockOne`. -/
theorem BlockOne.stabBlockOne (hB : G'.BlockOne p c j) (hS : IsSignFunction k S) :
    StabBlockOne (R := Module.End k ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k))
      (pointProj k c.succ j.succ) (G'.stabOp k S p (p.succAbove c) (0, 0, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (1, 0, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 1, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 0, 1, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 0, 0, 1))
      (G'.stabOp k S p (p.succAbove c) (0, 1, 0, 1))
      (G'.stabOp k S p (p.succAbove c) (1, 0, 1, 0))
      (G'.stabOp k S p (p.succAbove c) (1, 1, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 0, 1, 1))
      (G'.stabOp k S p (p.succAbove c) (1, 1, 1, 1))
      (mulVar k (Equiv.Perm (Fin (n + 1))) p)
      (mulVar k (Equiv.Perm (Fin (n + 1))) (G'.O.symm (G'.X p)))
      (mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove c)) :=
  { G'.stabRelations hS (Fin.succAbove_ne p c).symm,
    stabShape_of_forall (fun _ hz => hB.stabOp_mem_pointSubmodule_of_mem S (by decide) hz)
      (fun _ hz => hB.stabOp_mem_pointComplement_of_mem S (by decide) hz)
      (fun a ha z => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          exact hB.stabOp_mem_pointComplement S (by decide) z)
      (fun a ha z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          exact hB.stabOp_eq_zero_of_mem_pointSubmodule S (by decide) hz) with
    e_Q := pointProj_mul_eq_zero (hB.stabOp_mem_pointComplement S (by decide))
    Q_e := mul_pointProj_eq_self fun _ hz =>
      hB.stabOp_eq_zero_of_mem_pointComplement S (by decide) hz
    e_Oo := pointProj_mul_eq_zero (hB.stabOp_mem_pointComplement S (by decide))
    Oo_e := mul_pointProj_eq_self fun _ hz =>
      hB.stabOp_eq_zero_of_mem_pointComplement S (by decide) hz
    e_P := pointProj_mul_eq_self (hB.stabOp_mem_pointSubmodule S (by decide))
    P_e := mul_pointProj_eq_zero fun _ hz =>
      hB.stabOp_eq_zero_of_mem_pointSubmodule S (by decide) hz
    e_Xq := pointProj_mul_eq_self (hB.stabOp_mem_pointSubmodule S (by decide))
    Xq_e := mul_pointProj_eq_zero fun _ hz =>
      hB.stabOp_eq_zero_of_mem_pointSubmodule S (by decide) hz }

/-- **The second pattern.**  At a block of the second pattern, for signs that can serve, the ten
counts of empty rectangles by the cells of the block, the projection to the generators through
the centre of the block and the three variables satisfy `Grid.StabBlockTwo`. -/
theorem BlockTwo.stabBlockTwo (hB : G'.BlockTwo p c j) (hS : IsSignFunction k S) :
    StabBlockTwo (R := Module.End k ((Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ)) →₀ k))
      (pointProj k c.succ j.succ) (G'.stabOp k S p (p.succAbove c) (0, 0, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (1, 0, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 1, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 0, 1, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 0, 0, 1))
      (G'.stabOp k S p (p.succAbove c) (0, 1, 0, 1))
      (G'.stabOp k S p (p.succAbove c) (1, 0, 1, 0))
      (G'.stabOp k S p (p.succAbove c) (1, 1, 0, 0))
      (G'.stabOp k S p (p.succAbove c) (0, 0, 1, 1))
      (G'.stabOp k S p (p.succAbove c) (1, 1, 1, 1))
      (mulVar k (Equiv.Perm (Fin (n + 1))) p)
      (mulVar k (Equiv.Perm (Fin (n + 1))) (G'.O.symm (G'.X p)))
      (mulVar k (Equiv.Perm (Fin (n + 1))) (p.succAbove c)) :=
  { G'.stabRelations hS (Fin.succAbove_ne p c).symm,
    stabShape_of_forall (fun _ hz => hB.stabOp_mem_pointSubmodule_of_mem S (by decide) hz)
      (fun _ hz => hB.stabOp_mem_pointComplement_of_mem S (by decide) hz)
      (fun a ha z => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          exact hB.stabOp_mem_pointComplement S (by decide) z)
      (fun a ha z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;>
          exact hB.stabOp_eq_zero_of_mem_pointSubmodule S (by decide) hz) with
    e_Q := pointProj_mul_eq_self (hB.stabOp_mem_pointSubmodule S (by decide))
    Q_e := mul_pointProj_eq_zero fun _ hz =>
      hB.stabOp_eq_zero_of_mem_pointSubmodule S (by decide) hz
    e_Oo := pointProj_mul_eq_self (hB.stabOp_mem_pointSubmodule S (by decide))
    Oo_e := mul_pointProj_eq_zero fun _ hz =>
      hB.stabOp_eq_zero_of_mem_pointSubmodule S (by decide) hz
    e_P := pointProj_mul_eq_zero (hB.stabOp_mem_pointComplement S (by decide))
    P_e := mul_pointProj_eq_self fun _ hz =>
      hB.stabOp_eq_zero_of_mem_pointComplement S (by decide) hz
    e_Xq := pointProj_mul_eq_zero (hB.stabOp_mem_pointComplement S (by decide))
    Xq_e := mul_pointProj_eq_self fun _ hz =>
      hB.stabOp_eq_zero_of_mem_pointComplement S (by decide) hz }

end Patterns

end Diagram

end Grid
