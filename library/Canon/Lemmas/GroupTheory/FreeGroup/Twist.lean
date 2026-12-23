/-
Twisting the letters of a free group by powers of one of them.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group

/-!
# Twists by one letter

A function `f` on the letters and their inverses that vanishes at a letter `l` twists each letter
`x` into `l ^ (-f x⁻¹) * x * l ^ f x`.  This is an automorphism of the free group, the twist by
`-f` being its inverse; partial conjugations and the simplest Whitehead automorphisms have this
form.  A spelling whose neighbours agree about `f` keeps its length under the twist.

## Main definitions

* `FreeGroup.twist`: the automorphism.
* `FreeGroup.exponentSum`: the exponent sum of a letter.

## Main results

* `FreeGroup.twist_mk`: the image of a letter or inverse letter.
* `FreeGroup.exists_conj_prod_of_telescope`, `FreeGroup.norm_prod_le_sum`
-/

namespace FreeGroup

variable {α : Type*}

/-- The exponent of a letter or inverse letter. -/
def signOf (x : α × Bool) : ℤ := bif x.2 then 1 else -1

theorem mk_eq_of_zpow (x : α × Bool) : mk [x] = of x.1 ^ signOf x := by
  obtain ⟨i, _ | _⟩ := x
  · exact (zpow_neg_one (of i)).symm
  · exact (zpow_one (of i)).symm

theorem signOf_not (x : α × Bool) : signOf (x.1, !x.2) = -signOf x := by
  obtain ⟨i, _ | _⟩ := x <;> rfl

theorem signOf_eq (x : α × Bool) : signOf x = 1 ∨ signOf x = -1 := by
  obtain ⟨i, _ | _⟩ := x
  exacts [.inr rfl, .inl rfl]

section

variable [DecidableEq α]

/-- The exponent sum of the letter `i`. -/
def exponentSum (i : α) : FreeGroup α →* Multiplicative ℤ :=
  lift fun j => Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0)

theorem exponentSum_of (i j : α) :
    exponentSum i (of j) = Multiplicative.ofAdd (if j = i then (1 : ℤ) else 0) :=
  lift_apply_of ..

theorem exponentSum_mk (i : α) (x : α × Bool) :
    exponentSum i (mk [x]) = Multiplicative.ofAdd (if x.1 = i then signOf x else 0) := by
  rw [mk_eq_of_zpow, _root_.map_zpow, exponentSum_of, ← ofAdd_zsmul]
  split_ifs <;> simp

/-- Conjugate elements have the same exponent sums. -/
theorem exponentSum_eq_of_isConj {x y : FreeGroup α} (h : IsConj x y) (i : α) :
    exponentSum i x = exponentSum i y :=
  isConj_iff_eq.1 ((exponentSum i).map_isConj h)

end

/-- The endomorphism of a twist. -/
def twistHom (l : α) (f : α × Bool → ℤ) : FreeGroup α →* FreeGroup α :=
  lift fun i => of l ^ (-f (i, false)) * of i * of l ^ f (i, true)

variable {l : α} {f : α × Bool → ℤ}

theorem twistHom_of_self (hf : ∀ t, f (l, t) = 0) : twistHom l f (of l) = of l := by
  simp [twistHom, hf]

theorem twistHom_neg_twistHom (hf : ∀ t, f (l, t) = 0) (g : FreeGroup α) :
    twistHom l (-f) (twistHom l f g) = g := by
  have hl : twistHom l (-f) (of l) = of l := twistHom_of_self fun t => by simp [hf]
  refine DFunLike.congr_fun (ext_hom ((twistHom l (-f)).comp (twistHom l f)) (MonoidHom.id _)
    fun i => ?_) g
  show twistHom l (-f) (twistHom l f (of i)) = of i
  conv_lhs => arg 2; simp only [twistHom, lift_apply_of]
  rw [_root_.map_mul, _root_.map_mul, _root_.map_zpow, _root_.map_zpow, hl]
  simp only [twistHom, lift_apply_of, Pi.neg_apply]
  group

/-- The twist by a function vanishing at the letter `l`. -/
def twist (l : α) (f : α × Bool → ℤ) (hf : ∀ t, f (l, t) = 0) : FreeGroup α ≃* FreeGroup α where
  toFun := twistHom l f
  invFun := twistHom l (-f)
  left_inv := twistHom_neg_twistHom hf
  right_inv g := by
    simpa using twistHom_neg_twistHom (f := -f) (fun t => by simp [hf]) g
  map_mul' := _root_.map_mul _

theorem twist_of (hf : ∀ t, f (l, t) = 0) (i : α) :
    twist l f hf (of i) = of l ^ (-f (i, false)) * of i * of l ^ f (i, true) :=
  lift_apply_of ..

theorem twist_of_self (hf : ∀ t, f (l, t) = 0) : twist l f hf (of l) = of l :=
  twistHom_of_self hf

/-- The image of a letter or inverse letter under a twist. -/
theorem twist_mk (hf : ∀ t, f (l, t) = 0) (x : α × Bool) :
    twist l f hf (mk [x]) = of l ^ (-f (x.1, !x.2)) * mk [x] * of l ^ f x := by
  obtain ⟨i, _ | _⟩ := x
  · rw [show mk [(i, false)] = (of i)⁻¹ from rfl, _root_.map_inv, twist_of, Bool.not_false]
    group
  · exact twist_of hf i

/-- A twist with equal values at each letter and its inverse keeps the classes of the letters. -/
theorem isConj_twist_of (hf : ∀ t, f (l, t) = 0) {i : α} (h : f (i, false) = f (i, true)) :
    IsConj (twist l f hf (of i)) (of i) := by
  rw [twist_of, h]
  exact isConj_iff.2 ⟨of l ^ f (i, true), by group⟩

variable [DecidableEq α] in
/-- A twist does not change the exponent sums of the other letters. -/
theorem exponentSum_twist (hf : ∀ t, f (l, t) = 0) {i : α} (hi : i ≠ l) (g : FreeGroup α) :
    exponentSum i (twist l f hf g) = exponentSum i g := by
  refine DFunLike.congr_fun (ext_hom ((exponentSum i).comp (twist l f hf).toMonoidHom)
    (exponentSum i) fun j => ?_) g
  simp [twist_of, exponentSum_of, Ne.symm hi]

/-- Telescoping: factors moved across the letters leave a conjugate. -/
theorem exists_conj_prod_of_telescope {G : Type*} [Group G] (n : ℕ) (σ E q : ℕ → G)
    (hq : q n = q 0) (h : ∀ j < n, σ j = (q j)⁻¹ * E j * q (j + 1)) :
    IsConj ((List.range n).map σ).prod ((List.range n).map E).prod := by
  suffices ∀ m ≤ n, ((List.range m).map σ).prod = (q 0)⁻¹ * ((List.range m).map E).prod * q m from
    isConj_iff.2 ⟨q 0, by rw [this n le_rfl, hq]; group⟩
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
      ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      h m (by omega)]
    group

variable [DecidableEq α] in
/-- The length of a product is at most the sum of the lengths. -/
theorem norm_prod_le_sum (n : ℕ) (E : ℕ → FreeGroup α) :
    ((List.range n).map E).prod.norm ≤ ∑ j ∈ Finset.range n, (E j).norm := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, Finset.sum_range_succ]
    simpa using (norm_mul_le _ _).trans (Nat.add_le_add_right ih _)

end FreeGroup
