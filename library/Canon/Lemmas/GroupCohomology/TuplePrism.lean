/-
Functions on tuples: the coboundary, the cone identity and the prism identity, and the function
on tuples of a group cochain.
-/
import Canon.GroupCohomology.Cocycle
import Canon.Lemmas.GroupCohomology.Cocycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The prism identity for functions on tuples

The invariance of the pull-back of a group cocycle along a classifying map rests on a
combinatorial identity, which is proved here for functions on tuples of elements of an arbitrary
type `α`, the homogeneous cochains.  The coboundary of a function `F` on `(n + 1)`-tuples is the
function on `(n + 2)`-tuples whose value is the alternating sum of the values of `F` on the
tuple with one entry left out.

## Main definitions

* `groupCohomology.tupleCoboundary F`: the coboundary of a function on tuples.
* `groupCohomology.prismTuple x y i`: the tuple `(x₀, …, x_i, y_i, …, y_{n-1})`.
* `groupCohomology.tuplePrism F x y`: the prism of `F` between two `n`-tuples `x` and `y`, the
  alternating sum of the values of `F` on the tuples `(x₀, …, x_i, y_i, …, y_{n-1})`.
* `groupCohomology.homogeneous ω`: the function on `(n + 1)`-tuples of elements of a group given
  by a group cochain `ω` of degree `n`.

## Main results

* `groupCohomology.tupleCoboundary_cons_add`: the cone identity.
* `groupCohomology.tupleCoboundary_tupleCoboundary`: the coboundary of a coboundary vanishes.
* `groupCohomology.tuplePrism_tupleCoboundary_add_sum`: the prism identity.
* `groupCohomology.tupleCoboundary_homogeneous`: the coboundary of tuples, on the function of a
  group cochain, is the function of its coboundary for constant coefficients.
* `groupCohomology.isMulCocycleOf_mulCoboundaryOf_one`: a coboundary is a cocycle.
-/

namespace groupCohomology

section Tuples

variable {α : Type*} {A : Type*} [AddCommGroup A]

/-- The coboundary of a function `F` on `(n + 1)`-tuples: on an `(n + 2)`-tuple `z` it is the
alternating sum `∑ j, (-1) ^ j • F (z₀, …, ẑ_j, …, z_{n+1})` of the values of `F` on `z` with
one entry left out. -/
def tupleCoboundary {n : ℕ} (F : (Fin (n + 1) → α) → A) (z : Fin (n + 2) → α) : A :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • F (z ∘ j.succAbove)

/-- Leaving out an entry other than the first from a tuple with a first entry put in front. -/
theorem cons_comp_succ_succAbove {n : ℕ} (p : α) (z : Fin (n + 1) → α) (j : Fin (n + 1)) :
    (Fin.cons p z : Fin (n + 2) → α) ∘ j.succ.succAbove = Fin.cons p (z ∘ j.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

/-- The coboundary of a function on tuples, with the term of the first entry split off. -/
theorem tupleCoboundary_eq_sub {n : ℕ} (F : (Fin (n + 1) → α) → A) (z : Fin (n + 2) → α) :
    tupleCoboundary F z =
      F (Fin.tail z) - ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • F (z ∘ j.succ.succAbove) := by
  rw [tupleCoboundary, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
    mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  rfl

/-- **The cone identity.**  For a function `F` on `(n + 2)`-tuples and an element `p`, the
coboundary of `z ↦ F (p, z)` and the coboundary of `F` at `(p, z)` add up to `F z`. -/
theorem tupleCoboundary_cons_add {n : ℕ} (F : (Fin (n + 2) → α) → A) (p : α)
    (z : Fin (n + 2) → α) :
    tupleCoboundary (fun w => F (Fin.cons p w)) z + tupleCoboundary F (Fin.cons p z) = F z := by
  rw [tupleCoboundary_eq_sub F, Fin.tail_cons, tupleCoboundary]
  simp only [cons_comp_succ_succAbove]
  abel

/-- The coboundary of a function on `1`-tuples: the difference of its values at the two
entries. -/
theorem tupleCoboundary_zero (F : (Fin 1 → α) → A) (z : Fin 2 → α) :
    tupleCoboundary F z = F (fun _ => z 1) - F (fun _ => z 0) := by
  rw [tupleCoboundary_eq_sub, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 2
  · funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  · funext i
    rw [Fin.fin_one_eq_zero i]
    rfl

/-- The `i`-th tuple of the prism between two `n`-tuples `x` and `y`: the `(n + 1)`-tuple
`(x₀, …, x_i, y_i, …, y_{n-1})`, whose entries of index at most `i` are those of `x` and whose
entries of index `k > i` are the entries of index `k - 1` of `y`. -/
def prismTuple {n : ℕ} (x y : Fin n → α) (i : Fin n) (k : Fin (n + 1)) : α :=
  if k ≤ i.castSucc then x (i.predAbove k) else y (i.predAbove k)

/-- The first tuple of the prism between `x` and `y` is `(x₀, y₀, …, y_n)`. -/
theorem prismTuple_zero {n : ℕ} (x y : Fin (n + 1) → α) :
    prismTuple x y 0 = Fin.cons (x 0) y := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [prismTuple]
  · simp [prismTuple, Fin.succ_ne_zero]

/-- The later tuples of the prism between `x` and `y` are the tuples of the prism between the
tails of `x` and `y` with the first entry of `x` put in front. -/
theorem prismTuple_succ {n : ℕ} (x y : Fin (n + 1) → α) (i : Fin n) :
    prismTuple x y i.succ = Fin.cons (x 0) (prismTuple (Fin.tail x) (Fin.tail y) i) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [prismTuple]
  · simp [prismTuple, Fin.tail, Fin.succ_predAbove_succ]

/-- The tuples of the prism are natural in the entries. -/
theorem prismTuple_comp {β : Type*} (φ : α → β) {n : ℕ} (x y : Fin n → α) (i : Fin n) :
    prismTuple (φ ∘ x) (φ ∘ y) i = φ ∘ prismTuple x y i := by
  funext k
  simp only [prismTuple, Function.comp_apply]
  split_ifs <;> rfl

/-- The prism of a function `F` on `(n + 1)`-tuples between two `n`-tuples `x` and `y`: the
alternating sum `∑ i < n, (-1) ^ i • F (x₀, …, x_i, y_i, …, y_{n-1})` of the values of `F` on
the tuples of the prism between `x` and `y`. -/
def tuplePrism {n : ℕ} (F : (Fin (n + 1) → α) → A) (x y : Fin n → α) : A :=
  ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • F (prismTuple x y i)

/-- The prism between tuples of length `0` vanishes. -/
@[simp]
theorem tuplePrism_zero (F : (Fin 1 → α) → A) (x y : Fin 0 → α) : tuplePrism F x y = 0 :=
  rfl

/-- The recursion of the prism: the prism between `(p, x)` and `(q, y)` is
`F (p, q, y)` minus the prism of `F (p, ·)` between `x` and `y`. -/
theorem tuplePrism_succ {n : ℕ} (F : (Fin (n + 2) → α) → A) (x y : Fin (n + 1) → α) :
    tuplePrism F x y =
      F (Fin.cons (x 0) y) -
        tuplePrism (fun z => F (Fin.cons (x 0) z)) (Fin.tail x) (Fin.tail y) := by
  rw [tuplePrism, Fin.sum_univ_succ, prismTuple_zero, tuplePrism]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_smul, Finset.sum_neg_distrib, prismTuple_succ]
  rw [sub_eq_add_neg]

/-- The prism is additive in the function: the prism of a difference. -/
theorem tuplePrism_sub {n : ℕ} (F F' : (Fin (n + 1) → α) → A) (x y : Fin n → α) :
    tuplePrism (fun z => F z - F' z) x y = tuplePrism F x y - tuplePrism F' x y := by
  simp only [tuplePrism, smul_sub, Finset.sum_sub_distrib]

/-- The prism of the zero function vanishes. -/
theorem tuplePrism_zero_fun {n : ℕ} (x y : Fin n → α) :
    tuplePrism (fun _ : Fin (n + 1) → α => (0 : A)) x y = 0 := by
  simp only [tuplePrism, smul_zero, Finset.sum_const_zero]

/-- The prism is natural in the entries: if `F (φ ∘ z) = F' z` for all tuples `z`, the prism of
`F` between `φ ∘ x` and `φ ∘ y` is the prism of `F'` between `x` and `y`. -/
theorem tuplePrism_comp {β : Type*} (φ : α → β) {n : ℕ} {F : (Fin (n + 1) → β) → A}
    {F' : (Fin (n + 1) → α) → A} (h : ∀ z, F (φ ∘ z) = F' z) (x y : Fin n → α) :
    tuplePrism F (φ ∘ x) (φ ∘ y) = tuplePrism F' x y := by
  simp only [tuplePrism, prismTuple_comp, h]

/-- **The prism identity.**  For a function `F` on `(n + 1)`-tuples and two `(n + 1)`-tuples `x`
and `y`, the prism of the coboundary of `F` between `x` and `y`, and the alternating sum of the
prisms of `F` between `x` and `y` with one entry left out, add up to `F y - F x`. -/
theorem tuplePrism_tupleCoboundary_add_sum : ∀ (n : ℕ) (F : (Fin (n + 1) → α) → A)
    (x y : Fin (n + 1) → α),
    tuplePrism (tupleCoboundary F) x y +
        ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
          tuplePrism F (x ∘ k.succAbove) (y ∘ k.succAbove) =
      F y - F x
  | 0, F, x, y => by
    have h1 : (fun _ : Fin 1 => (Fin.cons (x 0) y : Fin 2 → α) 1) = y := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    have h0 : (fun _ : Fin 1 => (Fin.cons (x 0) y : Fin 2 → α) 0) = x := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      rfl
    rw [tuplePrism_succ, tuplePrism_zero, sub_zero, Fin.sum_univ_one, tuplePrism_zero, smul_zero,
      add_zero, tupleCoboundary_zero, h1, h0]
  | n + 1, F, x, y => by
    have cone : ∀ w : Fin (n + 2) → α, tupleCoboundary F (Fin.cons (x 0) w) =
        F w - tupleCoboundary (fun v => F (Fin.cons (x 0) v)) w := fun w =>
      eq_sub_of_add_eq' (tupleCoboundary_cons_add F (x 0) w)
    have ih := tuplePrism_tupleCoboundary_add_sum n (fun v => F (Fin.cons (x 0) v))
      (Fin.tail x) (Fin.tail y)
    have e1 : tuplePrism (fun z => tupleCoboundary F (Fin.cons (x 0) z)) (Fin.tail x)
        (Fin.tail y) =
        tuplePrism F (Fin.tail x) (Fin.tail y) -
          tuplePrism (tupleCoboundary fun v => F (Fin.cons (x 0) v)) (Fin.tail x)
            (Fin.tail y) := by
      rw [← tuplePrism_sub]
      exact congrArg (fun F' => tuplePrism F' (Fin.tail x) (Fin.tail y)) (funext cone)
    have e2 : ∀ k : Fin (n + 1), tuplePrism F (x ∘ k.succ.succAbove)
        (y ∘ k.succ.succAbove) =
        F (Fin.cons (x 0) (y ∘ k.succ.succAbove)) -
          tuplePrism (fun v => F (Fin.cons (x 0) v)) (Fin.tail x ∘ k.succAbove)
            (Fin.tail y ∘ k.succAbove) := by
      intro k
      rw [tuplePrism_succ]
      have hx0 : (x ∘ k.succ.succAbove) 0 = x 0 := by
        simp
      have hx : Fin.tail (x ∘ k.succ.succAbove) = Fin.tail x ∘ k.succAbove := by
        funext i
        simp [Fin.tail, Fin.succ_succAbove_succ]
      have hy : Fin.tail (y ∘ k.succ.succAbove) = Fin.tail y ∘ k.succAbove := by
        funext i
        simp [Fin.tail, Fin.succ_succAbove_succ]
      rw [hx0, hx, hy]
    have e3 : tupleCoboundary (fun v => F (Fin.cons (x 0) v)) y =
        F (Fin.cons (x 0) (Fin.tail y)) -
          ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • F (Fin.cons (x 0) (y ∘ k.succ.succAbove)) :=
      tupleCoboundary_eq_sub _ y
    have e4 : F (Fin.cons (x 0) (Fin.tail x)) = F x := by rw [Fin.cons_self_tail]
    have e5 : ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) •
          tuplePrism F (x ∘ k.succAbove) (y ∘ k.succAbove) =
        tuplePrism F (Fin.tail x) (Fin.tail y) -
          (∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • F (Fin.cons (x 0) (y ∘ k.succ.succAbove)) -
            ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) •
              tuplePrism (fun v => F (Fin.cons (x 0) v)) (Fin.tail x ∘ k.succAbove)
                (Fin.tail y ∘ k.succAbove)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.val_succ, pow_succ,
        mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, e2, smul_sub,
        Finset.sum_sub_distrib]
      have hx' : x ∘ Fin.succ = Fin.tail x := rfl
      have hy' : y ∘ Fin.succ = Fin.tail y := rfl
      rw [hx', hy']
      abel
    rw [tuplePrism_succ, cone y, e1, e3, e5, ← e4]
    linear_combination (norm := abel) ih

/-- The coboundary of the coboundary of a function on tuples vanishes. -/
theorem tupleCoboundary_tupleCoboundary : ∀ (n : ℕ) (F : (Fin (n + 1) → α) → A)
    (z : Fin (n + 3) → α), tupleCoboundary (tupleCoboundary F) z = 0
  | 0, F, z => by
    rw [tupleCoboundary, Fin.sum_univ_three]
    simp only [tupleCoboundary_zero, Function.comp_apply]
    have h00 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
    have h01 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
    have h10 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
    have h11 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
    have h20 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
    have h21 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
    rw [h00, h01, h10, h11, h20, h21]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
      even_two, Even.neg_pow, one_pow]
    abel
  | n + 1, F, z => by
    have hz : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    have cone := tupleCoboundary_cons_add (tupleCoboundary F) (z 0) (Fin.tail z)
    have h1 : tupleCoboundary (fun w => tupleCoboundary F (Fin.cons (z 0) w)) (Fin.tail z) =
        tupleCoboundary F (Fin.tail z) -
          tupleCoboundary (tupleCoboundary fun v => F (Fin.cons (z 0) v)) (Fin.tail z) := by
      have h2 : (fun w => tupleCoboundary F (Fin.cons (z 0) w)) =
          fun w => F w - tupleCoboundary (fun v => F (Fin.cons (z 0) v)) w :=
        funext fun w => eq_sub_of_add_eq' (tupleCoboundary_cons_add F (z 0) w)
      rw [h2]
      simp only [tupleCoboundary, smul_sub, Finset.sum_sub_distrib]
    rw [h1, tupleCoboundary_tupleCoboundary n (fun v => F (Fin.cons (z 0) v)), sub_zero] at cone
    rw [hz]
    exact add_eq_left.mp cone

end Tuples

section Group

variable {G : Type*} [Group G] {M : Type*}

/-- The function on `(n + 1)`-tuples of a group cochain `ω` of degree `n`, with values written
additively: the tuple `a` goes to `ω (a₀⁻¹ a₁, a₁⁻¹ a₂, …, a_{n-1}⁻¹ a_n)`.  It does not change
when all the entries are multiplied on the left by one element. -/
def homogeneous {n : ℕ} (ω : (Fin n → G) → M) (a : Fin (n + 1) → G) : Additive M :=
  Additive.ofMul (ω fun i => (a i.castSucc)⁻¹ * a i.succ)

/-- The function of a cochain does not change under left translation of the entries. -/
theorem homogeneous_mul_left {n : ℕ} (ω : (Fin n → G) → M) (c : G) (a : Fin (n + 1) → G) :
    homogeneous ω ((c * ·) ∘ a) = homogeneous ω a := by
  unfold homogeneous
  congr 2
  funext i
  simp only [Function.comp_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The function of a cochain at the tuple of the partial products of `g` is the value of the
cochain at `g`. -/
theorem homogeneous_partialProd {n : ℕ} (ω : (Fin n → G) → M) (g : Fin n → G) :
    homogeneous ω (Fin.partialProd g) = Additive.ofMul (ω g) := by
  unfold homogeneous
  congr 2
  funext i
  exact Fin.partialProd_right_inv g i

/-- Leaving out the first entry of a tuple: the quotients of consecutive entries lose their
first member. -/
theorem homogeneous_tail {n : ℕ} (ψ : (Fin n → G) → M) (a : Fin (n + 2) → G) :
    homogeneous ψ (Fin.tail a) =
      Additive.ofMul (ψ fun i => (a i.succ.castSucc)⁻¹ * a i.succ.succ) :=
  rfl

/-- Leaving out the entry of index `j + 1` of a tuple multiplies together the quotients of
consecutive entries of indices `j` and `j + 1`. -/
theorem homogeneous_comp_succ_succAbove {n : ℕ} (ψ : (Fin n → G) → M) (a : Fin (n + 2) → G)
    (j : Fin (n + 1)) :
    homogeneous ψ (a ∘ j.succ.succAbove) =
      Additive.ofMul (ψ (Fin.contractNth j (· * ·) fun i => (a i.castSucc)⁻¹ * a i.succ)) := by
  unfold homogeneous
  congr 2
  funext i
  simp only [Function.comp_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h,
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega), Fin.succ_castSucc]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h,
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega),
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega), Fin.succ_castSucc,
      mul_assoc, mul_inv_cancel_left]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h,
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega),
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega), Fin.succ_castSucc]

variable [CommGroup M]

/-- The coboundary of tuples, on the function of a group cochain `ψ`, is the function of the
coboundary of `ψ` for constant coefficients. -/
theorem tupleCoboundary_homogeneous {n : ℕ} (ψ : (Fin n → G) → M) (a : Fin (n + 2) → G) :
    tupleCoboundary (homogeneous ψ) a =
      homogeneous (mulCoboundaryOf (1 : G →* MulAut M) ψ) a := by
  rw [tupleCoboundary_eq_sub, homogeneous_tail]
  simp only [homogeneous_comp_succ_succAbove]
  unfold homogeneous
  rw [ofMul_mulCoboundaryOf_one, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, mul_neg, mul_one, neg_smul]

/-- For a cocycle with constant coefficients, the coboundary of tuples of its function
vanishes. -/
theorem IsMulCocycleOf.tupleCoboundary_homogeneous {n : ℕ} {ω : (Fin n → G) → M}
    (hω : IsMulCocycleOf (1 : G →* MulAut M) ω) (a : Fin (n + 2) → G) :
    tupleCoboundary (homogeneous ω) a = 0 := by
  rw [groupCohomology.tupleCoboundary_homogeneous]
  unfold homogeneous
  rw [hω]
  rfl

/-- For constant coefficients the coboundary of a coboundary is trivial: a coboundary is a
cocycle. -/
theorem isMulCocycleOf_mulCoboundaryOf_one {n : ℕ} (ψ : (Fin n → G) → M) :
    IsMulCocycleOf (1 : G →* MulAut M) (mulCoboundaryOf (1 : G →* MulAut M) ψ) := by
  intro g
  have h := tupleCoboundary_tupleCoboundary n (homogeneous ψ) (Fin.partialProd g)
  have h2 : tupleCoboundary (homogeneous ψ) =
      homogeneous (mulCoboundaryOf (1 : G →* MulAut M) ψ) :=
    funext fun a => tupleCoboundary_homogeneous ψ a
  rw [h2, tupleCoboundary_homogeneous, homogeneous_partialProd] at h
  exact h

/-- For constant coefficients every cochain of degree `0` is a cocycle. -/
theorem isMulCocycleOf_one_degree_zero (ω : (Fin 0 → G) → M) :
    IsMulCocycleOf (1 : G →* MulAut M) ω := by
  intro g
  rw [mulCoboundaryOf_one_apply, Fin.prod_univ_one]
  have h : (fun i : Fin 0 => g i.succ) = Fin.contractNth 0 (· * ·) g := funext fun i => i.elim0
  rw [h]
  simp

/-- For constant coefficients the cocycles of degree `1` are the homomorphisms. -/
theorem isMulCocycleOf_one_degree_one_iff (f : G → M) :
    IsMulCocycleOf (1 : G →* MulAut M) (fun g : Fin 1 → G => f (g 0)) ↔
      ∀ a b : G, f (a * b) = f a * f b := by
  have key : ∀ g : Fin 2 → G,
      mulCoboundaryOf (1 : G →* MulAut M) (fun g : Fin 1 → G => f (g 0)) g =
        f (g 1) * (f (g 0 * g 1))⁻¹ * f (g 0) := by
    intro g
    rw [mulCoboundaryOf_one_apply, Fin.prod_univ_two]
    simp [Fin.contractNth, mul_assoc]
  have key' : ∀ x y z : M, x * z⁻¹ * y = 1 ↔ z = y * x := by
    intro x y z
    rw [mul_comm x, mul_assoc, inv_mul_eq_one, mul_comm x]
  constructor
  · intro h a b
    have h1 := h ![a, b]
    rw [key, key'] at h1
    exact h1
  · intro h g
    rw [key, key']
    exact h _ _

end Group

end groupCohomology
