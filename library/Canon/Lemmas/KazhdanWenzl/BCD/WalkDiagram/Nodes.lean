/-
The nodes of the generating function at a diagram.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Corners
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Residue
import Mathlib.Data.Finset.Sum

/-!
# The nodes of a diagram

The eigenvalues of the steps from a diagram are the regular contents of the boxes that can be
added and the conjugates of those of the boxes that can be removed. Indexed by the steps they are
a balanced family of nodes, and adding a box multiplies the ratio of numerator and denominator
by the factor of the recursion at its content.

## Main definitions

* `TubaWenzl.steps`, `TubaWenzl.Param.node`: the steps from a diagram and their eigenvalues.
* `TubaWenzl.Param.stepGain`: the gain of a step.

## Main results

* `TubaWenzl.Param.isBalanced_node`: the nodes are balanced.
* `TubaWenzl.Param.stepRel_addRow`, `TubaWenzl.Param.stepGain_addRow`: the effect of adding a
  box.
-/

namespace TubaWenzl

/-- The steps from a diagram: the rows that take a box and those that give one. -/
def steps (μ : YoungDiagram) : Finset (ℕ ⊕ ℕ) := (addRows μ).disjSum (remRows μ)

namespace Param

open Polynomial Finset

universe u

variable {k : Type u} [Field k] (P : Param k)

/-! ### The regular contents -/

/-- The content zero has the value zero. -/
theorem content_zero : P.content 0 = 0 := rfl

/-- The next content is the neighbour to the right. -/
theorem content_add_one (c : ℤ) : P.content (c + 1) = P.right (P.content c) := by
  rcases c with n | n
  · exact Function.iterate_succ_apply' P.right n 0
  · rcases n with _ | n
    · exact (P.right_below 0).symm
    · show (P.below)^[n + 1] 0 = P.right ((P.below)^[n + 1 + 1] 0)
      rw [Function.iterate_succ_apply' P.below (n + 1), P.right_below]

/-- The previous content is the neighbour below. -/
theorem content_sub_one (c : ℤ) : P.content (c - 1) = P.below (P.content c) := by
  conv_rhs => rw [← sub_add_cancel c 1, P.content_add_one, P.below_right]

/-- The scale of the content `c` is `q ^ (2 c)`. -/
theorem scale_content (c : ℤ) : P.scale (P.content c) = (P.q : k) ^ (2 * c) := by
  induction c using Int.induction_on with
  | zero => simp [content_zero, scale]
  | succ n ih =>
    rw [P.content_add_one, P.scale_right, ih, ← zpow_natCast (P.q : k) 2,
      ← zpow_add₀ P.q.ne_zero]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [P.content_sub_one, P.scale_below, ih, ← zpow_natCast (P.q : k) 2, ← zpow_neg,
      ← zpow_add₀ P.q.ne_zero]
    congr 1
    push_cast
    ring

/-- The scale of a content is nonzero. -/
theorem scale_content_ne_zero (c : ℤ) : P.scale (P.content c) ≠ 0 := by
  rw [P.scale_content]
  exact zpow_ne_zero _ P.q.ne_zero

/-- For `η = 0` the content `c` is `c q`. -/
theorem content_of_eta_eq_zero (h : P.eta = 0) (c : ℤ) : P.content c = c * (P.q : k) := by
  have hq := mul_inv_cancel₀ P.q.ne_zero
  have hh : (P.q : k) - (P.q : k)⁻¹ = 0 := h
  have hr : ∀ a, P.right a = P.q + a := fun a => by
    rw [right]; linear_combination (a * (P.q : k)) * hh + a * hq
  induction c using Int.induction_on with
  | zero => simp [content_zero]
  | succ n ih => rw [P.content_add_one, hr, ih]; push_cast; ring
  | pred n ih =>
    refine add_left_cancel (a := (P.q : k)) ?_
    rw [← hr, ← P.content_add_one, sub_add_cancel, ih]
    push_cast
    ring

/-- The numerator of a residue vanishes at a content only for two values of `scale`. -/
theorem num_mul_eta (a : k) :
    ((P.r : k) * P.loopDen a + P.scale a) * P.eta =
      ((P.r : k) * P.scale a + P.q) * (P.scale a - (P.q : k)⁻¹ * (P.r : k)⁻¹) := by
  have e := P.scale_sq a
  have hr := mul_inv_cancel₀ P.r.ne_zero
  have hq := mul_inv_cancel₀ P.q.ne_zero
  rw [show P.eta = (P.q : k) - (P.q : k)⁻¹ from rfl] at e ⊢
  linear_combination (-(P.r : k)) * e + (P.scale a * (P.q : k)⁻¹ - (P.r : k)⁻¹) * hr +
    (P.r : k)⁻¹ * hq

/-! ### The factor of the recursion -/

/-- The factor of the recursion is symmetric in its two arguments. -/
theorem factor_comm {a u : k} (ha : P.scale a ≠ 0) (hu : P.scale u ≠ 0) :
    P.factor a u = P.factor u a := by
  have e1 : a - P.conj u = -((P.conj a - u) * P.scale a) / P.scale u := by
    rw [P.conj_sub ha hu, neg_neg, mul_div_cancel_right₀ _ hu]
  have e2 : P.scale (P.conj u) = P.scale (P.conj a) * P.scale a / P.scale u := by
    rw [P.scale_conj ha, P.scale_conj hu, div_mul_cancel₀ _ ha]
  simp only [factor, mul_assoc, P.sub_right_mul_sub_below]
  rw [e1, e2]
  field_simp
  ring

/-! ### The nodes -/

/-- The eigenvalue of a step from a diagram. -/
def node (μ : YoungDiagram) : ℕ ⊕ ℕ → k :=
  Sum.elim (fun i => P.content (addContent μ i)) fun i => P.conj (P.content (remContent μ i))

/-- The gain of a step from a diagram. -/
noncomputable def stepGain (μ : YoungDiagram) (s : ℕ ⊕ ℕ) : k :=
  P.gain (steps μ) (P.node μ) s

variable {P} {μ : YoungDiagram} {i : ℕ}

/-- The added boxes among the steps are the rows where a box can be added. -/
theorem inl_mem_steps : Sum.inl i ∈ steps μ ↔ i ∈ addRows μ := inl_mem_disjSum

/-- The removed boxes among the steps are the rows where a box can be removed. -/
theorem inr_mem_steps : Sum.inr i ∈ steps μ ↔ i ∈ remRows μ := inr_mem_disjSum

/-- The scale of a node is nonzero. -/
theorem scale_node_ne_zero (s : ℕ ⊕ ℕ) : P.scale (P.node μ s) ≠ 0 := by
  rcases s with i | i
  · exact P.scale_content_ne_zero _
  · exact P.scale_conj_ne_zero (P.scale_content_ne_zero _)

/-- A product over the nodes splits into the boxes to add and those to remove. -/
theorem prod_node {M : Type*} [CommMonoid M] (f : k → M) :
    ∏ s ∈ steps μ, f (P.node μ s) = (∏ i ∈ addRows μ, f (P.content (addContent μ i))) *
      ∏ i ∈ remRows μ, f (P.conj (P.content (remContent μ i))) := by
  rw [steps, prod_disjSum]
  rfl

/-- A product of even powers is the power of twice the sum. -/
theorem prod_zpow_two_mul (a : k) (ha : a ≠ 0) (s : Finset ℕ) (f : ℕ → ℤ) :
    ∏ i ∈ s, a ^ (2 * f i) = a ^ (2 * ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, sum_insert hx, ih, ← zpow_add₀ ha, mul_add]

/-- A step has gain zero if its node is the conjugate of another one. -/
theorem stepGain_eq_zero_of_conj {s t : ℕ ⊕ ℕ} (ht : t ∈ steps μ)
    (hne : P.node μ t ≠ P.node μ s) (h : P.conj (P.node μ t) = P.node μ s) :
    P.stepGain μ s = 0 := by
  classical
  rw [stepGain, gain]
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_filter.2 ⟨ht, hne⟩) ?_)
  rw [h, sub_self, zero_div]

/-- A step with a node of its own has gain zero if the first factor vanishes there. -/
theorem stepGain_eq_zero_of_num {s : ℕ ⊕ ℕ} (hs : IsSimple (steps μ) (P.node μ) s)
    (h : (P.r : k) * P.loopDen (P.node μ s) + P.scale (P.node μ s) = 0) :
    P.stepGain μ s = 0 := by
  classical
  rw [stepGain, P.gain_of_simple hs, h, zero_div, zero_mul]

/-- The nodes of a diagram are balanced. -/
theorem isBalanced_node (μ : YoungDiagram) :
    P.IsBalanced (steps μ) (P.node μ) (remRows μ).card where
  scale_ne s _ := scale_node_ne_zero s
  card := by
    rw [steps, card_disjSum, card_addRows]
    omega
  prod_scale := by
    rw [prod_node fun x => P.scale x,
      prod_congr rfl fun i _ => P.scale_conj (P.scale_content_ne_zero (remContent μ i)),
      prod_div_distrib, prod_const]
    simp only [P.scale_content]
    rw [prod_zpow_two_mul _ P.q.ne_zero, prod_zpow_two_mul _ P.q.ne_zero, sum_addContent,
      mul_div_cancel₀ _ (zpow_ne_zero _ P.q.ne_zero)]
  sum hη := by
    rw [steps, sum_disjSum]
    simp only [node, Sum.elim_inl, Sum.elim_inr, conj, P.content_of_eta_eq_zero hη, hη, zero_mul,
      add_zero, div_one, neg_add, sum_add_distrib, sum_neg_distrib, ← sum_mul, ← Int.cast_sum,
      sum_addContent, sum_const, nsmul_eq_mul]
    ring

/-- The polynomial form of the effect of a new box on the nodes. -/
theorem stepRel_addRow (hi : i ∈ addRows μ) :
    P.StepRel (steps μ) (P.node μ) (steps (addRow μ i)) (P.node (addRow μ i))
      (P.content (addContent μ i)) := by
  rw [StepRel, prod_node fun y => Polynomial.X - C (P.conj y),
    prod_node fun y => Polynomial.X - C y, prod_node fun y => Polynomial.X - C (P.conj y),
    prod_node fun y => Polynomial.X - C y,
    ← P.conj_below (P.scale_content_ne_zero _), ← P.conj_right (P.scale_content_ne_zero _),
    ← P.content_add_one, ← P.content_sub_one]
  simp only [P.conj_conj (P.scale_content_ne_zero _)]
  have hF := prod_addRow (fun c => Polynomial.X - C (P.content c)) hi
  have hG := prod_addRow (fun c => Polynomial.X - C (P.conj (P.content c))) hi
  beta_reduce at hF hG
  generalize (∏ j ∈ addRows (addRow μ i),
    (Polynomial.X - C (P.content (addContent (addRow μ i) j)))) = a₁ at *
  generalize (∏ j ∈ addRows μ, (Polynomial.X - C (P.content (addContent μ j)))) = a₂ at *
  generalize (∏ j ∈ remRows μ, (Polynomial.X - C (P.content (remContent μ j)))) = a₃ at *
  generalize (∏ j ∈ remRows (addRow μ i),
    (Polynomial.X - C (P.content (remContent (addRow μ i) j)))) = a₄ at *
  generalize (∏ j ∈ addRows (addRow μ i),
    (Polynomial.X - C (P.conj (P.content (addContent (addRow μ i) j))))) = b₁ at *
  generalize (∏ j ∈ addRows μ,
    (Polynomial.X - C (P.conj (P.content (addContent μ j))))) = b₂ at *
  generalize (∏ j ∈ remRows μ,
    (Polynomial.X - C (P.conj (P.content (remContent μ j))))) = b₃ at *
  generalize (∏ j ∈ remRows (addRow μ i),
    (Polynomial.X - C (P.conj (P.content (remContent (addRow μ i) j))))) = b₄ at *
  linear_combination
    (a₂ * a₄ * ((Polynomial.X - C (P.content (addContent μ i + 1))) *
      (Polynomial.X - C (P.content (addContent μ i - 1))))) * hG -
    (b₂ * b₄ * ((Polynomial.X - C (P.conj (P.content (addContent μ i + 1)))) *
      (Polynomial.X - C (P.conj (P.content (addContent μ i - 1)))))) * hF

/-- The effect of a new box on the ratio of numerator and denominator. -/
theorem ratio_addRow (hi : i ∈ addRows μ) {u : k} (hu : ∀ s ∈ steps μ, u ≠ P.node μ s)
    (hu' : ∀ s ∈ steps (addRow μ i), u ≠ P.node (addRow μ i) s)
    (h1 : u ≠ P.conj (P.content (addContent μ i)))
    (h2 : u ≠ P.right (P.content (addContent μ i)))
    (h3 : u ≠ P.below (P.content (addContent μ i))) :
    P.ratio (steps (addRow μ i)) (P.node (addRow μ i)) u =
      P.ratio (steps μ) (P.node μ) u * P.factor (P.content (addContent μ i)) u := by
  have h := congrArg (eval u) (stepRel_addRow (P := P) hi)
  simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_pow] at h
  rw [ratio, ratio, factor, prod_div_distrib, prod_div_distrib, div_mul_div_comm,
    div_eq_div_iff]
  · linear_combination h
  · exact prod_ne_zero_iff.2 fun x hx => sub_ne_zero.2 (hu' x hx)
  · exact mul_ne_zero (prod_ne_zero_iff.2 fun x hx => sub_ne_zero.2 (hu x hx))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h1)) (sub_ne_zero.2 h2))
        (sub_ne_zero.2 h3))

/-- The effect of a new box on the gain of a step with the same node at both diagrams. -/
theorem stepGain_addRow (hi : i ∈ addRows μ) {s s' : ℕ ⊕ ℕ} (hs : s ∈ steps μ)
    (hs' : s' ∈ steps (addRow μ i)) (he : P.node (addRow μ i) s' = P.node μ s)
    (hμ : ∀ j ∈ steps μ, P.node μ j = P.node μ s → j = s ∨
      ∀ l ∈ steps μ, P.node μ l = P.node μ s → l = s ∨ l = j)
    (hν : ∀ j ∈ steps (addRow μ i), P.node (addRow μ i) j = P.node (addRow μ i) s' → j = s' ∨
      ∀ l ∈ steps (addRow μ i), P.node (addRow μ i) l = P.node (addRow μ i) s' → l = s' ∨ l = j)
    (hiff : IsSimple (steps (addRow μ i)) (P.node (addRow μ i)) s' ↔
      IsSimple (steps μ) (P.node μ) s)
    (h1 : P.node μ s ≠ P.conj (P.content (addContent μ i)))
    (h2 : P.node μ s ≠ P.right (P.content (addContent μ i)))
    (h3 : P.node μ s ≠ P.below (P.content (addContent μ i))) :
    P.stepGain (addRow μ i) s' =
      P.stepGain μ s * P.factor (P.content (addContent μ i)) (P.node μ s) := by
  classical
  set x := P.node μ s with hx
  set a := P.content (addContent μ i) with ha
  have hsx : P.scale x ≠ 0 := scale_node_ne_zero s
  set ν := addRow μ i with hν'
  let f : (τ : YoungDiagram) → Finset (ℕ ⊕ ℕ) := fun τ =>
    (steps τ).filter fun l => P.node τ l ≠ x
  -- the products over the other nodes
  have h' : (∏ l ∈ f ν, (Polynomial.X - C (P.conj (P.node ν l)))) *
        (∏ l ∈ f μ, (Polynomial.X - C (P.node μ l))) *
        ((Polynomial.X - C (P.conj a)) ^ 2 * (Polynomial.X - C (P.right a)) *
          (Polynomial.X - C (P.below a))) =
      (∏ l ∈ f ν, (Polynomial.X - C (P.node ν l))) *
        (∏ l ∈ f μ, (Polynomial.X - C (P.conj (P.node μ l)))) *
        ((Polynomial.X - C a) ^ 2 * (Polynomial.X - C (P.right (P.conj a))) *
          (Polynomial.X - C (P.below (P.conj a)))) := by
    have split : ∀ (τ : YoungDiagram) (g : k → k[X]), ∏ l ∈ steps τ, g (P.node τ l) =
        g x ^ ((steps τ).filter fun l => ¬P.node τ l ≠ x).card * ∏ l ∈ f τ, g (P.node τ l) :=
      fun τ g => by
        rw [← prod_filter_mul_prod_filter_not (steps τ) (fun l => P.node τ l ≠ x), mul_comm,
          ← prod_const]
        congr 1
        exact prod_congr rfl fun l hl => by rw [not_not.1 (mem_filter.1 hl).2]
    have hc : ((steps ν).filter fun l => ¬P.node ν l ≠ x).card =
        ((steps μ).filter fun l => ¬P.node μ l ≠ x).card := by
      have key : ∀ (τ : YoungDiagram) (l : ℕ ⊕ ℕ), l ∈ steps τ → P.node τ l = x →
          (∀ j ∈ steps τ, P.node τ j = P.node τ l → j = l ∨
            ∀ n ∈ steps τ, P.node τ n = P.node τ l → n = l ∨ n = j) →
          ((steps τ).filter fun m => ¬P.node τ m ≠ x).card =
            if IsSimple (steps τ) (P.node τ) l then 1 else 2 := fun τ l hl e htwo => by
        split_ifs with hsi
        · rw [card_eq_one]
          refine ⟨l, Finset.ext fun m => ?_⟩
          simp only [mem_filter, not_not, mem_singleton]
          exact ⟨fun hm => hsi m hm.1 (hm.2.trans e.symm), by rintro rfl; exact ⟨hl, e⟩⟩
        · simp only [IsSimple, not_forall, exists_prop] at hsi
          obtain ⟨m, hm, hvm, hml⟩ := hsi
          have honly := (htwo m hm hvm).resolve_left hml
          rw [card_eq_two]
          refine ⟨l, m, Ne.symm hml, Finset.ext fun n => ?_⟩
          simp only [mem_filter, not_not, mem_insert, mem_singleton]
          refine ⟨fun hn => honly n hn.1 (hn.2.trans e.symm), ?_⟩
          rintro (rfl | rfl)
          exacts [⟨hl, e⟩, ⟨hm, hvm.trans e⟩]
      rw [key ν s' hs' he hν, key μ s hs rfl hμ]
      simp only [hiff]
    have h := stepRel_addRow (P := P) hi
    rw [StepRel, split ν fun y => Polynomial.X - C (P.conj y),
      split ν fun y => Polynomial.X - C y, split μ fun y => Polynomial.X - C (P.conj y),
      split μ fun y => Polynomial.X - C y, hc] at h
    refine mul_left_cancel₀
      (a := (Polynomial.X - C x) ^ ((steps μ).filter fun l => ¬P.node μ l ≠ x).card *
        (Polynomial.X - C (P.conj x)) ^ ((steps μ).filter fun l => ¬P.node μ l ≠ x).card)
      (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))) ?_
    linear_combination h
  have he' := congrArg (eval x) h'
  simp only [eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_pow] at he'
  have hfac : (∏ l ∈ f ν, (x - P.conj (P.node ν l)) / (x - P.node ν l)) =
      (∏ l ∈ f μ, (x - P.conj (P.node μ l)) / (x - P.node μ l)) * P.factor a x := by
    rw [prod_div_distrib, prod_div_distrib, factor, div_mul_div_comm, div_eq_div_iff]
    · linear_combination he'
    · exact prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 (mem_filter.1 hl).2.symm
    · exact mul_ne_zero (prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 (mem_filter.1 hl).2.symm)
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h1)) (sub_ne_zero.2 h2))
          (sub_ne_zero.2 h3))
  by_cases hsi : IsSimple (steps μ) (P.node μ) s
  · rw [stepGain, stepGain, P.gain_of_simple hsi, P.gain_of_simple (hiff.2 hsi),
      ← hsi.filter_eq, ← (hiff.2 hsi).filter_eq, he, ← hx, mul_assoc _ _ (P.factor a x)]
    exact congrArg _ hfac
  · rw [stepGain, stepGain, P.gain_of_not_simple hsi,
      P.gain_of_not_simple fun e => hsi (hiff.1 e), he, ← hx, mul_assoc _ _ (P.factor a x)]
    exact congrArg _ hfac

end Param

end TubaWenzl
