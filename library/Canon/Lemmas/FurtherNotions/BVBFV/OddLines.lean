/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.BVBFV.EvenLines
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# Formal functions on odd lines are an exterior algebra

On a graded space whose parts are finitely many lines of odd degree the formal functions are the
exterior algebra of the linear ones, with its product.

## Main results

* `FurtherNotions.OddLines.exists_linearEquiv`
-/

open BVBFV FurtherNotions.EvenLines

universe u

noncomputable section

namespace FurtherNotions.OddLines

variable {W : GradedSpace.{u}} (c : ∀ i, W.space i ≃ₗ[ℝ] ℝ) (hW : ∀ i, Odd (W.degree i))

/-! ### Linear functions -/

/-- The linear function with given coefficients in the coordinates. -/
def linear (v : W.Index → ℝ) : List W.Point → ℝ
  | [x] => v x.1 * c x.1 x.2
  | _ => 0

/-- A linear function is a formal function. -/
theorem linear_mem (v : W.Index → ℝ) : linear c v ∈ formalFunctionals W ℝ := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post i w w'
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
      simp [linear, mul_add]
  · intro pre post i a w
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
      simp [linear, mul_left_comm]
  · intro pre post x y
    rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> simp [linear]

/-- The derivative of a linear function is constant. -/
theorem insertion_linear (v : W.Index → ℝ) (x : W.Point) :
    insertion x (linear c v) = (v x.1 * c x.1 x.2) • one := by
  funext l
  rcases l with _ | ⟨y, l⟩ <;> simp [insertion, linear, one]

/-- Two coordinates of odd degree are exchanged with the sign `-1`. -/
theorem koszulSign_of_odd {a b : ℤ} (ha : Odd a) (hb : Odd b) : koszulSign ℝ a b = -1 := by
  simp [koszulSign, Int.negOnePow_odd _ (ha.mul hb)]

include hW

/-- On odd lines a twist of odd degree changes the sign of a linear function. -/
theorem twist_linear {a : ℤ} (ha : Odd a) (v : W.Index → ℝ) :
    twist a (linear c v) = -linear c v := by
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp [twist, linear]
  · simp [twist, linear, GradedSpace.listDegree, koszulSign_of_odd ha (hW _)]
  · simp [twist, linear]

/-- The derivative of a product with a linear function. -/
theorem mul_linear_cons (v : W.Index → ℝ) (g : List W.Point → ℝ) (x : W.Point)
    (l : List W.Point) : mul (linear c v) g (x :: l) =
      v x.1 * c x.1 x.2 * g l - mul (linear c v) (insertion x g) l := by
  rw [mul_cons, insertion_linear, BVBFV.smul_mul', one_mul', twist_linear c hW (hW _),
    ← neg_one_smul ℝ, BVBFV.smul_mul', sub_eq_add_neg]
  simp

/-- On odd lines the square of a linear function is zero. -/
theorem mul_linear_self (v : W.Index → ℝ) : mul (linear c v) (linear c v) = 0 := by
  funext l
  rcases l with _ | ⟨x, l⟩
  · simp [linear]
  · rw [mul_linear_cons c hW, insertion_linear, mul_smul', mul_one']
    simp

/-! ### The function of an element of the exterior algebra -/

/-- The exterior algebra acts on functions, a vector by the product with its linear function. -/
def action : ExteriorAlgebra ℝ (W.Index → ℝ) →ₐ[ℝ] Module.End ℝ (List W.Point → ℝ) :=
  ExteriorAlgebra.lift ℝ
    ⟨LinearMap.mk₂ ℝ (fun v g => mul (linear c v) g)
      (fun v w g => by
        rw [← add_mul']
        refine congrArg (mul · g) (funext fun l => ?_)
        rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [linear, add_mul])
      (fun a v g => by
        rw [← BVBFV.smul_mul']
        refine congrArg (mul · g) (funext fun l => ?_)
        rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> simp [linear, mul_assoc])
      (fun v => mul_add' _) (fun a v => mul_smul' a _),
    fun v => LinearMap.ext fun g => by
      show mul (linear c v) (mul (linear c v) g) = 0
      rw [← mul_assoc', mul_linear_self c hW, zero_mul']⟩

/-- The function of an element of the exterior algebra. -/
def function : ExteriorAlgebra ℝ (W.Index → ℝ) →ₗ[ℝ] (List W.Point → ℝ) :=
  LinearMap.applyₗ one ∘ₗ (action c hW).toLinearMap

/-- A vector acts on functions by the product with its linear function. -/
theorem action_ι (v : W.Index → ℝ) (g : List W.Point → ℝ) :
    action c hW (ExteriorAlgebra.ι ℝ v) g = mul (linear c v) g := by
  rw [action, ExteriorAlgebra.lift_ι_apply]
  rfl

/-- The function of a vector is its linear function. -/
theorem function_ι (v : W.Index → ℝ) :
    function c hW (ExteriorAlgebra.ι ℝ v) = linear c v :=
  (action_ι c hW v one).trans (mul_one' _)

/-- An element of the exterior algebra acts by the product with its function. -/
theorem action_apply (a : ExteriorAlgebra ℝ (W.Index → ℝ)) (g : List W.Point → ℝ) :
    action c hW a g = mul (function c hW a) g := by
  induction a using ExteriorAlgebra.induction generalizing g with
  | algebraMap r =>
    show action c hW _ g = mul (action c hW _ one) g
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      BVBFV.smul_mul', one_mul']
  | ι v => rw [function_ι, action_ι]
  | mul a b ha hb =>
    show action c hW _ g = mul (action c hW _ one) g
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha, hb, ha, mul_one', mul_assoc']
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_mul']

/-- **The product is that of the exterior algebra.** -/
theorem function_mul (a b : ExteriorAlgebra ℝ (W.Index → ℝ)) :
    function c hW (a * b) = mul (function c hW a) (function c hW b) := by
  show action c hW (a * b) one = _
  rw [map_mul, Module.End.mul_apply, action_apply]
  rfl

/-- The function of an element of the exterior algebra is a formal function. -/
theorem function_mem (a : ExteriorAlgebra ℝ (W.Index → ℝ)) :
    function c hW a ∈ formalFunctionals W ℝ := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    show action c hW _ one ∈ _
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ one_mem
  | ι v => rw [function_ι]; exact linear_mem c v
  | mul a b ha hb => rw [function_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

/-! ### Monomials -/

variable [LinearOrder W.Index]

/-- The product of the coordinates of given lines. -/
def monomial (L : List W.Index) : List W.Point → ℝ :=
  function c hW (L.map fun i => ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ))).prod

/-- The product of no coordinates is `1`. -/
theorem monomial_nil : monomial c hW [] = one := by
  show action c hW (List.prod []) one = one
  rw [List.prod_nil, map_one, Module.End.one_apply]

/-- The product of the coordinates of a list of lines, with one more line in front. -/
theorem monomial_cons (i : W.Index) (L : List W.Index) :
    monomial c hW (i :: L) = mul (linear c (Pi.single i 1)) (monomial c hW L) := by
  rw [monomial, List.map_cons, List.prod_cons, function_mul, function_ι]
  rfl

/-- The derivative of a product of coordinates along a line that does not occur in it is zero. -/
theorem insertion_monomial {i : W.Index} {L : List W.Index} (hi : i ∉ L) :
    insertion (unit c i) (monomial c hW L) = 0 := by
  induction L with
  | nil =>
    rw [monomial_nil]
    funext l
    simp [insertion, one]
  | cons j L ih =>
    rw [List.mem_cons, not_or] at hi
    funext l
    rw [insertion, monomial_cons, mul_linear_cons c hW, ih hi.2, mul_zero']
    simp [unit, Pi.single_eq_of_ne hi.1]

/-- A product with the coordinate of a line is zero on basis vectors of other lines. -/
theorem mul_linear_single_eq_zero {i : W.Index} (g : List W.Point → ℝ) {M : List W.Index}
    (hi : i ∉ M) : mul (linear c (Pi.single i 1)) g (M.map (unit c)) = 0 := by
  induction M generalizing g with
  | nil => simp [linear]
  | cons j M ih =>
    rw [List.mem_cons, not_or] at hi
    rw [List.map_cons, mul_linear_cons c hW, ih _ hi.2]
    simp [unit, Pi.single_eq_of_ne' hi.1]

/-- **The monomials are dual to the words**, both in increasing order. -/
theorem monomial_apply {L M : List W.Index} (hL : L.Pairwise (· < ·)) (hM : M.Pairwise (· < ·)) :
    monomial c hW L (M.map (unit c)) = if L = M then 1 else 0 := by
  induction M generalizing L with
  | nil =>
    rcases L with _ | ⟨i, L⟩
    · simp [monomial_nil, one]
    · simp [monomial_cons, linear]
  | cons j M ih =>
    rcases L with _ | ⟨i, L⟩
    · simp [monomial_nil, one]
    · rw [List.pairwise_cons] at hL hM
      rw [monomial_cons, List.map_cons, mul_linear_cons c hW, ih hL.2 hM.2]
      rcases lt_trichotomy i j with h | rfl | h
      · rw [mul_linear_single_eq_zero c hW _ fun hi => (h.trans (hM.1 i hi)).false]
        simp [unit, h.ne]
      · rw [insertion_monomial c hW fun hi => (hL.1 i hi).false, mul_zero',
          show c (unit c i).1 (unit c i).2 = 1 from (c i).apply_symm_apply 1]
        simp [unit]
      · rw [insertion_monomial c hW fun hi => (h.trans (hL.1 j hi)).false, mul_zero']
        simp [unit, h.ne']

omit [LinearOrder W.Index] in
/-- A formal function on odd lines changes at most its sign when the letters are rearranged. -/
theorem apply_eq_or_eq_neg_of_perm {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ)
    {l l' : List W.Point} (h : l.Perm l') : f l = f l' ∨ f l = -f l' := by
  induction h generalizing f with
  | nil => exact Or.inl rfl
  | cons x _ ih => exact ih (insertion_mem hf x)
  | swap x y l =>
    refine Or.inr ((hf.2.2 [] l y x).trans ?_)
    rw [koszulSign_of_odd (hW _) (hW _), neg_one_mul]
    rfl
  | trans _ _ ih ih' =>
    rcases ih hf with h | h <;> rcases ih' hf with h' | h' <;> simp [h, h']

/-- A formal function is determined by its values on the increasing words of basis vectors. -/
theorem eq_zero_of_forall_sort {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ)
    (h0 : ∀ s : Finset W.Index, f (s.sort.map (unit c)) = 0) : f = 0 := by
  funext l
  rw [apply_eq_factor_mul c hf l]
  refine mul_eq_zero_of_right _ ?_
  rw [← Function.comp_def (unit c) Sigma.fst, ← List.map_map]
  generalize l.map Sigma.fst = M
  suffices H : ∃ M' : List W.Index, M.Perm M' ∧ f (M'.map (unit c)) = 0 by
    obtain ⟨M', hM, h⟩ := H
    rcases apply_eq_or_eq_neg_of_perm hW hf (hM.map (unit c)) with h' | h' <;> simp [h', h]
  by_cases hM : M.Nodup
  · exact ⟨M.toFinset.sort, List.perm_of_nodup_nodup_toFinset_eq hM (Finset.sort_nodup _ _)
      (by simp), h0 _⟩
  · obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.2 hM
    obtain ⟨r, hr⟩ := (List.duplicate_iff_sublist.1 hx).exists_perm_append
    refine ⟨_, hr, ?_⟩
    have h := hf.2.2 [] (r.map (unit c)) (unit c x) (unit c x)
    rw [koszulSign_of_odd (hW _) (hW _), neg_one_mul] at h
    exact self_eq_neg.1 h

/-- **Formal functions on finitely many odd lines are the exterior algebra** of the linear ones. -/
theorem exists_linearEquiv [Fintype W.Index] :
    ∃ Φ : ExteriorAlgebra ℝ (W.Index → ℝ) ≃ₗ[ℝ] formalFunctionals W ℝ,
      ∀ a, (Φ a).1 = function c hW a := by
  let Φ : ExteriorAlgebra ℝ (W.Index → ℝ) →ₗ[ℝ] formalFunctionals W ℝ :=
    (function c hW).codRestrict _ (function_mem c hW)
  let E : formalFunctionals W ℝ →ₗ[ℝ] (Finset W.Index → ℝ) :=
    { toFun := fun f s => f.1 (s.sort.map (unit c))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : Function.Injective E := (injective_iff_map_eq_zero E).2 fun f h =>
    Subtype.ext (eq_zero_of_forall_sort c hW f.2 (congrFun h))
  let B := (Pi.basisFun ℝ W.Index).ExteriorAlgebra
  have hB : E ∘ₗ Φ = B.equivFun.toLinearMap := by
    refine B.ext fun s => funext fun t => ?_
    have h1 : B s = (s.sort.map fun i => ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ))).prod := by
      rw [ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
        ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map,
        ← Finset.listMap_orderEmbOfFin_finRange s rfl, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      simp [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    have h2 : (E ∘ₗ Φ) (B s) t = monomial c hW s.sort (t.sort.map (unit c)) := by rw [h1]; rfl
    have h3 : s.sort = t.sort ↔ s = t :=
      ⟨fun h => by simpa using congrArg List.toFinset h, fun h => h ▸ rfl⟩
    rw [h2, monomial_apply c hW s.sortedLT_sort.pairwise t.sortedLT_sort.pairwise]
    simp [h3]
  have hB' : Function.Bijective (E ∘ₗ Φ) := by
    rw [hB]
    exact B.equivFun.bijective
  refine ⟨LinearEquiv.ofBijective Φ ⟨fun a b h => hB'.1 (congrArg E h), fun f => ?_⟩, fun _ => rfl⟩
  obtain ⟨a, ha⟩ := hB'.2 (E f)
  exact ⟨a, hE ha⟩

end FurtherNotions.OddLines
