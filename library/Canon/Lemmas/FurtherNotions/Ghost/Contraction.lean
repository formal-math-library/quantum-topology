/-
Linear forms on an exterior algebra given by a propagator and finitely many contractions.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Forms with zero modes on an exterior algebra

An alternating bilinear form `B` on a space `M` gives the linear form on the exterior algebra of `M`
which takes a product to the sum over its pairings, and contractions by finitely many linear forms
`d` before it give a form with these zero modes.  It kills the image of the product with a vector
`y` plus the contraction by `κ` when the `d` vanish at `y` and `κ - B y` is a combination of them.

## Main definitions

* `FurtherNotions.Ghost.wedgeContract`: the product with a vector plus a contraction.
* `FurtherNotions.Ghost.contractList`: the contraction by a list of linear forms.
* `FurtherNotions.Ghost.zeroModeForm`: the linear form of `B` and a list.

## Main results

* `FurtherNotions.Ghost.wedgeContract_mul_add`: the anticommutators.
* `FurtherNotions.Ghost.zeroModeForm_wedgeContract`: the operators whose images the form kills.
* `FurtherNotions.Ghost.zeroModeForm_prod`: its value at a product of dual vectors.
-/

noncomputable section

open CliffordAlgebra

namespace FurtherNotions.Ghost

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The product with a vector plus the contraction by a linear form. -/
def wedgeContract : M × Module.Dual ℂ M →ₗ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ M) :=
  (LinearMap.mul ℂ _ ∘ₗ ExteriorAlgebra.ι ℂ).coprod contractLeft

theorem wedgeContract_apply (y : M) (κ : Module.Dual ℂ M) (u : ExteriorAlgebra ℂ M) :
    wedgeContract (y, κ) u = ExteriorAlgebra.ι ℂ y * u + contractLeft κ u := rfl

/-- **The anticommutators** of products and contractions. -/
theorem wedgeContract_mul_add (y y' : M) (κ κ' : Module.Dual ℂ M) :
    wedgeContract (y, κ) * wedgeContract (y', κ') + wedgeContract (y', κ') * wedgeContract (y, κ) =
      (κ y' + κ' y) • 1 := by
  refine LinearMap.ext fun u => ?_
  have hc : ∀ (d : Module.Dual ℂ M) (y : M), contractLeft d (ExteriorAlgebra.ι ℂ y * u) =
    d y • u - ExteriorAlgebra.ι ℂ y * contractLeft d u := fun d y => contractLeft_ι_mul _ _ _
  have h := congrArg (· * u) (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) y y')
  rw [add_mul, zero_mul, mul_assoc, mul_assoc] at h
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, wedgeContract_apply,
    wedgeContract_apply, wedgeContract_apply, wedgeContract_apply, map_add, map_add,
    hc, hc, contractLeft_comm κ κ', mul_add, mul_add,
    LinearMap.smul_apply, Module.End.one_apply, add_smul]
  linear_combination (norm := module) h

/-- The contraction by a list of linear forms, the last one first. -/
def contractList (l : List (Module.Dual ℂ M)) : Module.End ℂ (ExteriorAlgebra ℂ M) :=
  (l.map fun d => contractLeft d).prod

theorem contractList_nil : contractList ([] : List (Module.Dual ℂ M)) = 1 := rfl

theorem contractList_cons (d : Module.Dual ℂ M) (l : List (Module.Dual ℂ M))
    (u : ExteriorAlgebra ℂ M) : contractList (d :: l) u = contractLeft d (contractList l u) := rfl

theorem contractList_append (l l' : List (Module.Dual ℂ M)) (u : ExteriorAlgebra ℂ M) :
    contractList (l ++ l') u = contractList l (contractList l' u) := by
  rw [contractList, List.map_append, List.prod_append]
  rfl

/-- A vector at which the linear forms vanish passes the contraction up to a sign. -/
theorem contractList_ι_mul {l : List (Module.Dual ℂ M)} {y : M} (h : ∀ d ∈ l, d y = 0)
    (u : ExteriorAlgebra ℂ M) :
    contractList l (ExteriorAlgebra.ι ℂ y * u) =
      (-1 : ℂ) ^ l.length • (ExteriorAlgebra.ι ℂ y * contractList l u) := by
  induction l with
  | nil => simp [contractList_nil]
  | cons d l ih =>
    rw [contractList_cons, ih fun d hd => h d (List.mem_cons_of_mem _ hd), map_smul,
      contractLeft_ι_mul, h d List.mem_cons_self, zero_smul, zero_sub, contractList_cons,
      List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- Contractions anticommute. -/
theorem contractList_contractLeft (l : List (Module.Dual ℂ M)) (κ : Module.Dual ℂ M)
    (u : ExteriorAlgebra ℂ M) :
    contractList l (contractLeft κ u) =
      (-1 : ℂ) ^ l.length • contractLeft κ (contractList l u) := by
  induction l with
  | nil => simp [contractList_nil]
  | cons d l ih =>
    rw [contractList_cons, ih, map_smul, contractLeft_comm, contractList_cons, List.length_cons,
      pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- The contraction by a list kills the contractions by combinations of its forms. -/
theorem contractList_contractLeft_of_mem_span {l : List (Module.Dual ℂ M)} {κ : Module.Dual ℂ M}
    (h : κ ∈ Submodule.span ℂ {d | d ∈ l}) (u : ExteriorAlgebra ℂ M) :
    contractList l (contractLeft κ u) = 0 := by
  induction h using Submodule.span_induction with
  | mem d hd =>
    induction l with
    | nil => exact absurd hd List.not_mem_nil
    | cons d' l ih =>
      rw [contractList_cons]
      rcases List.mem_cons.1 hd with rfl | hd
      · rw [contractList_contractLeft, map_smul, contractLeft_contractLeft, smul_zero]
      · rw [ih hd, map_zero]
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero]
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, map_smul, hx, smul_zero]

/-- An alternating bilinear form compares the exterior algebra with itself. -/
theorem toQuadraticMap_eq_of_isAlt {B : LinearMap.BilinForm ℂ M} (hB : B.IsAlt) :
    B.toQuadraticMap = (0 : QuadraticForm ℂ M) - 0 := by
  ext x
  rw [sub_zero]
  exact hB x

/-- The linear form on the exterior algebra with the propagator `B` and the zero modes `l`. -/
def zeroModeForm {B : LinearMap.BilinForm ℂ M} (hB : B.IsAlt) (l : List (Module.Dual ℂ M)) :
    Module.Dual ℂ (ExteriorAlgebra ℂ M) :=
  (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := M)).toLinearMap ∘ₗ contractList l ∘ₗ
    changeForm (toQuadraticMap_eq_of_isAlt hB)

variable {B : LinearMap.BilinForm ℂ M} (hB : B.IsAlt) {l : List (Module.Dual ℂ M)}

/-- **The operators whose images the form kills.** -/
theorem zeroModeForm_wedgeContract {y : M} {κ : Module.Dual ℂ M} (hy : ∀ d ∈ l, d y = 0)
    (hκ : κ - B y ∈ Submodule.span ℂ {d | d ∈ l}) (u : ExteriorAlgebra ℂ M) :
    zeroModeForm hB l (wedgeContract (y, κ) u) = 0 := by
  change ExteriorAlgebra.algebraMapInv (contractList l (changeForm (toQuadraticMap_eq_of_isAlt hB)
    (ExteriorAlgebra.ι ℂ y * u + contractLeft κ u))) = 0
  have h : changeForm (toQuadraticMap_eq_of_isAlt hB)
      (ExteriorAlgebra.ι ℂ y * u + contractLeft κ u) =
        ExteriorAlgebra.ι ℂ y * changeForm (toQuadraticMap_eq_of_isAlt hB) u +
          contractLeft (κ - B y) (changeForm (toQuadraticMap_eq_of_isAlt hB) u) := by
    rw [map_add, changeForm_ι_mul, changeForm_contractLeft, map_sub, LinearMap.sub_apply]
    abel
  rw [h, map_add, contractList_contractLeft_of_mem_span hκ, add_zero, contractList_ι_mul hy,
    map_smul, map_mul, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply,
    LinearMap.zero_apply, zero_mul, smul_zero]

/-- A form which vanishes at the factors contracts a product to zero. -/
theorem contractLeft_prod_mul {d : Module.Dual ℂ M} {u : ExteriorAlgebra ℂ M}
    (hu : contractLeft d u = 0) {ys : List M} (h : ∀ y ∈ ys, d y = 0) :
    contractLeft d ((ys.map (ExteriorAlgebra.ι ℂ)).prod * u) = 0 := by
  induction ys with
  | nil => simpa using hu
  | cons y ys ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, contractLeft_ι_mul, h y List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), zero_smul, mul_zero, sub_zero]

/-- The contraction of a product of vectors by their dual forms. -/
theorem contractList_reverse_prod {n : ℕ} (y : Fin n → M) (d : Fin n → Module.Dual ℂ M)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) :
    contractList (List.ofFn d).reverse ((List.ofFn y).map (ExteriorAlgebra.ι ℂ)).prod = 1 := by
  induction n with
  | zero => simp [contractList_nil]
  | succ n ih =>
    have h0 : contractLeft (d 0) ((List.ofFn fun i : Fin n => y i.succ).map
        (ExteriorAlgebra.ι ℂ)).prod = 0 := by
      have h := contractLeft_prod_mul (d := d 0) (u := 1) (contractLeft_one _ _)
        (ys := List.ofFn fun i : Fin n => y i.succ) fun z hz => by
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
          rw [hd, if_neg (Fin.succ_ne_zero i).symm]
      rwa [mul_one] at h
    rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, contractList_append, contractList_cons,
      contractList_nil, List.map_cons, List.prod_cons, Module.End.one_apply,
      contractLeft_ι_mul, hd, if_pos rfl, one_smul, h0, mul_zero, sub_zero]
    exact ih _ _ fun i j => by simp [hd, Fin.succ_inj]

/-- The change of form fixes the products of vectors with values zero. -/
theorem changeForm_prod {ys : List M} (h : ∀ y ∈ ys, ∀ y' ∈ ys, B y y' = 0) :
    changeForm (toQuadraticMap_eq_of_isAlt hB) (ys.map (ExteriorAlgebra.ι ℂ)).prod =
      (ys.map (ExteriorAlgebra.ι ℂ)).prod := by
  induction ys with
  | nil => exact changeForm_one _
  | cons y ys ih =>
    have h0 := contractLeft_prod_mul (d := B y) (u := 1) (contractLeft_one _ _) (ys := ys)
      fun z hz => h y List.mem_cons_self z (List.mem_cons_of_mem _ hz)
    rw [mul_one] at h0
    rw [List.map_cons, List.prod_cons, changeForm_ι_mul, ih fun z hz z' hz' =>
      h z (List.mem_cons_of_mem _ hz) z' (List.mem_cons_of_mem _ hz'), h0, sub_zero]

/-- **The value at a product of dual vectors.** -/
theorem zeroModeForm_prod {n : ℕ} (y : Fin n → M) (d : Fin n → Module.Dual ℂ M)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) (h : ∀ i j, B (y i) (y j) = 0) :
    zeroModeForm hB (List.ofFn d).reverse ((List.ofFn y).map (ExteriorAlgebra.ι ℂ)).prod = 1 := by
  change ExteriorAlgebra.algebraMapInv (contractList _ (changeForm (toQuadraticMap_eq_of_isAlt hB)
    _)) = 1
  rw [changeForm_prod hB, contractList_reverse_prod y d hd, map_one]
  intro z hz z' hz'
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz'
  exact h i j

end FurtherNotions.Ghost
