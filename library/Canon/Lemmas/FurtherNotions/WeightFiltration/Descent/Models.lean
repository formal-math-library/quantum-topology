/-
Chains that are free on models and exact: natural contractions and exact cochains.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Acyclic models

Let `M s`, for `s` in a set `I`, be objects of a category, the models.  The chains of an object `X`
are the integral combinations of maps from `X` to the models; an operator on chains that is natural
in `X` is the same as a choice of a chain of each model `M s`.  So a natural boundary operator that
is exact on the chains of the models up to some degree has a natural section on cycles, and for
every contravariant functor `F` to abelian groups the cochains, the families of elements of
`F (M s)`, are exact up to that degree.

## Main definitions

* `FurtherNotions.WeightFiltration.Models.Chain`: the chains of an object.
* `FurtherNotions.WeightFiltration.Models.operator`: the natural operator given by chains of the models.
* `FurtherNotions.WeightFiltration.Models.evaluate`: the value of a cochain on a chain.

## Main results

* `FurtherNotions.WeightFiltration.Models.exists_section`: the natural section.
* `FurtherNotions.WeightFiltration.Models.exists_evaluate_eq`: the cochains are exact.
-/

open CategoryTheory Opposite Finsupp

namespace FurtherNotions.WeightFiltration.Models

universe u v w t

variable {C : Type u} [Category.{v} C] {I : Type w} {M : I → C}

/-- The integral combinations of maps from an object to the models. -/
abbrev Chain (M : I → C) (X : C) : Type max v w := (Σ s, X ⟶ M s) →₀ ℤ

/-- The pull-back of chains along a map. -/
noncomputable def pull {X Y : C} (f : X ⟶ Y) : Chain M Y →ₗ[ℤ] Chain M X :=
  lmapDomain ℤ ℤ (Sigma.map id fun _ g => f ≫ g)

/-- The **natural operator** on chains which is given by a chain of each model. -/
noncomputable def operator (H : ∀ s, Chain M (M s)) (X : C) : Chain M X →ₗ[ℤ] Chain M X :=
  linearCombination ℤ fun x => pull x.2 (H x.1)

/-- The identity of a model, as a chain. -/
noncomputable def unit (M : I → C) (s : I) : Chain M (M s) := single ⟨s, 𝟙 (M s)⟩ 1

/-- The pull-back of a single map is the composite. -/
theorem pull_single {X Y : C} (f : X ⟶ Y) (s : I) (g : Y ⟶ M s) (a : ℤ) :
    pull f (single ⟨s, g⟩ a) = single ⟨s, f ≫ g⟩ a := by
  simp [pull, Sigma.map]

/-- A natural operator on a single map. -/
theorem operator_single (H : ∀ s, Chain M (M s)) {X : C} (s : I) (g : X ⟶ M s) (a : ℤ) :
    operator H X (single ⟨s, g⟩ a) = a • pull g (H s) := by
  simp [operator]

/-- The value of a natural operator on the identity of a model is the chain that gives it. -/
theorem operator_unit (H : ∀ s, Chain M (M s)) (s : I) : operator H (M s) (unit M s) = H s := by
  rw [unit, operator_single, one_smul]
  induction H s using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single x a =>
    obtain ⟨s, g⟩ := x
    simp [pull_single]

/-- The pull-back along a composite. -/
theorem pull_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Chain M Z) :
    pull (f ≫ g) a = pull f (pull g a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single x a =>
    obtain ⟨s, g⟩ := x
    simp [pull_single]

/-- The operators are natural. -/
theorem pull_operator (H : ∀ s, Chain M (M s)) {X Y : C} (f : X ⟶ Y) (a : Chain M Y) :
    pull f (operator H Y a) = operator H X (pull f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single x a =>
    rw [operator_single, map_smul, pull_single, operator_single, pull_comp]

/-- The composite of two natural operators. -/
theorem operator_operator (G H : ∀ s, Chain M (M s)) {X : C} (a : Chain M X) :
    operator G X (operator H X a) = operator (fun s => operator G (M s) (H s)) X a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single x a =>
    rw [operator_single, operator_single, map_smul, pull_operator]

variable (deg : I → ℕ)

/-- The chains of degree `n`. -/
def degree (M : I → C) (n : ℕ) (X : C) : Submodule ℤ (Chain M X) :=
  supported ℤ ℤ {x | deg x.1 = n}

variable {deg}

/-- A single map to a model of degree `n` is a chain of degree `n`. -/
theorem single_mem_degree {n : ℕ} {X : C} {s : I} (hs : deg s = n) (g : X ⟶ M s) (a : ℤ) :
    single ⟨s, g⟩ a ∈ degree deg M n X :=
  single_mem_supported ℤ a hs

/-- Two natural operators that agree on the models of one degree agree in that degree. -/
theorem operator_congr {G H : ∀ s, Chain M (M s)} {n : ℕ} (h : ∀ s, deg s = n → G s = H s) {X : C}
    {a : Chain M X} (ha : a ∈ degree deg M n X) : operator G X a = operator H X a := by
  rw [operator, operator, linearCombination_apply, linearCombination_apply]
  exact Finset.sum_congr rfl fun x hx => by
    dsimp only
    rw [h x.1 (ha hx)]

/-- Pull-backs keep the degree. -/
theorem pull_mem_degree {n : ℕ} {X Y : C} (f : X ⟶ Y) {a : Chain M Y}
    (ha : a ∈ degree deg M n Y) : pull f a ∈ degree deg M n X := by
  rw [← Finsupp.sum_single a, Finsupp.sum, map_sum]
  exact Submodule.sum_mem _ fun x hx => by
    rw [pull_single]
    exact single_mem_degree (ha hx) _ _

/-- The degree of the values of a natural operator. -/
theorem operator_mem_degree {H : ∀ s, Chain M (M s)} {n l : ℕ}
    (h : ∀ s, deg s = n → H s ∈ degree deg M l (M s)) {X : C} {a : Chain M X}
    (ha : a ∈ degree deg M n X) : operator H X a ∈ degree deg M l X := by
  rw [operator, linearCombination_apply]
  exact Submodule.sum_mem _ fun x hx =>
    Submodule.smul_mem _ _ (pull_mem_degree x.2 (h x.1 (ha hx)))

/-- The identities of the models give the identity operator. -/
theorem operator_unit_eq_self {X : C} (a : Chain M X) : operator (unit M) X a = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single x a =>
    obtain ⟨s, g⟩ := x
    simp [operator_single, unit, pull_single]

/-- A natural boundary operator, of degree `-1`. -/
structure IsBoundary (deg : I → ℕ) (β : ∀ s, Chain M (M s)) : Prop where
  zero : ∀ s, deg s = 0 → β s = 0
  succ : ∀ n s, deg s = n + 1 → β s ∈ degree deg M n (M s)
  square : ∀ s, operator β (M s) (β s) = 0

variable {β : ∀ s, Chain M (M s)}

/-- **A natural section on cycles.**  If the cycles of the models of the degrees below `N` are
boundaries, then a natural operator gives for each cycle of such a degree a chain that it bounds. -/
theorem exists_section (hβ : IsBoundary deg β) {N : ℕ}
    (hex : ∀ n < N, ∀ s, ∀ z ∈ degree deg M n (M s), operator β (M s) z = 0 →
      ∃ w ∈ degree deg M (n + 1) (M s), operator β (M s) w = z) {n : ℕ} (hn : n < N) :
    ∃ H : ∀ s, Chain M (M s), (∀ s, deg s = n → H s ∈ degree deg M (n + 1) (M s)) ∧
      ∀ X, ∀ z ∈ degree deg M n X, operator β X z = 0 → operator β X (operator H X z) = z := by
  classical
  induction n with
  | zero =>
    have h : ∀ s, deg s = 0 → ∃ w ∈ degree deg M 1 (M s), operator β (M s) w = unit M s :=
      fun s hs => hex 0 hn s _ (single_mem_degree hs _ _) (by rw [operator_unit, hβ.zero s hs])
    choose! H hH hβH using h
    refine ⟨H, hH, fun X z hz _ => ?_⟩
    rw [operator_operator, operator_congr hβH hz, operator_unit_eq_self]
  | succ n ih =>
    obtain ⟨G, hG, hβG⟩ := ih (by omega)
    have h : ∀ s, deg s = n + 1 → ∃ w ∈ degree deg M (n + 1 + 1) (M s),
        operator β (M s) w = unit M s - operator G (M s) (β s) := fun s hs =>
      hex (n + 1) hn s _ (Submodule.sub_mem _ (single_mem_degree hs _ _)
        (operator_mem_degree hG (hβ.succ n s hs))) (by
          rw [map_sub, operator_unit, hβG _ _ (hβ.succ n s hs) (hβ.square s), sub_self])
    choose! H hH hβH using h
    refine ⟨H, hH, fun X z hz hβz => ?_⟩
    have hsub : operator (fun s => unit M s - operator G (M s) (β s)) X z =
        z - operator G X (operator β X z) := by
      rw [operator_operator]
      clear hz hβz
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, map_add]; abel
      | single x a =>
        rw [operator_single, operator_single, map_sub, smul_sub, unit, pull_single]
        simp
    rw [operator_operator, operator_congr hβH hz, hsub, hβz, map_zero, sub_zero]

section Cochains

variable (F : Cᵒᵖ ⥤ AddCommGrpCat.{t})

/-- The value of a cochain on a chain. -/
noncomputable def evaluate (φ : ∀ s, F.obj (op (M s))) (X : C) : Chain M X →ₗ[ℤ] F.obj (op X) :=
  linearCombination ℤ fun x => F.map x.2.op (φ x.1)

variable {F}

/-- The value of a cochain on a single map is its pull-back. -/
theorem evaluate_single (φ : ∀ s, F.obj (op (M s))) {X : C} (s : I) (g : X ⟶ M s) (a : ℤ) :
    evaluate F φ X (single ⟨s, g⟩ a) = a • F.map g.op (φ s) := by
  simp [evaluate]

/-- The value of a cochain on the identity of a model. -/
theorem evaluate_unit (φ : ∀ s, F.obj (op (M s))) (s : I) :
    evaluate F φ (M s) (unit M s) = φ s := by
  simp [unit, evaluate_single]

/-- The values of a cochain are natural. -/
theorem map_evaluate (φ : ∀ s, F.obj (op (M s))) {X Y : C} (f : X ⟶ Y) (a : Chain M Y) :
    F.map f.op (evaluate F φ Y a) = evaluate F φ X (pull f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single x a =>
    obtain ⟨s, g⟩ := x
    simp [pull_single, evaluate_single]

/-- The value on the image of an operator is that of the transposed cochain. -/
theorem evaluate_operator (φ : ∀ s, F.obj (op (M s))) (H : ∀ s, Chain M (M s)) {X : C}
    (a : Chain M X) :
    evaluate F φ X (operator H X a) = evaluate F (fun s => evaluate F φ (M s) (H s)) X a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single x a => rw [operator_single, evaluate_single, map_smul, map_evaluate]

/-- Two cochains that agree in one degree have the same values on the chains of that degree. -/
theorem evaluate_congr {φ ψ : ∀ s, F.obj (op (M s))} {n : ℕ} (h : ∀ s, deg s = n → φ s = ψ s)
    {X : C} {a : Chain M X} (ha : a ∈ degree deg M n X) :
    evaluate F φ X a = evaluate F ψ X a := by
  rw [evaluate, evaluate, linearCombination_apply, linearCombination_apply]
  exact Finset.sum_congr rfl fun x hx => by
    dsimp only
    rw [h x.1 (ha hx)]

/-- The cochain zero has the value zero. -/
theorem evaluate_zero (X : C) (a : Chain M X) : evaluate F (fun _ => 0) X a = 0 := by
  simp [evaluate, linearCombination_apply]

/-- **Cochains are exact.**  If the cycles of the models of the degrees up to `n` are boundaries,
then a cochain of degree `n` that vanishes on boundaries is the coboundary of a cochain, which
vanishes for `n = 0`. -/
theorem exists_evaluate_eq (hβ : IsBoundary deg β) {n : ℕ}
    (hex : ∀ l ≤ n, ∀ s, ∀ z ∈ degree deg M l (M s), operator β (M s) z = 0 →
      ∃ w ∈ degree deg M (l + 1) (M s), operator β (M s) w = z)
    (φ : ∀ s, F.obj (op (M s))) (hφ : ∀ s, deg s = n + 1 → evaluate F φ (M s) (β s) = 0) :
    ∃ ψ : ∀ s, F.obj (op (M s)), (∀ s, deg s + 1 ≠ n → ψ s = 0) ∧
      ∀ s, deg s = n → φ s = evaluate F ψ (M s) (β s) := by
  classical
  have hkey : ∀ s, ∀ z ∈ degree deg M n (M s), operator β (M s) z = 0 →
      evaluate F φ (M s) z = 0 := by
    intro s z hz hβz
    obtain ⟨w, hw, rfl⟩ := hex n le_rfl s z hz hβz
    rw [evaluate_operator, evaluate_congr hφ hw, evaluate_zero]
  cases n with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => rfl, fun s hs => ?_⟩
    rw [hβ.zero s hs, map_zero, ← evaluate_unit φ s]
    exact hkey s _ (single_mem_degree hs _ _) (by rw [operator_unit, hβ.zero s hs])
  | succ n =>
    obtain ⟨H, hH, hβH⟩ := exists_section hβ (N := n + 1) (fun l hl => hex l (by omega))
      (Nat.lt_succ_self n)
    refine ⟨fun s => if deg s = n then evaluate F φ (M s) (H s) else 0,
      fun s hs => if_neg fun h => hs (by rw [h]), fun s hs => ?_⟩
    have h := hkey s (unit M s - operator H (M s) (β s))
      (Submodule.sub_mem _ (single_mem_degree hs _ _)
        (operator_mem_degree hH (hβ.succ n s hs))) (by
          rw [map_sub, operator_unit, hβH _ _ (hβ.succ n s hs) (hβ.square s), sub_self])
    rw [map_sub, sub_eq_zero, evaluate_unit, evaluate_operator] at h
    rw [h]
    exact evaluate_congr (fun t ht => (if_pos ht).symm) (hβ.succ n s hs)

end Cochains

end FurtherNotions.WeightFiltration.Models
