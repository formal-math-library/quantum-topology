/-
The algebra of forms with a circle symmetry in dimension three.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Forms with a circle symmetry

Let `X` generate a circle action, `η` be an invariant one-form with `η X = 1` and `⋆` the star of
an invariant metric in which `X` is a unit vector dual to `η`. The operations `d`, `ι_X`, `η ∧`,
`dη ∧` and `⋆` satisfy the identities recorded in `Gauge.CircleCalculus`. From them:

* stretching the fibre by `ε` turns `d` into `ε⁻¹ η ∧ L + dH + ε dη ∧ ι`, where `L = ι d + d ι`
  and `dH = d - η ∧ L - dη ∧ ι`;
* the odd signature operator splits accordingly as `ε⁻¹ P + H + ε R`, where `P` is `L` times the
  symbol at `η`, and `P` anticommutes with `H`.

This is what bounds the operator below on forms orthogonal to the invariant ones.

## Main results

* `Gauge.CircleCalculus.stretch_d_stretch`: the stretched derivative.
* `Gauge.CircleCalculus.fibrePart_horizontalPart`: the anticommutation.
* `Gauge.CircleCalculus.symbol_symbol`: the symbol squares to `-1`.
-/

noncomputable section

namespace Gauge

/-- The identities of `d`, `ι_X`, `η ∧`, `dη ∧` and `⋆` on forms with a circle symmetry, in
dimension three. -/
structure CircleCalculus (F : ℕ → Type*) [∀ k, AddCommGroup (F k)] [∀ k, Module ℝ (F k)] where
  /-- The derivative. -/
  d : ∀ k, F k →ₗ[ℝ] F (k + 1)
  /-- The contraction with the generator. -/
  contract : ∀ k, F (k + 1) →ₗ[ℝ] F k
  /-- The product with `η`. -/
  wedge : ∀ k, F k →ₗ[ℝ] F (k + 1)
  /-- The product with `dη`. -/
  curv : ∀ k, F k →ₗ[ℝ] F (k + 2)
  /-- The Hodge star. -/
  star : ∀ k l, F k →ₗ[ℝ] F l
  contract_contract : ∀ k β, contract k (contract (k + 1) β) = 0
  wedge_wedge : ∀ k β, wedge (k + 1) (wedge k β) = 0
  contract_wedge_zero : ∀ h, contract 0 (wedge 0 h) = h
  contract_wedge : ∀ k β, contract (k + 1) (wedge (k + 1) β) + wedge k (contract k β) = β
  wedge_contract_three : ∀ β, wedge 2 (contract 2 β) = β
  contract_curv_zero : ∀ h, contract 1 (curv 0 h) = 0
  contract_curv : ∀ k β, contract (k + 2) (curv (k + 1) β) = curv k (contract k β)
  wedge_curv : ∀ k β, wedge (k + 2) (curv k β) = curv (k + 1) (wedge k β)
  d_wedge : ∀ k β, d (k + 1) (wedge k β) = curv k β - wedge (k + 1) (d k β)
  /-- The derivative commutes with the Lie derivative. -/
  contract_d_d_zero : ∀ h, contract 1 (d 1 (d 0 h)) = 0
  contract_d_d : ∀ k β, contract (k + 2) (d (k + 2) (d (k + 1) β)) =
    d (k + 1) (d k (contract k β))
  star_star : ∀ k l β, l + k = 3 → star l k (star k l β) = β
  star_wedge : ∀ k l β, l + (k + 1) = 3 →
    star (k + 1) l (wedge k β) = (-1 : ℝ) ^ k • contract l (star k (l + 1) β)

namespace CircleCalculus

variable {F : ℕ → Type*} [∀ k, AddCommGroup (F k)] [∀ k, Module ℝ (F k)] (C : CircleCalculus F)

/-- The Lie derivative on functions. -/
def lieZero : F 0 →ₗ[ℝ] F 0 :=
  C.contract 0 ∘ₗ C.d 0

/-- The Lie derivative on forms of positive degree. -/
def lie (k : ℕ) : F (k + 1) →ₗ[ℝ] F (k + 1) :=
  C.contract (k + 1) ∘ₗ C.d (k + 1) + C.d k ∘ₗ C.contract k

/-- The horizontal derivative on functions. -/
def horizontalZero : F 0 →ₗ[ℝ] F 1 :=
  C.d 0 - C.wedge 0 ∘ₗ C.lieZero

/-- The horizontal derivative `d - η ∧ L - dη ∧ ι`. -/
def horizontal (k : ℕ) : F (k + 1) →ₗ[ℝ] F (k + 2) :=
  C.d (k + 1) - C.wedge (k + 1) ∘ₗ C.lie k - C.curv k ∘ₗ C.contract k

/-- The stretching of the fibre by the factor `u`. -/
def stretch (u : ℝ) (k : ℕ) : F (k + 1) →ₗ[ℝ] F (k + 1) :=
  LinearMap.id + (u - 1) • (C.wedge k ∘ₗ C.contract k)

/-- On positive degree `ι η ∧` is one less `η ∧ ι`. -/
theorem contract_wedge_eq (k : ℕ) (β : F (k + 1)) :
    C.contract (k + 1) (C.wedge (k + 1) β) = β - C.wedge k (C.contract k β) :=
  eq_sub_of_add_eq (C.contract_wedge k β)

/-- The Lie derivative commutes with the contraction. -/
theorem lie_contract (k : ℕ) (β : F (k + 2)) :
    C.lie k (C.contract (k + 1) β) = C.contract (k + 1) (C.lie (k + 1) β) := by
  simp [lie, C.contract_contract]

/-- The Lie derivative commutes with the contraction to functions. -/
theorem lieZero_contract (β : F 1) : C.lieZero (C.contract 0 β) = C.contract 0 (C.lie 0 β) := by
  simp [lie, lieZero, C.contract_contract]

/-- The Lie derivative commutes with the product with `η` on functions. -/
theorem lie_wedge_zero (h : F 0) : C.lie 0 (C.wedge 0 h) = C.wedge 0 (C.lieZero h) := by
  simp only [lie, lieZero, LinearMap.add_apply, LinearMap.comp_apply, C.d_wedge, map_sub,
    C.contract_curv_zero, C.contract_wedge_zero, C.contract_wedge_eq]
  abel

/-- The Lie derivative commutes with the product with `η`. -/
theorem lie_wedge (k : ℕ) (β : F (k + 1)) :
    C.lie (k + 1) (C.wedge (k + 1) β) = C.wedge (k + 1) (C.lie k β) := by
  simp only [lie, LinearMap.add_apply, LinearMap.comp_apply, C.d_wedge, map_sub, map_add,
    C.contract_curv, C.contract_wedge_eq]
  abel

/-- **The stretched derivative.** -/
theorem stretch_d_stretch (k : ℕ) (β : F (k + 1)) {ε : ℝ} (hε : ε ≠ 0) :
    C.stretch ε⁻¹ (k + 1) (C.d (k + 1) (C.stretch ε k β)) =
      ε⁻¹ • C.wedge (k + 1) (C.lie k β) + C.horizontal k β +
        ε • C.curv k (C.contract k β) := by
  have h : C.contract (k + 1) (C.curv k (C.contract k β)) = 0 := by
    cases k with
    | zero => exact C.contract_curv_zero _
    | succ j => rw [C.contract_curv j, C.contract_contract j β, map_zero]
  simp only [stretch, horizontal, lie, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_sub, map_smul,
    C.d_wedge, h, C.contract_wedge_eq, C.wedge_wedge, smul_sub, smul_zero, sub_zero, map_zero]
  match_scalars <;> field_simp <;> ring

/-- The stretched derivative of functions. -/
theorem stretch_d_zero (h : F 0) (ε : ℝ) :
    C.stretch ε⁻¹ 0 (C.d 0 h) = ε⁻¹ • C.wedge 0 (C.lieZero h) + C.horizontalZero h := by
  simp only [stretch, horizontalZero, lieZero, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  module

/-- The horizontal derivative of a function is horizontal. -/
theorem contract_horizontalZero (h : F 0) : C.contract 0 (C.horizontalZero h) = 0 := by
  simp [horizontalZero, lieZero, C.contract_wedge_zero]

/-- The horizontal derivative anticommutes with the contraction. -/
theorem contract_horizontal (k : ℕ) (β : F (k + 2)) :
    C.contract (k + 2) (C.horizontal (k + 1) β) = -C.horizontal k (C.contract (k + 1) β) := by
  simp only [horizontal, lie, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    map_add, map_sub, C.contract_curv, C.contract_contract, C.contract_wedge_eq, map_zero]
  abel

/-- The contraction of the horizontal derivative of a one-form. -/
theorem contract_horizontal_one (β : F 1) :
    C.contract 1 (C.horizontal 0 β) = -C.horizontalZero (C.contract 0 β) := by
  simp only [horizontal, horizontalZero, lie, lieZero, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, map_add, map_sub, C.contract_curv_zero, C.contract_wedge_eq,
    show ∀ γ, C.contract 0 (C.contract 1 γ) = 0 from C.contract_contract 0, map_zero]
  abel

/-- The horizontal derivative anticommutes with the product with `η` on functions. -/
theorem horizontal_wedge_zero (h : F 0) :
    C.horizontal 0 (C.wedge 0 h) = -C.wedge 1 (C.horizontalZero h) := by
  have h1 := C.lie_wedge_zero h
  simp only [horizontal, horizontalZero, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, h1,
    C.d_wedge, C.wedge_wedge, C.contract_wedge_zero]
  abel

/-- The horizontal derivative anticommutes with the product with `η`. -/
theorem horizontal_wedge (k : ℕ) (β : F (k + 1)) :
    C.horizontal (k + 1) (C.wedge (k + 1) β) = -C.wedge (k + 2) (C.horizontal k β) := by
  have h1 := C.lie_wedge k β
  simp only [horizontal, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, h1,
    C.d_wedge, C.wedge_wedge, C.contract_wedge_eq, C.wedge_curv]
  abel

/-- The Lie derivative commutes with the derivative. -/
theorem lie_d (k : ℕ) (β : F (k + 1)) :
    C.lie (k + 1) (C.d (k + 1) β) = C.d (k + 1) (C.lie k β) := by
  simp only [lie, LinearMap.add_apply, LinearMap.comp_apply, map_add, C.contract_d_d]
  abel

/-- The symbol of the odd signature operator at `η`. -/
def symbol : F 1 × F 3 →ₗ[ℝ] F 1 × F 3 :=
  LinearMap.prod
    (C.star 2 1 ∘ₗ C.wedge 1 ∘ₗ LinearMap.fst ℝ _ _ -
      C.wedge 0 ∘ₗ C.star 3 0 ∘ₗ LinearMap.snd ℝ _ _)
    (C.wedge 2 ∘ₗ C.star 1 2 ∘ₗ LinearMap.fst ℝ _ _)

/-- The horizontal part `H` of the odd signature operator. -/
def horizontalPart : F 1 × F 3 →ₗ[ℝ] F 1 × F 3 :=
  LinearMap.prod
    (C.star 2 1 ∘ₗ C.horizontal 0 ∘ₗ LinearMap.fst ℝ _ _ -
      C.horizontalZero ∘ₗ C.star 3 0 ∘ₗ LinearMap.snd ℝ _ _)
    (C.horizontal 1 ∘ₗ C.star 1 2 ∘ₗ LinearMap.fst ℝ _ _)

/-- A three-form is determined by its contraction. -/
theorem eq_zero_of_contract_eq_zero {β : F 3} (h : C.contract 2 β = 0) : β = 0 := by
  rw [← C.wedge_contract_three β, h, map_zero]

/-- The star of `η ∧ β` for a one-form. -/
theorem star_wedge_one (β : F 1) :
    C.star 2 1 (C.wedge 1 β) = -C.contract 1 (C.star 1 2 β) := by
  rw [C.star_wedge 1 1 β rfl, pow_one, neg_one_smul]

/-- `η ∧ ⋆` is `⋆ ι` on a three-form. -/
theorem wedge_star_three (β : F 3) : C.wedge 0 (C.star 3 0 β) = C.star 2 1 (C.contract 2 β) := by
  rw [← C.star_star 1 2 (C.wedge 0 _) rfl, C.star_wedge 0 2 _ rfl, pow_zero, one_smul,
    C.star_star 3 0 β rfl]

/-- The star of `η ∧ ⋆` of a one-form. -/
theorem star_wedge_star_one (β : F 1) :
    C.star 3 0 (C.wedge 2 (C.star 1 2 β)) = C.contract 0 β := by
  rw [C.star_wedge 2 0 _ rfl, C.star_star 1 2 β rfl, neg_one_sq, one_smul]

/-- The star of `η ∧ ⋆` of a two-form. -/
theorem star_wedge_star_two (β : F 2) :
    C.star 2 1 (C.wedge 1 (C.star 2 1 β)) = -C.contract 1 β := by
  rw [C.star_wedge_one, C.star_star 2 1 β rfl]

/-- **The symbol squares to `-1`.** -/
theorem symbol_symbol (v : F 1 × F 3) : C.symbol (C.symbol v) = -v := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext ?_ ?_
  · simp only [symbol, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_sub, C.wedge_wedge, sub_zero,
      C.star_wedge_star_two, C.star_wedge_star_one, Prod.fst_neg]
    rw [C.contract_wedge_eq 0 a]
    abel
  · simp only [symbol, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, map_sub, C.star_star 2 1 _ rfl, C.wedge_wedge,
      zero_sub, Prod.snd_neg]
    rw [show C.star 1 2 (C.wedge 0 (C.star 3 0 b)) = C.contract 2 b by
      rw [C.wedge_star_three, C.star_star 2 1 _ rfl], C.wedge_contract_three]

/-- **The fibre part anticommutes with the horizontal part.** -/
theorem fibrePart_horizontalPart (v : F 1 × F 3) :
    C.symbol (C.horizontalPart v) + C.horizontalPart (C.symbol v) = 0 := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext ?_ ?_
  · simp only [symbol, horizontalPart, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_sub, Prod.fst_add,
      Prod.fst_zero, C.horizontal_wedge_zero, C.star_wedge_star_two,
      C.star_wedge_star_one, C.contract_horizontal_one, sub_neg_eq_add, neg_neg]
    rw [C.wedge_star_three, C.star_wedge_one a, C.contract_horizontal 0]
    have h : ∀ x, C.horizontal 0 (-x) = -C.horizontal 0 x := fun x => map_neg _ x
    simp only [map_neg, map_add, h]
    abel
  · simp only [symbol, horizontalPart, LinearMap.prod_apply, Function.prod_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_sub, Prod.snd_add,
      Prod.snd_zero, C.star_star 2 1 _ rfl, C.horizontal_wedge 0]
    have h1 : C.wedge 2 (C.star 1 2 (C.horizontalZero (C.star 3 0 b))) = 0 := by
      rw [← C.star_star 3 0 (C.wedge 2 _) rfl, C.star_wedge_star_one, C.contract_horizontalZero,
        map_zero]
    have h2 : C.horizontal 1 (C.star 1 2 (C.wedge 0 (C.star 3 0 b))) = 0 := by
      refine C.eq_zero_of_contract_eq_zero ?_
      rw [C.wedge_star_three, C.star_star 2 1 _ rfl, C.contract_horizontal 0,
        C.contract_contract, map_zero, neg_zero]
    rw [h1, h2]
    abel

/-- The Lie derivative of a pair. -/
def liePair : F 1 × F 3 →ₗ[ℝ] F 1 × F 3 :=
  LinearMap.prodMap (C.lie 0) (C.lie 2)

/-- The term of the curvature of the fibration. -/
def curvaturePart : F 1 × F 3 →ₗ[ℝ] F 1 × F 3 :=
  LinearMap.prod (C.star 2 1 ∘ₗ C.curv 0 ∘ₗ C.contract 0 ∘ₗ LinearMap.fst ℝ _ _)
    (C.curv 1 ∘ₗ C.contract 1 ∘ₗ C.star 1 2 ∘ₗ LinearMap.fst ℝ _ _)

/-- The odd signature operator of the metric with the fibre stretched by `ε`, carried to the
forms of the unstretched metric. -/
def stretchedSignature (ε : ℝ) : F 1 × F 3 →ₗ[ℝ] F 1 × F 3 :=
  LinearMap.prod
    (C.star 2 1 ∘ₗ C.stretch ε⁻¹ 1 ∘ₗ C.d 1 ∘ₗ C.stretch ε 0 ∘ₗ LinearMap.fst ℝ _ _ -
      C.stretch ε⁻¹ 0 ∘ₗ C.d 0 ∘ₗ C.star 3 0 ∘ₗ LinearMap.snd ℝ _ _)
    (C.stretch ε⁻¹ 2 ∘ₗ C.d 2 ∘ₗ C.stretch ε 1 ∘ₗ C.star 1 2 ∘ₗ LinearMap.fst ℝ _ _)

/-- The Lie derivative commutes with the star when it does so from one-forms to two-forms and
from three-forms to functions. -/
structure IsStarInvariant : Prop where
  lie_star_one : ∀ a, C.lie 1 (C.star 1 2 a) = C.star 1 2 (C.lie 0 a)
  lieZero_star : ∀ b, C.lieZero (C.star 3 0 b) = C.star 3 0 (C.lie 2 b)

variable {C}

/-- The Lie derivative commutes with the star on two-forms. -/
theorem IsStarInvariant.lie_star_two (hC : C.IsStarInvariant) (β : F 2) :
    C.lie 0 (C.star 2 1 β) = C.star 2 1 (C.lie 1 β) := by
  conv_rhs => rw [← C.star_star 2 1 β rfl, hC.lie_star_one, C.star_star 1 2 _ rfl]

/-- **The splitting of the stretched operator.** -/
theorem stretchedSignature_eq (hC : C.IsStarInvariant) (v : F 1 × F 3) {ε : ℝ} (hε : ε ≠ 0) :
    C.stretchedSignature ε v =
      ε⁻¹ • C.symbol (C.liePair v) + C.horizontalPart v + ε • C.curvaturePart v := by
  obtain ⟨a, b⟩ := v
  simp only [stretchedSignature, symbol, liePair, horizontalPart, curvaturePart,
    LinearMap.prod_apply, Function.prod_apply, LinearMap.prodMap_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, C.stretch_d_zero,
    C.stretch_d_stretch 0 _ hε, C.stretch_d_stretch 1 _ hε, hC.lie_star_one, hC.lieZero_star,
    map_add, map_smul, Prod.smul_mk, Prod.mk_add_mk, smul_sub]
  refine Prod.ext ?_ rfl
  abel_nf

/-- The Lie derivative commutes with the derivative of functions. -/
theorem lie_d_zero (h : F 0) : C.lie 0 (C.d 0 h) = C.d 0 (C.lieZero h) := by
  simp [lie, lieZero, C.contract_d_d_zero]

/-- The Lie derivative commutes with the product with `dη` on functions. -/
theorem lie_curv_zero (h : F 0) : C.lie 1 (C.curv 0 h) = C.curv 0 (C.lieZero h) := by
  rw [eq_add_of_sub_eq (C.d_wedge 0 h).symm, eq_add_of_sub_eq (C.d_wedge 0 (C.lieZero h)).symm,
    map_add, C.lie_d, C.lie_wedge_zero, C.lie_wedge, C.lie_d_zero]

/-- The Lie derivative commutes with the product with `dη`. -/
theorem lie_curv (k : ℕ) (β : F (k + 1)) :
    C.lie (k + 2) (C.curv (k + 1) β) = C.curv (k + 1) (C.lie k β) := by
  rw [eq_add_of_sub_eq (C.d_wedge (k + 1) β).symm,
    eq_add_of_sub_eq (C.d_wedge (k + 1) (C.lie k β)).symm,
    map_add, C.lie_d, C.lie_wedge, C.lie_wedge, C.lie_d]

/-- The Lie derivative commutes with the horizontal derivative. -/
theorem lie_horizontal (k : ℕ) (β : F (k + 1)) :
    C.lie (k + 1) (C.horizontal k β) = C.horizontal k (C.lie k β) := by
  have hc : C.lie (k + 1) (C.curv k (C.contract k β)) = C.curv k (C.contract k (C.lie k β)) := by
    cases k with
    | zero => rw [C.lie_curv_zero, C.lieZero_contract]
    | succ j => rw [C.lie_curv, C.lie_contract]
  simp only [horizontal, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, C.lie_d,
    C.lie_wedge, hc]

/-- The Lie derivative commutes with the horizontal derivative of functions. -/
theorem lie_horizontalZero (h : F 0) :
    C.lie 0 (C.horizontalZero h) = C.horizontalZero (C.lieZero h) := by
  simp only [horizontalZero, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, C.lie_wedge_zero,
    C.lie_d_zero]

/-- The Lie derivative commutes with the horizontal part. -/
theorem liePair_horizontalPart (hC : C.IsStarInvariant) (v : F 1 × F 3) :
    C.liePair (C.horizontalPart v) = C.horizontalPart (C.liePair v) := by
  obtain ⟨a, b⟩ := v
  simp only [liePair, horizontalPart, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.prodMap_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, map_sub, hC.lie_star_two, lie_horizontal, lie_horizontalZero,
    hC.lieZero_star, hC.lie_star_one]

/-- The operator `P`, the symbol times the Lie derivative, anticommutes with `H`. -/
theorem symbol_liePair_horizontalPart (hC : C.IsStarInvariant) (v : F 1 × F 3) :
    C.symbol (C.liePair (C.horizontalPart v)) + C.horizontalPart (C.symbol (C.liePair v)) = 0 := by
  rw [liePair_horizontalPart hC]
  exact C.fibrePart_horizontalPart _

end CircleCalculus

end Gauge
