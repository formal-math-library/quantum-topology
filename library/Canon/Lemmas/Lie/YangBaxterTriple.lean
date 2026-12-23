import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Mathlib.Tactic.Module

/-!
# The Yang-Baxter expression of three tensors

For three tensors `a`, `b`, `d` of `L ⊗ L`, placed in the legs `12`, `13` and `23`, the expression
`[a₁₂, b₁₃] + [a₁₂, d₂₃] + [b₁₃, d₂₃]` is trilinear in the legs.  For tensors `t + p c`, with `t`
antisymmetric and `c` symmetric and invariant, it only depends on the Yang-Baxter expression of
`t`, on the trivector `[c₁₂, c₁₃]` and on the three coefficients `p`.

## Main results

* `LieAlgebra.yangBaxterTriple_add_smul`: the expansion.
* `LieAlgebra.yangBaxterTriple_eq`: the value when `t + c` solves the classical Yang-Baxter
  equation.
-/

open TensorProduct

noncomputable section

namespace LieAlgebra

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `[a₁₂, b₁₃]`. -/
def legBracketOne : L ⊗[R] L →ₗ[R] L ⊗[R] L →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  TensorProduct.curry <| (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor (L ⊗[R] L) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap

/-- `[a₁₂, d₂₃]`. -/
def legBracketTwo : L ⊗[R] L →ₗ[R] L ⊗[R] L →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  TensorProduct.curry <|
    ((LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).rTensor L).lTensor L ∘ₗ
      (TensorProduct.assoc R L L L).symm.toLinearMap.lTensor L ∘ₗ
        (TensorProduct.assoc R L L (L ⊗[R] L)).toLinearMap

/-- `[b₁₃, d₂₃]`. -/
def legBracketThree : L ⊗[R] L →ₗ[R] L ⊗[R] L →ₗ[R] L ⊗[R] (L ⊗[R] L) :=
  TensorProduct.curry <| (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
    (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L).lTensor (L ⊗[R] L) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap

variable {R}

@[simp]
theorem legBracketOne_tmul (a b e f : L) :
    legBracketOne R (a ⊗ₜ b) (e ⊗ₜ f) = ⁅a, e⁆ ⊗ₜ[R] (b ⊗ₜ[R] f) := by
  simp [legBracketOne]

@[simp]
theorem legBracketTwo_tmul (a b e f : L) :
    legBracketTwo R (a ⊗ₜ b) (e ⊗ₜ f) = a ⊗ₜ[R] (⁅b, e⁆ ⊗ₜ[R] f) := by
  simp [legBracketTwo]

@[simp]
theorem legBracketThree_tmul (a b e f : L) :
    legBracketThree R (a ⊗ₜ b) (e ⊗ₜ f) = a ⊗ₜ[R] (e ⊗ₜ[R] ⁅b, f⁆) := by
  simp [legBracketThree]

variable (R) in
/-- `[a₁₂, b₁₃] + [a₁₂, d₂₃] + [b₁₃, d₂₃]`. -/
def yangBaxterTriple (a b d : L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) :=
  legBracketOne R a b + legBracketTwo R a d + legBracketThree R b d

/-- The Yang-Baxter expression is the triple one with three equal tensors. -/
theorem classicalYangBaxter_eq_triple (r : L ⊗[R] L) :
    classicalYangBaxter R r = yangBaxterTriple R r r r := by
  simp [classicalYangBaxter, yangBaxterTriple, legBracketOne, legBracketTwo, legBracketThree]

/-- The trivector of `c` is `[c₁₂, c₁₃]`. -/
theorem cartanTrivector_eq_legBracketOne (c : L ⊗[R] L) :
    cartanTrivector R c = legBracketOne R c c := by
  simp [cartanTrivector, legBracketOne]

/-- The trivector changes sign when its last two legs are exchanged. -/
theorem comm_legs_cartanTrivector (c : L ⊗[R] L) :
    (TensorProduct.comm R L L).toLinearMap.lTensor L (cartanTrivector R c) =
      -cartanTrivector R c := by
  have key : ∀ a b : L ⊗[R] L, (TensorProduct.comm R L L).toLinearMap.lTensor L
      (legBracketOne R a b) = -legBracketOne R b a := by
    intro a b
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | tmul e f =>
        rw [legBracketOne_tmul, legBracketOne_tmul, LinearMap.lTensor_tmul,
          LinearEquiv.coe_coe, TensorProduct.comm_tmul, ← lie_skew e x, TensorProduct.neg_tmul]
        simp
      | add b b' hb hb' =>
        simp only [map_add, LinearMap.add_apply, hb, hb', neg_add]
    | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', neg_add]
  rw [cartanTrivector_eq_legBracketOne, key]

variable {c : L ⊗[R] L}

/-- An invariant tensor commutes with a tensor seen in the legs `13 + 23`. -/
theorem legBracket_twelve (hc : ∀ x : L, ⁅x, c⁆ = 0) (t : L ⊗[R] L) :
    legBracketOne R c t + legBracketTwo R c t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' =>
    simp only [map_add]
    rw [add_add_add_comm, h, h', add_zero]
  | tmul x y =>
    have h : ∀ d : L ⊗[R] L, legBracketOne R d (x ⊗ₜ y) + legBracketTwo R d (x ⊗ₜ y) =
        -(TensorProduct.assoc R L L L (⁅x, d⁆ ⊗ₜ y)) := by
      intro d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [legBracketOne_tmul, legBracketTwo_tmul, TensorProduct.LieModule.lie_tmul_right,
          TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
          neg_add, ← TensorProduct.neg_tmul, ← TensorProduct.tmul_neg, ← TensorProduct.neg_tmul,
          lie_skew, lie_skew]
      | add d d' hd hd' =>
        simp only [map_add, LinearMap.add_apply, lie_add, TensorProduct.add_tmul, neg_add]
        rw [add_add_add_comm, hd, hd']
    rw [h, hc, TensorProduct.zero_tmul, map_zero, neg_zero]

/-- An invariant tensor commutes with a tensor seen in the legs `12 + 13`. -/
theorem legBracket_twentyThree (hc : ∀ x : L, ⁅x, c⁆ = 0) (t : L ⊗[R] L) :
    legBracketTwo R t c + legBracketThree R t c = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm, h, h', add_zero]
  | tmul x y =>
    have h : ∀ d : L ⊗[R] L, legBracketTwo R (x ⊗ₜ y) d + legBracketThree R (x ⊗ₜ y) d =
        x ⊗ₜ[R] ⁅y, d⁆ := by
      intro d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [legBracketTwo_tmul, legBracketThree_tmul, TensorProduct.LieModule.lie_tmul_right,
          TensorProduct.tmul_add]
      | add d d' hd hd' =>
        simp only [map_add, lie_add, TensorProduct.tmul_add]
        rw [add_add_add_comm, hd, hd']
    rw [h, hc, TensorProduct.tmul_zero]

/-- An invariant tensor commutes with an antisymmetric tensor seen in the legs `21 + 23`. -/
theorem legBracket_thirteen (hc : ∀ x : L, ⁅x, c⁆ = 0) {t : L ⊗[R] L}
    (ht : TensorProduct.comm R L L t = -t) :
    legBracketOne R t c + legBracketThree R c t = 0 := by
  have h : ∀ t : L ⊗[R] L,
      legBracketThree R c t - legBracketOne R (TensorProduct.comm R L L t) c = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' h h' =>
      simp only [map_add, LinearMap.add_apply]
      rw [add_sub_add_comm, h, h', add_zero]
    | tmul x y =>
      have h : ∀ d : L ⊗[R] L,
          legBracketThree R d (x ⊗ₜ y) - legBracketOne R (y ⊗ₜ x) d =
            -(TensorProduct.leftComm R L L L (x ⊗ₜ[R] ⁅y, d⁆)) := by
        intro d
        induction d using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [legBracketThree_tmul, legBracketOne_tmul,
            TensorProduct.LieModule.lie_tmul_right, TensorProduct.tmul_add, map_add,
            TensorProduct.leftComm_tmul]
          rw [← lie_skew b y, TensorProduct.tmul_neg, TensorProduct.tmul_neg]
          abel
        | add d d' hd hd' =>
          simp only [map_add, LinearMap.add_apply, lie_add, TensorProduct.tmul_add, neg_add]
          rw [add_sub_add_comm, hd, hd']
      rw [TensorProduct.comm_tmul, h, hc, TensorProduct.tmul_zero, map_zero, neg_zero]
  have h0 := h t
  rw [ht, map_neg, LinearMap.neg_apply, sub_neg_eq_add, add_comm] at h0
  exact h0

/-- The triple expression of `t + p c`, `t + q c`, `t + s c`. -/
theorem yangBaxterTriple_add_smul (hc : ∀ x : L, ⁅x, c⁆ = 0) {t : L ⊗[R] L}
    (ht : TensorProduct.comm R L L t = -t) (p q s : R) :
    yangBaxterTriple R (t + p • c) (t + q • c) (t + s • c) =
      classicalYangBaxter R t + (p * q - p * s + q * s) • cartanTrivector R c := by
  have h₁ := legBracket_twelve hc t
  have h₂ := legBracket_thirteen hc ht
  have h₃ := legBracket_twentyThree hc t
  have hcc : legBracketTwo R c c = -legBracketOne R c c :=
    eq_neg_of_add_eq_zero_right (legBracket_twelve hc c)
  have hcd : legBracketThree R c c = legBracketOne R c c := by
    rw [eq_neg_of_add_eq_zero_right (legBracket_twentyThree hc c), hcc, neg_neg]
  rw [classicalYangBaxter_eq_triple, cartanTrivector_eq_legBracketOne]
  simp only [yangBaxterTriple, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hcc, hcd, eq_neg_of_add_eq_zero_right h₁, eq_neg_of_add_eq_zero_right h₂,
    eq_neg_of_add_eq_zero_right h₃]
  module

/-- When `t + c` solves the classical Yang-Baxter equation, the triple expression of `t + p c`,
`t + q c`, `t + s c` is a multiple of the trivector of `c`. -/
theorem yangBaxterTriple_eq (hc : ∀ x : L, ⁅x, c⁆ = 0) {t : L ⊗[R] L}
    (ht : TensorProduct.comm R L L t = -t) (hr : IsClassicalYangBaxter R (t + c)) (p q s : R) :
    yangBaxterTriple R (t + p • c) (t + q • c) (t + s • c) =
      (p * q - p * s + q * s - 1) • cartanTrivector R c := by
  have h1 := yangBaxterTriple_add_smul hc ht 1 1 1
  rw [one_smul, ← classicalYangBaxter_eq_triple, hr] at h1
  rw [yangBaxterTriple_add_smul hc ht, eq_neg_of_add_eq_zero_left h1.symm]
  module

end LieAlgebra
