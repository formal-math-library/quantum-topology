import Canon.Lemmas.LieSuper.SuperSchur
import Canon.LieSuper.Supertrace
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The ladder operators and the rung operator of a metrized Lie superalgebra

Let `g` be a Lie superalgebra with a homogeneous basis `b`, metrized by a form `B`, and let
`d a` be the vectors dual to the basis, `B (b j) (d a) = δ j a`. The tensor of the ladder with
`k` rungs and three legs, Vogel's `x_k`, is read off from an operator on `g` built from the
adjoint action, and this operator is a partial supertrace of the `k`-th power of one operator on
`g ⊗ g`, the rung. This file holds the definitions; the lemmas are in the other files of this
directory.

## Main definitions

* `LieSuperalgebraB.ladderOp`: the operator `M_k(X) = ∑ str (X ∘ ad b a₁ ∘ ⋯ ∘ ad b a_k) •
  ad d a_k ∘ ⋯ ∘ ad d a₁` on `g`, for an endomorphism `X` of `g`.
* `LieSuperalgebraB.rung`: the operator `x ⊗ y ↦ ∑ c, (-1)^(|c| |x|) [d c, x] ⊗ [b c, y]` on
  `g ⊗ g`.
* `LieSuperalgebraB.superSwap`: the exchange of the two factors of `g ⊗ g` with its sign.
* `LieSuperalgebraB.casimirTensor`: the Casimir tensor `∑ c, d c ⊗ b c`.
* `LieSuperalgebraB.HasRungCubic`: a cubic polynomial in the rung maps the symmetric tensors to
  the multiples of the Casimir tensor.
* `LieSuperalgebraB.ladderConst`: the scalars by which the ladder operators act on `ad z` when
  the rung satisfies such a cubic relation.
* `LieSuperalgebraB.HasVogelParameters`: the Killing form is `2 (a + b + c)` times the form and
  the rung satisfies the cubic relation with roots `-a`, `-b`, `-c` and constant `a b c`.
* `LieSuperalgebraB.HasLadderValue`: the ladder operator with `k` rungs multiplies one nonzero
  bracket `[z, y]` with `z` even by a given scalar.
-/

noncomputable section

open TensorProduct

namespace LieSuperalgebraB

open Jacobi.Diagram

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ladder operator `M_k` of a Lie superalgebra `g` with a homogeneous basis `b` and a form
`B`, on an endomorphism `X` of the underlying space: `M_0(X)` is the supertrace of `X` times the
identity, and `M_(k+1)(X)` is the sum over the basis of `M_k(X ∘ ad (b a)) ∘ ad (d a)`, where
`d a` is dual to `b a`. So `M_k(X)` is the sum over `a₁, …, a_k` of
`str (X ∘ ad (b a₁) ∘ ⋯ ∘ ad (b a_k)) • ad (d a_k) ∘ ⋯ ∘ ad (d a₁)`, with no further sign. For
`X = ad z` this is the operator read off from the ladder with `k` rungs whose top leg carries
`z`. -/
def ladderOp (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) : ℕ → Module.End K L → Module.End K L
  | 0, X => g.supertrace X • LinearMap.id
  | k + 1, X => ∑ a, ladderOp g B b k (X ∘ₗ g.bracket (b.basis a)) ∘ₗ
      g.bracket (dualVec B b.basis a)

/-- The ladder of length `0` is a supertrace. -/
theorem ladderOp_zero (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) (X : Module.End K L) :
    ladderOp g B b 0 X = g.supertrace X • LinearMap.id := by
  rw [ladderOp]

/-- The rung operator of a Lie superalgebra `g` with a homogeneous basis `b` and a form `B`, on
`g ⊗ g`: it sends `x ⊗ y`, for homogeneous `x`, to the sum over the basis of
`(-1)^(|b c| |x|) [d c, x] ⊗ [b c, y]`, where `d c` is dual to `b c`. It is the action of the
Casimir tensor on `g ⊗ g` through the adjoint action on both factors. -/
def rung (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (b : g.HomogeneousBasis ι) :
    Module.End K (L ⊗[K] L) :=
  ∑ c, TensorProduct.map
    (g.bracket (dualVec B b.basis c) ∘ₗ g.parityOperator ^ (b.degree c).val)
    (g.bracket (b.basis c))

/-- The exchange of the two factors of `g ⊗ g` in the graded sense: it sends `x ⊗ y` to
`(-1)^(|x| |y|) y ⊗ x` for homogeneous `x` and `y`. -/
def superSwap (g : LieSuperalgebraB K L) : Module.End K (L ⊗[K] L) :=
  (TensorProduct.comm K L L).toLinearMap ∘ₗ
    (LinearMap.id - (2 : K) • TensorProduct.map ((g.part 1).projection (g.part 0) g.isCompl.symm)
      ((g.part 1).projection (g.part 0) g.isCompl.symm))

/-- The Casimir tensor `∑ c, d c ⊗ b c` of a form `B` in a basis `w`, where `d c` is dual to
`w c`. -/
def casimirTensor (B : LinearMap.BilinForm K L) (w : Module.Basis ι K L) : L ⊗[K] L :=
  ∑ c, dualVec B w c ⊗ₜ[K] w c

/-- The rung operator `H` of `g` satisfies a cubic relation on the symmetric tensors with
coefficients `e₁`, `e₂`, `e₃` and constant `κ`:
`(H³ - e₁ H² + e₂ H - e₃) (x ⊗ y + (-1)^(|x| |y|) y ⊗ x) = 2 κ B(x, y) Ω` for all `x` and `y`,
where `Ω` is the Casimir tensor. -/
def HasRungCubic (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) (e₁ e₂ e₃ κ : K) : Prop :=
  ∀ x y : L, (rung g B b ^ 3 - e₁ • rung g B b ^ 2 + e₂ • rung g B b - e₃ • 1 :
      Module.End K (L ⊗[K] L)) (x ⊗ₜ[K] y + superSwap g (x ⊗ₜ[K] y)) =
    (2 * κ * B x y) • casimirTensor B b.basis

/-- The symmetric part of the scalars `ladderConst`: the solution of the recursion
`s (k + 3) = e₁ s (k + 2) - e₂ s (k + 1) + e₃ s k - κ (-2 t)^k` with `s 0 = 1 / 2`,
`s 1 = 3 t / 2` and `s 2 = - t² / 2`. -/
def ladderSym (t e₁ e₂ e₃ κ : K) : ℕ → K
  | 0 => 1 / 2
  | 1 => 3 * t / 2
  | 2 => -t ^ 2 / 2
  | k + 3 => e₁ * ladderSym t e₁ e₂ e₃ κ (k + 2) - e₂ * ladderSym t e₁ e₂ e₃ κ (k + 1) +
      e₃ * ladderSym t e₁ e₂ e₃ κ k - κ * (-2 * t) ^ k

/-- The scalar by which the ladder operator with `k` rungs acts on `ad z`, for a metrized Lie
superalgebra whose Killing form is `2 t` times the form and whose rung satisfies the cubic
relation with coefficients `e₁`, `e₂`, `e₃` and constant `κ`: it is
`(-1)^(k+1) (s k - (-t)^k / 2)` for the solution `s` of the recursion `ladderSym`. On a simple
Lie superalgebra it is the value of the character at Vogel's `x_k`. -/
def ladderConst (t e₁ e₂ e₃ κ : K) (k : ℕ) : K :=
  (-1) ^ (k + 1) * (ladderSym t e₁ e₂ e₃ κ k - (-t) ^ k / 2)

/-- The Lie superalgebra `g` with the form `B` has **Vogel parameters** `a`, `b`, `c`: its
Killing form `str (ad x ∘ ad y)` is `2 (a + b + c)` times `B`, and in some homogeneous basis its
rung operator `H` satisfies `(H + a) (H + b) (H + c) (x ⊗ y ± y ⊗ x) = 2 a b c B(x, y) Ω` on the
symmetric tensors. The parameters are determined up to order by this only when the three
eigenvalues occur. -/
def HasVogelParameters (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (a b c : K) :
    Prop :=
  (∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * (a + b + c) * B x y) ∧
    ∃ (n : ℕ) (w : g.HomogeneousBasis (Fin n)),
      g.HasRungCubic B w (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c)) (a * b * c)

/-- The ladder operator with `k` rungs of the Lie superalgebra `g` with the form `B`, in some
homogeneous basis, multiplies one nonzero bracket `[z, y]` with `z` even by the scalar `c`:
`M_k(ad z) y = c [z, y]`. For a simple `g` over an algebraically closed field this determines
the character of Vogel's `x_k`. -/
def HasLadderValue (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (k : ℕ) (c : K) :
    Prop :=
  ∃ (n : ℕ) (w : g.HomogeneousBasis (Fin n)) (z y : L), z ∈ g.part 0 ∧ g.bracket z y ≠ 0 ∧
    ladderOp g B w k (g.bracket z) y = c • g.bracket z y

end LieSuperalgebraB
