import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Tensors with four indices over a super vector space with a form

Let `V` be a super vector space with a homogeneous basis indexed by `I` and an even
supersymmetric non-degenerate form in normal shape: every basis vector `a` pairs with exactly one
basis vector `bar a`, with value `γ a`. The tensors with four indices are the functions
`I → I → I → I → K`. On them act the exchanges of two neighbouring places, with the sign of the
super vector space, and the operators that contract two neighbouring places with the form and
put the inverse form back in.

The file proves the relations between these operators that are needed to evaluate the operator
`H = A (s₂ - e₂)`, where `A` antisymmetrises the places `1, 2` and the places `3, 4`: on a tensor
`W` that is antisymmetric in `1, 2` and in `3, 4` and symmetric under the exchange of the two
pairs, `H` preserves the span of four tensors, and a cubic polynomial in `H` maps `W` to a
multiple of a fixed tensor. For the orthosymplectic Lie superalgebra, whose elements are the
antisymmetric tensors with two indices, `H` is the rung operator of the supertrace form.

## Main definitions

* `LieSuper.FormData`: the degrees of the basis vectors and the form.
* `LieSuper.FormData.s₁`, `s₂`, `s₃`: the exchanges of neighbouring places.
* `LieSuper.FormData.e₁`, `e₂`, `e₃`: contraction of two neighbouring places followed by
  insertion of the inverse form.
* `LieSuper.FormData.tau`: the exchange of the places `1, 2` with the places `3, 4`.
* `LieSuper.FormData.asym`: the operator `A`.
* `LieSuper.FormData.cas`: the tensor `Gi a d * Gi b c`, whose image under `A` is twice the
  Casimir tensor of the orthosymplectic Lie superalgebra.
* `LieSuper.FormData.ladder`: the operator `H`.

## Main results

* `LieSuper.FormData.ladder_cubic`: `(H - 1) (H + 2) (H + (δ - 4) / 2) W` is
  `(4 - δ) / 2` times the complete contraction of `W` times `A cas`.
* `LieSuper.FormData.ladder_cubic_symmetrized`: the same for `W = U + tau U`.
-/

open Finset

/- The relations between the operators are proved with one fixed list of rewriting rules, of
which every proof uses a part. -/
set_option linter.unusedSimpArgs false

namespace LieSuper

/-- An even supersymmetric non-degenerate form in normal shape on a super vector space with a
homogeneous basis indexed by `I`: the degrees `ε` of the basis vectors, an involution `bar` of
the indices that preserves the degree, and the values `γ a = ⟨a, bar a⟩`, which are `1` or `-1`
and satisfy `⟨bar a, a⟩ = (-1)^(ε a) ⟨a, bar a⟩`. All other pairings of basis vectors vanish. -/
structure FormData (K : Type*) [Field K] (I : Type*) where
  /-- The degrees of the basis vectors. -/
  ε : I → ZMod 2
  /-- The partner of a basis vector. -/
  bar : I → I
  /-- The value of the form on a basis vector and its partner. -/
  γ : I → K
  /-- The partner of the partner of a basis vector is the vector itself. -/
  bar_bar : ∀ a, bar (bar a) = a
  /-- A basis vector and its partner have the same degree. -/
  ε_bar : ∀ a, ε (bar a) = ε a
  /-- The value of the form on a basis vector and its partner squares to one. -/
  γ_mul_self : ∀ a, γ a * γ a = 1
  /-- Supersymmetry of the form: `⟨bar a, a⟩ = (-1)^(ε a) ⟨a, bar a⟩`. -/
  γ_bar : ∀ a, γ (bar a) = (if ε a = 1 then -1 else 1) * γ a

/-- The tensors with four indices. -/
abbrev Tensor₄ (K : Type*) (I : Type*) : Type _ := I → I → I → I → K

namespace FormData

variable {K : Type*} [Field K] {I : Type*} (F : FormData K I)

/-! ### Signs -/

/-- The sign of the exchange of two basis vectors: `-1` if both are odd. -/
def κ (a b : I) : K := if F.ε a = 1 ∧ F.ε b = 1 then -1 else 1

/-- The sign `(-1)^(ε a)` of a basis vector. -/
def sg (a : I) : K := if F.ε a = 1 then -1 else 1

/-- A degree is `0` or `1`. -/
theorem ε_cases (a : I) : F.ε a = 0 ∨ F.ε a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) _

attribute [simp] bar_bar ε_bar γ_mul_self

/-- The sign of the exchange of two basis vectors is symmetric in them. -/
theorem κ_comm (a b : I) : F.κ a b = F.κ b a := by
  simp only [κ, and_comm]

/-- The sign of the exchange of two basis vectors squares to one. -/
@[simp]
theorem κ_mul_self (a b : I) : F.κ a b * F.κ a b = 1 := by
  unfold κ; split_ifs <;> simp

/-- The square of the sign of the exchange of two basis vectors cancels in a product. -/
@[simp]
theorem κ_mul_self_mul (a b : I) (x : K) : F.κ a b * (F.κ a b * x) = x := by
  rw [← mul_assoc, κ_mul_self, one_mul]

/-- The square of the value of the form on a basis vector and its partner cancels in a product. -/
@[simp]
theorem γ_mul_self_mul (a : I) (x : K) : F.γ a * (F.γ a * x) = x := by
  rw [← mul_assoc, γ_mul_self, one_mul]

/-- The sign of the exchange of two basis vectors does not change when the first of them is replaced
by its partner. -/
@[simp]
theorem κ_bar_left (a b : I) : F.κ (F.bar a) b = F.κ a b := by
  simp [κ]

/-- The sign of the exchange of two basis vectors does not change when the second of them is
replaced by its partner. -/
@[simp]
theorem κ_bar_right (a b : I) : F.κ a (F.bar b) = F.κ a b := by
  simp [κ]

/-- The sign of the exchange of two basis vectors is `1` or `-1`. -/
theorem κ_cases (a b : I) : F.κ a b = 1 ∨ F.κ a b = -1 := by
  unfold κ; split_ifs <;> simp

/-- The sign of the exchange of a basis vector with itself is its sign `(-1)^(ε a)`. -/
theorem κ_self (a : I) : F.κ a a = F.sg a := by
  simp [κ, sg]

/-- The sign of a basis vector squares to one. -/
@[simp]
theorem sg_mul_self (a : I) : F.sg a * F.sg a = 1 := by
  unfold sg; split_ifs <;> simp

/-- A basis vector and its partner have the same sign. -/
@[simp]
theorem sg_bar (a : I) : F.sg (F.bar a) = F.sg a := by
  simp [sg]

/-- Supersymmetry of the form, written with the sign of the basis vector: `γ (bar a) = sg a * γ a`.
-/
theorem γ_bar' (a : I) : F.γ (F.bar a) = F.sg a * F.γ a :=
  F.γ_bar a

/-- The sign of the exchange of two basis vectors depends on the first of them only through its
degree. -/
theorem κ_eq_of_ε_eq {a a' : I} (h : F.ε a = F.ε a') (b : I) : F.κ a b = F.κ a' b := by
  simp [κ, h]

/-- The involution `bar` is injective. -/
theorem bar_inj {a b : I} : F.bar a = F.bar b ↔ a = b :=
  ⟨fun h => by simpa using congrArg F.bar h, fun h => h ▸ rfl⟩

/-- A basis vector `a` is the partner of `b` if and only if `b` is the partner of `a`. -/
theorem eq_bar_iff {a b : I} : a = F.bar b ↔ b = F.bar a :=
  ⟨fun h => by simp [h], fun h => by simp [h]⟩

/-- The involution `bar` as a permutation. -/
def barEquiv : I ≃ I := ⟨F.bar, F.bar, F.bar_bar, F.bar_bar⟩

/-- The permutation `barEquiv` sends a basis vector to its partner. -/
@[simp]
theorem barEquiv_apply (a : I) : F.barEquiv a = F.bar a := rfl

/-! ### The exchanges of neighbouring places -/

/-- The exchange of the places `1` and `2` of a tensor, with the sign of the exchange. -/
def s₁ : Tensor₄ K I →ₗ[K] Tensor₄ K I where
  toFun T := fun a b c d => F.κ a b * T b a c d
  map_add' T T' := by funext a b c d; simp [mul_add]
  map_smul' r T := by funext a b c d; simp [mul_left_comm]

/-- The exchange of the places `2` and `3` of a tensor, with the sign of the exchange. -/
def s₂ : Tensor₄ K I →ₗ[K] Tensor₄ K I where
  toFun T := fun a b c d => F.κ b c * T a c b d
  map_add' T T' := by funext a b c d; simp [mul_add]
  map_smul' r T := by funext a b c d; simp [mul_left_comm]

/-- The exchange of the places `3` and `4` of a tensor, with the sign of the exchange. -/
def s₃ : Tensor₄ K I →ₗ[K] Tensor₄ K I where
  toFun T := fun a b c d => F.κ c d * T a b d c
  map_add' T T' := by funext a b c d; simp [mul_add]
  map_smul' r T := by funext a b c d; simp [mul_left_comm]

/-- The entries of a tensor with the places `1` and `2` exchanged. -/
@[simp]
theorem s₁_apply (T : Tensor₄ K I) (a b c d : I) : F.s₁ T a b c d = F.κ a b * T b a c d := rfl

/-- The entries of a tensor with the places `2` and `3` exchanged. -/
@[simp]
theorem s₂_apply (T : Tensor₄ K I) (a b c d : I) : F.s₂ T a b c d = F.κ b c * T a c b d := rfl

/-- The entries of a tensor with the places `3` and `4` exchanged. -/
@[simp]
theorem s₃_apply (T : Tensor₄ K I) (a b c d : I) : F.s₃ T a b c d = F.κ c d * T a b d c := rfl

/-! ### Relations between the exchanges -/

/-- The exchange of the places `1` and `2` is an involution. -/
theorem s₁_s₁ (T : Tensor₄ K I) : F.s₁ (F.s₁ T) = T := by
  funext a b c d; simp [F.κ_comm b a]

/-- The exchange of the places `2` and `3` is an involution. -/
theorem s₂_s₂ (T : Tensor₄ K I) : F.s₂ (F.s₂ T) = T := by
  funext a b c d; simp [F.κ_comm c b]

/-- The exchange of the places `3` and `4` is an involution. -/
theorem s₃_s₃ (T : Tensor₄ K I) : F.s₃ (F.s₃ T) = T := by
  funext a b c d; simp [F.κ_comm d c]

/-- The exchange of the places `1, 2` commutes with the exchange of the places `3, 4`. -/
theorem s₁_s₃ (T : Tensor₄ K I) : F.s₁ (F.s₃ T) = F.s₃ (F.s₁ T) := by
  funext a b c d; simp; ring

/-- The braid relation between the exchanges of the places `1, 2` and of the places `2, 3`. -/
theorem s₂_s₁_s₂ (T : Tensor₄ K I) : F.s₂ (F.s₁ (F.s₂ T)) = F.s₁ (F.s₂ (F.s₁ T)) := by
  funext a b c d; simp; ring

/-- The braid relation between the exchanges of the places `2, 3` and of the places `3, 4`. -/
theorem s₂_s₃_s₂ (T : Tensor₄ K I) : F.s₂ (F.s₃ (F.s₂ T)) = F.s₃ (F.s₂ (F.s₃ T)) := by
  funext a b c d; simp; ring

variable [DecidableEq I]

/-- The entries of the inverse of the Gram matrix of the form. -/
def Gi (a b : I) : K := if b = F.bar a then F.γ (F.bar a) else 0

/-- The entries of the Gram matrix of the form. -/
def G (a b : I) : K := if b = F.bar a then F.γ a else 0

/-- The entry of the inverse Gram matrix at a basis vector and its partner. -/
theorem Gi_bar (a : I) : F.Gi a (F.bar a) = F.γ (F.bar a) := by simp [Gi]

/-- Supersymmetry of the inverse Gram matrix. -/
theorem Gi_symm (a b : I) : F.Gi b a = F.κ a b * F.Gi a b := by
  unfold Gi
  by_cases h : b = F.bar a
  · subst h
    simp only [bar_bar, if_true, κ_bar_right, κ_self, γ_bar']
    rw [← mul_assoc, sg_mul_self, one_mul]
  · have h' : ¬ a = F.bar b := fun h' => h (F.eq_bar_iff.1 h')
    simp [h, h']

/-- Supersymmetry of the inverse Gram matrix, solved for the entry `Gi a b`. -/
theorem κ_mul_Gi_symm (a b : I) : F.κ a b * F.Gi b a = F.Gi a b := by
  rw [Gi_symm, κ_mul_self_mul]

/-- On the support of the inverse Gram matrix the two indices have the same degree. -/
theorem Gi_mul_κ (a b x : I) : F.Gi a b * F.κ b x = F.Gi a b * F.κ a x := by
  unfold Gi
  by_cases h : b = F.bar a
  · subst h; simp
  · simp [h]

/-- On the support of the inverse Gram matrix the two indices have the same degree: the form of
`Gi_mul_κ` with the arguments of the sign exchanged. -/
theorem Gi_mul_κ' (a b x : I) : F.Gi a b * F.κ x b = F.Gi a b * F.κ x a := by
  rw [κ_comm, Gi_mul_κ, κ_comm]


/-! ### The contractions -/

variable [Fintype I]

/-- Contraction of the places `1` and `2` with the form, followed by insertion of the inverse
form at these places. -/
def e₁ : Tensor₄ K I →ₗ[K] Tensor₄ K I where
  toFun T := fun a b c d => F.Gi a b * ∑ q, F.γ q * T q (F.bar q) c d
  map_add' T T' := by funext a b c d; simp [mul_add, sum_add_distrib]
  map_smul' r T := by
    funext a b c d
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun q _ => by ring

/-- Contraction of the places `2` and `3` with the form, followed by insertion of the inverse
form at these places. -/
def e₂ : Tensor₄ K I →ₗ[K] Tensor₄ K I where
  toFun T := fun a b c d => F.Gi b c * ∑ q, F.γ q * T a q (F.bar q) d
  map_add' T T' := by funext a b c d; simp [mul_add, sum_add_distrib]
  map_smul' r T := by
    funext a b c d
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun q _ => by ring

/-- Contraction of the places `3` and `4` with the form, followed by insertion of the inverse
form at these places. -/
def e₃ : Tensor₄ K I →ₗ[K] Tensor₄ K I where
  toFun T := fun a b c d => F.Gi c d * ∑ q, F.γ q * T a b q (F.bar q)
  map_add' T T' := by funext a b c d; simp [mul_add, sum_add_distrib]
  map_smul' r T := by
    funext a b c d
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun q _ => by ring

/-- The entries of a tensor after contraction of the places `1` and `2` and insertion of the inverse
form. -/
@[simp]
theorem e₁_apply (T : Tensor₄ K I) (a b c d : I) :
    F.e₁ T a b c d = F.Gi a b * ∑ q, F.γ q * T q (F.bar q) c d := rfl

/-- The entries of a tensor after contraction of the places `2` and `3` and insertion of the inverse
form. -/
@[simp]
theorem e₂_apply (T : Tensor₄ K I) (a b c d : I) :
    F.e₂ T a b c d = F.Gi b c * ∑ q, F.γ q * T a q (F.bar q) d := rfl

/-- The entries of a tensor after contraction of the places `3` and `4` and insertion of the inverse
form. -/
@[simp]
theorem e₃_apply (T : Tensor₄ K I) (a b c d : I) :
    F.e₃ T a b c d = F.Gi c d * ∑ q, F.γ q * T a b q (F.bar q) := rfl

/-- The value of a closed loop: the superdimension, the number of even basis vectors minus the
number of odd ones. -/
def δ : K := ∑ q, F.γ q * F.Gi q (F.bar q)

/-- The complete contraction of a tensor: the places `1, 4` and the places `2, 3` are contracted
with the form. -/
def contr (T : Tensor₄ K I) : K := ∑ q, F.γ q * ∑ r, F.γ r * T q r (F.bar r) (F.bar q)

/-- The tensor `Gi a d * Gi b c`: the inverse form at the places `1, 4` and at the places
`2, 3`. -/
def cas : Tensor₄ K I := fun a b c d => F.Gi a d * F.Gi b c

omit [Fintype I] in
/-- The entries of the tensor `cas`. -/
theorem cas_apply (a b c d : I) : F.cas a b c d = F.Gi a d * F.Gi b c := rfl

/-! ### Relations with one contraction -/

omit [DecidableEq I] in
/-- In a contraction with the form the two contracted places may be exchanged, with the sign of the
exchange: the sum over `q` of `γ q * κ q (bar q) * f (bar q) q` is the sum of `γ q * f q (bar q)`.
-/
theorem sum_γ_bar (f : I → I → K) :
    ∑ q, F.γ q * (F.κ q (F.bar q) * f (F.bar q) q) = ∑ q, F.γ q * f q (F.bar q) := by
  rw [← Equiv.sum_comp F.barEquiv (fun q => F.γ q * f q (F.bar q))]
  refine sum_congr rfl fun q _ => ?_
  simp only [barEquiv_apply, bar_bar, κ_bar_right, κ_self, γ_bar']
  ring

/-- The contraction of the places `2, 3` absorbs an exchange of these places made before it. -/
theorem e₂_s₂ (T : Tensor₄ K I) : F.e₂ (F.s₂ T) = F.e₂ T := by
  funext a b c d
  simp only [e₂_apply, s₂_apply]
  rw [F.sum_γ_bar fun x y => T a x y d]

/-- The contraction of the places `2, 3` absorbs an exchange of these places made after it. -/
theorem s₂_e₂ (T : Tensor₄ K I) : F.s₂ (F.e₂ T) = F.e₂ T := by
  funext a b c d
  simp only [e₂_apply, s₂_apply]
  rw [← mul_assoc, κ_mul_Gi_symm]

/-- The contraction of the places `1, 2` absorbs an exchange of these places made before it. -/
theorem e₁_s₁ (T : Tensor₄ K I) : F.e₁ (F.s₁ T) = F.e₁ T := by
  funext a b c d
  simp only [e₁_apply, s₁_apply]
  rw [F.sum_γ_bar fun x y => T x y c d]

/-- The contraction of the places `1, 2` absorbs an exchange of these places made after it. -/
theorem s₁_e₁ (T : Tensor₄ K I) : F.s₁ (F.e₁ T) = F.e₁ T := by
  funext a b c d
  simp only [e₁_apply, s₁_apply]
  rw [← mul_assoc, κ_mul_Gi_symm]

/-- The contraction of the places `3, 4` absorbs an exchange of these places made before it. -/
theorem e₃_s₃ (T : Tensor₄ K I) : F.e₃ (F.s₃ T) = F.e₃ T := by
  funext a b c d
  simp only [e₃_apply, s₃_apply]
  rw [F.sum_γ_bar fun x y => T a b x y]

/-- The contraction of the places `3, 4` absorbs an exchange of these places made after it. -/
theorem s₃_e₃ (T : Tensor₄ K I) : F.s₃ (F.e₃ T) = F.e₃ T := by
  funext a b c d
  simp only [e₃_apply, s₃_apply]
  rw [← mul_assoc, κ_mul_Gi_symm]

/-- A closed loop has the value `δ`: the contraction of the places `2, 3` made twice is `δ` times
the contraction. -/
theorem e₂_e₂ (T : Tensor₄ K I) : F.e₂ (F.e₂ T) = F.δ • F.e₂ T := by
  funext a b c d
  simp only [e₂_apply, Pi.smul_apply, smul_eq_mul, δ]
  have h : ∀ q, F.γ q * (F.Gi q (F.bar q) * ∑ r, F.γ r * T a r (F.bar r) d) =
      F.γ q * F.Gi q (F.bar q) * ∑ r, F.γ r * T a r (F.bar r) d := fun q => by ring
  simp only [h, ← sum_mul]
  ring


omit [DecidableEq I] [Fintype I] in
/-- The value of the form on a basis vector and its partner is `1` or `-1`. -/
theorem γ_cases (a : I) : F.γ a = 1 ∨ F.γ a = -1 := by
  have h' : (F.γ a - 1) * (F.γ a + 1) = 0 := by linear_combination F.γ_mul_self a
  rcases mul_eq_zero.1 h' with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- A sum over the basis in which only the partner of `d` contributes, the condition being `bar q =
d`. -/
theorem sum_ite_bar_eq (d : I) (f : I → K) :
    ∑ q, (if F.bar q = d then f q else 0) = f (F.bar d) := by
  have h : ∀ q, F.bar q = d ↔ q = F.bar d :=
    fun q => ⟨fun h => by simp [← h], fun h => by simp [h]⟩
  simp [h]

/-- A sum over the basis in which only the partner of `d` contributes, the condition being `d = bar
q`. -/
theorem sum_ite_eq_bar (d : I) (f : I → K) :
    ∑ q, (if d = F.bar q then f q else 0) = f (F.bar d) := by
  have h : ∀ q, d = F.bar q ↔ q = F.bar d :=
    fun q => ⟨fun h => by simp [h], fun h => by simp [h]⟩
  simp [h]

/-- The relation `e₂ s₁ e₂ = e₂`. -/
theorem e₂_s₁_e₂ (T : Tensor₄ K I) : F.e₂ (F.s₁ (F.e₂ T)) = F.e₂ T := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs
  · rcases F.ε_cases a with h | h <;> rcases F.γ_cases a with g | g <;>
      simp [κ, sg, γ_bar', h, g]
  · rfl

/-- The relation `e₂ s₃ e₂ = e₂`. -/
theorem e₂_s₃_e₂ (T : Tensor₄ K I) : F.e₂ (F.s₃ (F.e₂ T)) = F.e₂ T := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs
  · rcases F.ε_cases d with h | h <;> rcases F.γ_cases d with g | g <;>
      simp [κ, sg, γ_bar', h, g]
  · rfl

/-- The relation `e₂ s₁ s₂ = e₂ e₁`. -/
theorem e₂_s₁_s₂ (T : Tensor₄ K I) : F.e₂ (F.s₁ (F.s₂ T)) = F.e₂ (F.e₁ T) := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs
  · rcases F.ε_cases a with h | h <;> rcases F.γ_cases a with g | g <;>
      simp [sg, γ_bar', h, g]
  · rfl

/-- The relation `e₂ s₃ s₂ = e₂ e₃`. -/
theorem e₂_s₃_s₂ (T : Tensor₄ K I) : F.e₂ (F.s₃ (F.s₂ T)) = F.e₂ (F.e₃ T) := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs
  · rcases F.γ_cases d with g | g <;> simp [g]
  · rfl

/-- The relation `s₂ s₁ e₂ = e₁ e₂`. -/
theorem s₂_s₁_e₂ (T : Tensor₄ K I) : F.s₂ (F.s₁ (F.e₂ T)) = F.e₁ (F.e₂ T) := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs with h
  · subst h; simp
  · rfl

/-- The relation `s₂ s₃ e₂ = e₃ e₂`. -/
theorem s₂_s₃_e₂ (T : Tensor₄ K I) : F.s₂ (F.s₃ (F.e₂ T)) = F.e₃ (F.e₂ T) := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs with h
  · subst h; simp [F.κ_comm b c]
  · rfl

/-- Two contractions at the places `2, 3` with the exchanges of `1, 2` and of `3, 4` in between
contract the tensor completely. -/
theorem e₂_s₁_s₃_e₂ (T : Tensor₄ K I) : F.e₂ (F.s₁ (F.s₃ (F.e₂ T))) = F.contr T • F.cas := by
  funext a b c d
  simp only [contr]
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs with h h'
  · subst h h'
    simp only [κ_bar_right, fun x => F.κ_comm x a, κ_mul_self_mul]
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  · simp
  · simp

/-- The contraction at the places `2, 3`, moved to the places `1, 4` and back. -/
theorem s₂_s₁_s₃_e₂ (T : Tensor₄ K I) :
    F.s₂ (F.s₁ (F.s₃ (F.e₂ T))) =
      F.s₁ (F.s₃ (F.e₂ (F.s₃ (F.s₁ (F.s₂ (F.s₁ (F.s₃ (F.s₂ T)))))))) := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  have h : ∀ x, F.γ x * (F.κ x c * (F.κ b x * (F.κ b c * (F.κ x c * (F.κ b x *
      (F.κ x x * T c (F.bar x) x b)))))) =
      F.κ b c * (F.γ x * (F.κ x (F.bar x) * T c (F.bar x) x b)) := by
    intro x
    rcases F.κ_cases x c with h | h <;> rcases F.κ_cases b x with h' | h' <;>
      simp [h, h'] <;> ring
  simp only [h, ← mul_sum, F.sum_γ_bar fun x y => T c x y b]
  split_ifs with h'
  · subst h'
    simp only [κ_bar_right]
    rw [F.κ_comm b a, F.κ_comm c a]
    ring
  · rfl

/-! ### The tensor `cas` -/

omit [Fintype I] in
/-- The tensor `cas` is invariant under the exchange of the places `2, 3`. -/
theorem s₂_cas : F.s₂ F.cas = F.cas := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  by_cases h : c = F.bar b
  · subst h
    simp only [bar_bar, if_true, κ_bar_right, κ_self, γ_bar']
    split_ifs <;> ring
  · have h2 : ¬ b = F.bar c := fun e => h (F.eq_bar_iff.1 e)
    simp [h, h2]

omit [Fintype I] in
/-- The tensor `cas` is invariant under the exchange of the places `1, 2` together with that of the
places `3, 4`. -/
theorem s₁_s₃_cas : F.s₁ (F.s₃ F.cas) = F.cas := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs with h h'
  · subst h h'
    simp only [κ_bar_left, κ_bar_right, F.κ_comm b a, κ_mul_self_mul]
    ring
  · rfl
  · rfl
  · rfl

omit [Fintype I] in
/-- The tensor `s₂ s₁ cas` is invariant under the exchange of the places `1, 2`. -/
theorem s₁_s₂_s₁_cas : F.s₁ (F.s₂ (F.s₁ F.cas)) = F.s₂ (F.s₁ F.cas) := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  by_cases h : b = F.bar a
  · subst h
    simp only [bar_bar, if_true, κ_bar_left, κ_bar_right, κ_self, γ_bar']
    split_ifs <;> ring
  · have h2 : ¬ a = F.bar b := fun e => h (F.eq_bar_iff.1 e)
    simp [h, h2]

omit [Fintype I] in
/-- The tensor `s₂ s₃ cas` is invariant under the exchange of the places `3, 4`. -/
theorem s₃_s₂_s₃_cas : F.s₃ (F.s₂ (F.s₃ F.cas)) = F.s₂ (F.s₃ F.cas) := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  by_cases h : d = F.bar c
  · subst h
    simp only [bar_bar, if_true, κ_bar_right, κ_self, γ_bar']
    split_ifs <;> ring
  · have h2 : ¬ c = F.bar d := fun e => h (F.eq_bar_iff.1 e)
    simp [h, h2]

/-- The contraction of the places `2, 3` of the tensor `cas` closes a loop: `e₂ cas = δ • cas`. -/
theorem e₂_cas : F.e₂ F.cas = F.δ • F.cas := by
  funext a b c d
  simp only [δ]
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs with h h'
  · rw [mul_sum, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  · simp
  · rfl

/-- The relation `e₂ s₁ cas = cas`. -/
theorem e₂_s₁_cas : F.e₂ (F.s₁ F.cas) = F.cas := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  split_ifs with h h'
  · subst h h'
    rcases F.ε_cases a with h | h <;> rcases F.γ_cases a with g | g <;>
      simp [κ, sg, γ_bar', h, g] <;> split_ifs <;> ring
  · rfl
  · rfl
  · rfl

/-- The relation `e₂ s₃ cas = cas`. -/
theorem e₂_s₃_cas : F.e₂ (F.s₃ F.cas) = F.cas := by
  funext a b c d
  simp only [e₁_apply, e₂_apply, e₃_apply, s₁_apply, s₂_apply, s₃_apply, Gi, mul_ite, ite_mul,
    mul_zero, zero_mul, bar_bar, bar_inj, Finset.sum_ite_eq, Finset.sum_ite_eq', sum_ite_bar_eq,
    sum_ite_eq_bar, Finset.mem_univ, if_true, κ_bar_left, κ_bar_right, ε_bar,
    Finset.sum_const_zero, κ_mul_self_mul, Pi.smul_apply, smul_eq_mul, cas_apply]
  by_cases h : d = F.bar a
  · subst h
    simp only [bar_bar, if_true, κ_self, γ_bar']
    split_ifs <;> [skip; rfl]
    rcases F.ε_cases a with h | h <;> rcases F.γ_cases a with g | g <;>
      simp [sg, h, g] <;> split_ifs <;> ring
  · have h2 : ¬ F.bar d = a := fun e => h (by simp [← e])
    simp [h, h2]

/-! ### The exchange of the two pairs of places -/

/-- The exchange of the places `1, 2` with the places `3, 4`. -/
def tau : Tensor₄ K I →ₗ[K] Tensor₄ K I := F.s₂ ∘ₗ F.s₁ ∘ₗ F.s₃ ∘ₗ F.s₂

omit [DecidableEq I] [Fintype I] in
/-- The exchange of the two pairs of places as a product of four exchanges of neighbouring places.
-/
theorem tau_eq (T : Tensor₄ K I) : F.tau T = F.s₂ (F.s₁ (F.s₃ (F.s₂ T))) := rfl

omit [DecidableEq I] [Fintype I] in
/-- The entries of a tensor with the places `1, 2` exchanged with the places `3, 4`. -/
theorem tau_apply (T : Tensor₄ K I) (a b c d : I) :
    F.tau T a b c d = F.κ b c * (F.κ a c * (F.κ b d * (F.κ a d * T c d a b))) := by
  simp [tau_eq]

omit [DecidableEq I] [Fintype I] in
/-- The exchange of the two pairs of places is an involution. -/
theorem tau_tau (T : Tensor₄ K I) : F.tau (F.tau T) = T := by
  simp only [tau_eq, s₂_s₂, F.s₁_s₃ (F.s₁ _), s₁_s₁, s₃_s₃]

omit [DecidableEq I] [Fintype I] in
/-- The exchange of the two pairs of places carries the exchange of the places `3, 4` to that of the
places `1, 2`. -/
theorem s₁_tau (T : Tensor₄ K I) : F.s₁ (F.tau T) = F.tau (F.s₃ T) := by
  rw [tau_eq, tau_eq, ← F.s₂_s₃_s₂ T, F.s₂_s₁_s₂]

omit [DecidableEq I] [Fintype I] in
/-- The exchange of the two pairs of places carries the exchange of the places `1, 2` to that of the
places `3, 4`. -/
theorem s₃_tau (T : Tensor₄ K I) : F.s₃ (F.tau T) = F.tau (F.s₁ T) := by
  rw [tau_eq, tau_eq, F.s₁_s₃ (F.s₂ T), F.s₁_s₃ (F.s₂ (F.s₁ T)), ← F.s₂_s₁_s₂ T, F.s₂_s₃_s₂]

/-! ### The antisymmetriser -/

/-- The operator `A = (1/2) (1 - s₁) (1 - s₃)`, which antisymmetrises the places `1, 2` and the
places `3, 4`. -/
def asym : Tensor₄ K I →ₗ[K] Tensor₄ K I :=
  (2⁻¹ : K) • (LinearMap.id - F.s₁ - F.s₃ + F.s₁ ∘ₗ F.s₃)

omit [DecidableEq I] [Fintype I] in
/-- The operator `A` written out: `A T = (1/2) (T - s₁ T - s₃ T + s₁ s₃ T)`. -/
theorem asym_apply (T : Tensor₄ K I) :
    F.asym T = (2⁻¹ : K) • (T - F.s₁ T - F.s₃ T + F.s₁ (F.s₃ T)) := rfl

omit [DecidableEq I] [Fintype I] in
/-- The operator `A` changes sign when the places `1, 2` are exchanged first. -/
theorem asym_s₁ (T : Tensor₄ K I) : F.asym (F.s₁ T) = -F.asym T := by
  simp only [asym_apply, s₁_s₃, s₁_s₁]
  module

omit [DecidableEq I] [Fintype I] in
/-- The operator `A` changes sign when the places `3, 4` are exchanged first. -/
theorem asym_s₃ (T : Tensor₄ K I) : F.asym (F.s₃ T) = -F.asym T := by
  simp only [asym_apply, s₁_s₃, s₃_s₃]
  module

variable [CharZero K]

omit [DecidableEq I] [Fintype I] in
/-- The operator `A` vanishes on the tensors that are symmetric in the places `1, 2`. -/
theorem asym_eq_zero_of_s₁ {T : Tensor₄ K I} (h : F.s₁ T = T) : F.asym T = 0 := by
  have h1 := F.asym_s₁ T
  rw [h] at h1
  have h2 : (2 : K) • F.asym T = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [DecidableEq I] [Fintype I] in
/-- The operator `A` vanishes on the tensors that are symmetric in the places `3, 4`. -/
theorem asym_eq_zero_of_s₃ {T : Tensor₄ K I} (h : F.s₃ T = T) : F.asym T = 0 := by
  have h1 := F.asym_s₃ T
  rw [h] at h1
  have h2 : (2 : K) • F.asym T = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [DecidableEq I] [Fintype I] in
/-- On a tensor that is antisymmetric in the places `1, 2` and in the places `3, 4` the operator `A`
is multiplication by `2`. -/
theorem asym_of_antisymm {W : Tensor₄ K I} (h₁ : F.s₁ W = -W) (h₃ : F.s₃ W = -W) :
    F.asym W = (2 : K) • W := by
  simp only [asym_apply, h₁, h₃, LinearMap.map_neg]
  module

/-- The contraction of the places `1, 2` vanishes on a tensor that is antisymmetric in these places.
-/
theorem e₁_eq_zero {W : Tensor₄ K I} (h₁ : F.s₁ W = -W) : F.e₁ W = 0 := by
  have h1 := F.e₁_s₁ W
  rw [h₁, LinearMap.map_neg] at h1
  have h2 : (2 : K) • F.e₁ W = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The contraction of the places `3, 4` vanishes on a tensor that is antisymmetric in these places.
-/
theorem e₃_eq_zero {W : Tensor₄ K I} (h₃ : F.s₃ W = -W) : F.e₃ W = 0 := by
  have h1 := F.e₃_s₃ W
  rw [h₃, LinearMap.map_neg] at h1
  have h2 : (2 : K) • F.e₃ W = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ### The four first-order evaluations -/

section Evaluation

variable {W : Tensor₄ K I} (h₁ : F.s₁ W = -W) (h₃ : F.s₃ W = -W) (hτ : F.tau W = W)

include h₁ h₃ hτ

omit [DecidableEq I] [Fintype I] in
/-- For a tensor `W` that is antisymmetric in the places `1, 2` and in the places `3, 4` and
symmetric under the exchange of the two pairs: `A s₂ A s₂ W = 2 W - A s₂ W`. -/
theorem asym_s₂_asym_s₂ :
    F.asym (F.s₂ (F.asym (F.s₂ W))) = (2 : K) • W - F.asym (F.s₂ W) := by
  rw [tau_eq] at hτ
  have e1 : F.s₂ (F.asym (F.s₂ W)) = (2⁻¹ : K) • (W - F.s₂ (F.s₁ (F.s₂ W)) -
      F.s₂ (F.s₃ (F.s₂ W)) + F.s₂ (F.s₁ (F.s₃ (F.s₂ W)))) := by
    rw [asym_apply]
    simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, s₂_s₂]
  rw [e1, hτ, s₂_s₁_s₂, s₂_s₃_s₂, h₁, h₃]
  simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, LinearMap.map_neg, asym_s₁, asym_s₃, F.asym_of_antisymm h₁ h₃]
  module

/-- For a tensor `W` that is antisymmetric in the places `1, 2` and in the places `3, 4` and
symmetric under the exchange of the two pairs: `e₂ A s₂ W = e₂ W`. -/
theorem e₂_asym_s₂ : F.e₂ (F.asym (F.s₂ W)) = F.e₂ W := by
  rw [tau_eq] at hτ
  have hτ' : F.s₁ (F.s₃ (F.s₂ W)) = F.s₂ W := by
    have h := congrArg F.s₂ hτ
    rwa [s₂_s₂] at h
  rw [asym_apply]
  simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, hτ', e₂_s₂, e₂_s₁_s₂, e₂_s₃_s₂, F.e₁_eq_zero h₁,
    F.e₃_eq_zero h₃, LinearMap.map_zero]
  module

/-- For a tensor `W` that is antisymmetric in the places `1, 2` and in the places `3, 4` and
symmetric under the exchange of the two pairs: `A s₂ A e₂ W = A e₂ W`. -/
theorem asym_s₂_asym_e₂ : F.asym (F.s₂ (F.asym (F.e₂ W))) = F.asym (F.e₂ W) := by
  rw [tau_eq] at hτ
  have e1 : F.s₂ (F.asym (F.e₂ W)) = (2⁻¹ : K) • (F.e₂ W - F.e₁ (F.e₂ W) -
      F.e₃ (F.e₂ W) + F.s₁ (F.s₃ (F.e₂ W))) := by
    rw [asym_apply]
    simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, s₂_e₂, s₂_s₁_e₂, s₂_s₃_e₂]
    rw [s₂_s₁_s₃_e₂, hτ, h₁, LinearMap.map_neg, h₃, neg_neg]
  rw [e1]
  simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, asym_s₁, asym_s₃,
    F.asym_eq_zero_of_s₁ (F.s₁_e₁ _), F.asym_eq_zero_of_s₃ (F.s₃_e₃ _)]
  module

end Evaluation

/-- For every tensor `T`: `e₂ A e₂ T = ((δ - 2) / 2) e₂ T + (1/2) (contr T) cas`. -/
theorem e₂_asym_e₂ (T : Tensor₄ K I) :
    F.e₂ (F.asym (F.e₂ T)) = ((F.δ - 2) / 2) • F.e₂ T + (2⁻¹ : K) • F.contr T • F.cas := by
  rw [asym_apply]
  simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, e₂_e₂, e₂_s₁_e₂, e₂_s₃_e₂, e₂_s₁_s₃_e₂]
  module

omit [Fintype I] in
/-- The relation `A s₂ A cas = A cas`. -/
theorem asym_s₂_asym_cas : F.asym (F.s₂ (F.asym F.cas)) = F.asym F.cas := by
  have e1 : F.s₂ (F.asym F.cas) = (2⁻¹ : K) • (F.cas - F.s₂ (F.s₁ F.cas) -
      F.s₂ (F.s₃ F.cas) + F.cas) := by
    rw [asym_apply]
    simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, s₂_cas, s₁_s₃_cas]
  rw [e1]
  simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, F.asym_eq_zero_of_s₁ F.s₁_s₂_s₁_cas,
    F.asym_eq_zero_of_s₃ F.s₃_s₂_s₃_cas]
  module

/-- The relation `e₂ A cas = (δ - 1) cas`. -/
theorem e₂_asym_cas : F.e₂ (F.asym F.cas) = (F.δ - 1) • F.cas := by
  rw [asym_apply]
  simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add, s₁_s₃_cas, e₂_cas, e₂_s₁_cas, e₂_s₃_cas]
  module

/-! ### The cubic relation -/

/-- The operator `H = A (s₂ - e₂)`. -/
def ladder : Tensor₄ K I →ₗ[K] Tensor₄ K I := F.asym ∘ₗ (F.s₂ - F.e₂)

omit [CharZero K] in
/-- The operator `H` written out: `H T = A s₂ T - A e₂ T`. -/
theorem ladder_apply (T : Tensor₄ K I) :
    F.ladder T = F.asym (F.s₂ T) - F.asym (F.e₂ T) := by
  rw [ladder, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.map_sub]

/-- The cubic relation: on a tensor `W` that is antisymmetric in the places `1, 2` and in the
places `3, 4` and symmetric under the exchange of the two pairs,
`(H - 1) (H + 2) (H + (δ - 4) / 2) W` is a multiple of the antisymmetrised tensor `cas`. -/
theorem ladder_cubic {W : Tensor₄ K I} (h₁ : F.s₁ W = -W) (h₃ : F.s₃ W = -W)
    (hτ : F.tau W = W) :
    F.ladder (F.ladder (F.ladder W)) + ((F.δ - 2) / 2) • F.ladder (F.ladder W) +
        ((F.δ - 8) / 2) • F.ladder W - (F.δ - 4) • W =
      ((4 - F.δ) / 2) • F.contr W • F.asym F.cas := by
  have hP : F.ladder (F.asym (F.s₂ W)) = (2 : K) • W - F.asym (F.s₂ W) - F.asym (F.e₂ W) := by
    rw [ladder_apply, F.asym_s₂_asym_s₂ h₁ h₃ hτ, F.e₂_asym_s₂ h₁ h₃ hτ]
  have hE : F.ladder (F.asym (F.e₂ W)) = -((F.δ - 4) / 2) • F.asym (F.e₂ W) -
      (2⁻¹ : K) • F.contr W • F.asym F.cas := by
    rw [ladder_apply, F.asym_s₂_asym_e₂ h₁ h₃ hτ, e₂_asym_e₂]
    simp only [LinearMap.map_add, LinearMap.map_smul]
    module
  have hX : F.ladder (F.asym F.cas) = -(F.δ - 2) • F.asym F.cas := by
    rw [ladder_apply, asym_s₂_asym_cas, e₂_asym_cas, LinearMap.map_smul]
    module
  have h1 : F.ladder W = F.asym (F.s₂ W) - F.asym (F.e₂ W) := F.ladder_apply W
  have h2 : F.ladder (F.ladder W) = (2 : K) • W - F.asym (F.s₂ W) - F.asym (F.e₂ W) +
      ((F.δ - 4) / 2) • F.asym (F.e₂ W) + (2⁻¹ : K) • F.contr W • F.asym F.cas := by
    rw [h1, LinearMap.map_sub, hP, hE]
    module
  have h3 : F.ladder (F.ladder (F.ladder W)) =
      (2 : K) • (F.asym (F.s₂ W) - F.asym (F.e₂ W)) -
        ((2 : K) • W - F.asym (F.s₂ W) - F.asym (F.e₂ W)) -
        (-((F.δ - 4) / 2) • F.asym (F.e₂ W) - (2⁻¹ : K) • F.contr W • F.asym F.cas) +
        ((F.δ - 4) / 2) • (-((F.δ - 4) / 2) • F.asym (F.e₂ W) -
          (2⁻¹ : K) • F.contr W • F.asym F.cas) +
        (2⁻¹ : K) • F.contr W • (-(F.δ - 2) • F.asym F.cas) := by
    rw [h2]
    simp only [LinearMap.map_add, LinearMap.map_sub, LinearMap.map_smul, hP, hE, hX, h1]
  rw [h3, h2, h1]
  module

/-- The cubic relation for the symmetrisation `U + tau U` of a tensor `U` that is antisymmetric
in the places `1, 2` and in the places `3, 4`. -/
theorem ladder_cubic_symmetrized {U : Tensor₄ K I} (h₁ : F.s₁ U = -U) (h₃ : F.s₃ U = -U) :
    F.ladder (F.ladder (F.ladder (U + F.tau U))) +
        ((F.δ - 2) / 2) • F.ladder (F.ladder (U + F.tau U)) +
        ((F.δ - 8) / 2) • F.ladder (U + F.tau U) - (F.δ - 4) • (U + F.tau U) =
      ((4 - F.δ) / 2) • F.contr (U + F.tau U) • F.asym F.cas := by
  refine F.ladder_cubic ?_ ?_ ?_
  · rw [LinearMap.map_add, s₁_tau, h₁, h₃, LinearMap.map_neg, neg_add]
  · rw [LinearMap.map_add, s₃_tau, h₁, h₃, LinearMap.map_neg, neg_add]
  · rw [LinearMap.map_add, tau_tau, add_comm]

end FormData

end LieSuper
