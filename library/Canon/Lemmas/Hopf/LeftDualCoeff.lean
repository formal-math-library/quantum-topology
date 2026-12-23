/-
Contraction of the first leg of a two-tensor, and the action of a two-tensor on the tensor
product of a dual representation with a representation, evaluated against a vector.
-/
import Canon.Hopf.FDRep
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.Hopf.Contraction
import Canon.Lemmas.Hopf.CyclicThreeFactorizable
import Canon.Lemmas.Hopf.RMatrixExamples
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Coefficients of two-tensors against a dual representation

Let `A` be a Hopf algebra over a field `k` with antipode `S`, and let `T` be a linear map that
is a two-sided inverse of `S`. The dual `V*` of a representation `V` carries the action
`(a w) x = w (T a • x)` of `Hopf.leftDualRep`.

* `Hopf.lid_rTensor_sum_tmul`, `Hopf.lid_rTensor_mem_span`, `Hopf.apply_lid_rTensor`,
  `Hopf.lid_rTensor_comm`: contraction `(f ⊗ id)(Q)` of the first leg of a two-tensor against a
  linear form.
* `Hopf.lid_eval_rTensor_extTensorRep`: the action of a two-tensor `Q` on `V* ⊗ X`, followed by
  evaluation of a vector `v` against the first factor, is the action on `X` of the contraction
  of the first leg of `Q` against `a ↦ w (T a • v)`.
* `Hopf.lid_contractFlip_rTensor_assoc_symm`: evaluating `V ⊗ V* → k` on the first two factors
  of `v ⊗ t`.
* `Hopf.CyclicThree.charRep`: the character `g ↦ ζ` of the group of order three as a
  representation of its group algebra, and the contractions of the R-matrix of that group
  against linear forms with the values of a character.
* `Hopf.CyclicTwo.signRep`: the sign character of the group of order two as a representation of
  its group algebra, and the contraction of its triangular R-matrix against the sign.
-/

open TensorProduct HopfAlgebra

namespace Hopf

section Contraction

variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

/-- Contraction of the first leg of a sum of pure tensors: `(f ⊗ id)(∑ aᵢ ⊗ bᵢ) = ∑ f(aᵢ) bᵢ`. -/
theorem lid_rTensor_sum_tmul {ι : Type*} (f : Module.Dual k A) (s : Finset ι) (a b : ι → A) :
    TensorProduct.lid k A (f.rTensor A (∑ i ∈ s, a i ⊗ₜ[k] b i)) = ∑ i ∈ s, f (a i) • b i := by
  simp [map_sum]

/-- Contraction of the first leg of a two-tensor is contraction of the second leg of its
flip. -/
theorem lid_rTensor_comm (f : Module.Dual k A) (Q : A ⊗[k] A) :
    TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A Q)) = contractSnd k Q f := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Contraction of the first leg lands in the span of the second legs. -/
theorem lid_rTensor_mem_span {ι : Type*} (f : Module.Dual k A) (s : Finset ι) (a b : ι → A) :
    TensorProduct.lid k A (f.rTensor A (∑ i ∈ s, a i ⊗ₜ[k] b i)) ∈
      Submodule.span k (b '' (s : Set ι)) := by
  rw [lid_rTensor_sum_tmul]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem b hi))

/-- The two contractions of a two-tensor are transposes of each other: both sides are
`(f ⊗ g)(Q)`. -/
theorem apply_lid_rTensor (f g : Module.Dual k A) (Q : A ⊗[k] A) :
    g (TensorProduct.lid k A (f.rTensor A Q)) = f (contractSnd k Q g) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

end Contraction

section LeftDual

variable {k A V X : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X] {T : A →ₗ[k] A}
  (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

/-- In the dual for an inverse `T` of the antipode, `(a w) x = w (T a • x)`. -/
theorem leftDualRep_apply_apply (ρ : A →ₐ[k] Module.End k V) (a : A) (w : Module.Dual k V)
    (x : V) : leftDualRep hT hT' ρ a w x = w (ρ (T a) x) := rfl

/-- The action of a two-tensor `Q` on `V* ⊗ X`, for the dual of `V` for an inverse `T` of the
antipode, followed by evaluation of `v` against the first factor, is the action on `X` of the
contraction of the first leg of `Q` against the linear form `a ↦ w (T a • v)`. -/
theorem lid_eval_rTensor_extTensorRep (ρ : A →ₐ[k] Module.End k V)
    (τ : A →ₐ[k] Module.End k X) (Q : A ⊗[k] A) (v : V) (w : Module.Dual k V) (x : X) :
    TensorProduct.lid k X ((Module.Dual.eval k V v).rTensor X
        (extTensorRep (leftDualRep hT hT' ρ) τ Q (w ⊗ₜ[k] x))) =
      τ (TensorProduct.lid k A
        ((w ∘ₗ LinearMap.applyₗ v ∘ₗ ρ.toLinearMap ∘ₗ T).rTensor A Q)) x := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [leftDualRep_apply_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- Evaluating `V ⊗ V* → k` on the first two factors of `v ⊗ t`, for `t` in `V* ⊗ X`, is
evaluating `v` against the first factor of `t`. -/
theorem lid_contractFlip_rTensor_assoc_symm (v : V) (t : Module.Dual k V ⊗[k] X) :
    TensorProduct.lid k X ((contractFlip k V).rTensor X
        ((TensorProduct.assoc k V (Module.Dual k V) X).symm (v ⊗ₜ[k] t))) =
      TensorProduct.lid k X ((Module.Dual.eval k V v).rTensor X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w x => simp [contractFlip_tmul]
  | add s t hs ht => simp only [tmul_add, map_add, hs, ht]

end LeftDual

namespace CyclicThree

section Contraction

variable {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A] [Invertible (3 : k)]

/-- For a root `ζ` of `X² + X + 1`, the tensor `⅓ ∑ ζ^(-2 a b) g^a ⊗ g^b` contracted in its
first leg against a linear form with the values `c`, `ζ⁻¹ c`, `ζ⁻² c` at `1`, `g`, `g²` is
`c g`. -/
theorem lid_rTensor_rMatrix_sq_of_inv {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (g : A)
    (f : Module.Dual k A) {c : k} (h1 : f 1 = c) (hg : f g = ζ ^ 2 * c)
    (hg2 : f (g ^ 2) = ζ * c) :
    TensorProduct.lid k A (f.rTensor A (rMatrix k (ζ ^ 2) g)) = c • g := by
  have e1 : f 1 + f g + f (g ^ 2) = 0 := by
    rw [h1, hg, hg2]; linear_combination c * hζ
  have e2 : f 1 + (ζ ^ 2) ^ 2 * f g + ζ ^ 2 * f (g ^ 2) = 3 * c := by
    rw [h1, hg, hg2]; linear_combination c * (ζ - 1) * (ζ ^ 3 + 2) * hζ
  have e3 : f 1 + ζ ^ 2 * f g + (ζ ^ 2) ^ 2 * f (g ^ 2) = 0 := by
    rw [h1, hg, hg2]; linear_combination c * (1 + (ζ + ζ ^ 2) * (ζ - 1)) * hζ
  rw [lid_rTensor_rMatrix, e1, e2, e3, zero_smul, zero_smul, zero_add, add_zero, smul_smul,
    invOf_mul_cancel_left]

/-- For a root `ζ` of `X² + X + 1`, the tensor `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` contracted in its first
leg against a linear form with the values `c`, `ζ⁻¹ c`, `ζ⁻² c` at `1`, `g`, `g²` is `c g²`. -/
theorem lid_rTensor_rMatrix_of_inv {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (g : A)
    (f : Module.Dual k A) {c : k} (h1 : f 1 = c) (hg : f g = ζ ^ 2 * c)
    (hg2 : f (g ^ 2) = ζ * c) :
    TensorProduct.lid k A (f.rTensor A (rMatrix k ζ g)) = c • g ^ 2 := by
  have e1 : f 1 + f g + f (g ^ 2) = 0 := by
    rw [h1, hg, hg2]; linear_combination c * hζ
  have e2 : f 1 + ζ ^ 2 * f g + ζ * f (g ^ 2) = 0 := by
    rw [h1, hg, hg2]; linear_combination c * (1 + ζ ^ 2 - ζ) * hζ
  have e3 : f 1 + ζ * f g + ζ ^ 2 * f (g ^ 2) = 3 * c := by
    rw [h1, hg, hg2]; linear_combination 2 * c * (ζ - 1) * hζ
  rw [lid_rTensor_rMatrix, e1, e2, e3, zero_smul, zero_smul, zero_add, zero_add, smul_smul,
    invOf_mul_cancel_left]

/-- For a root `ζ` of `X² + X + 1`, the tensor `⅓ ∑ ζ^(-2 a b) g^a ⊗ g^b` contracted in its
first leg against a linear form with the values `c`, `ζ c`, `ζ² c` at `1`, `g`, `g²` is
`c g²`. -/
theorem lid_rTensor_rMatrix_sq_of_char {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (g : A)
    (f : Module.Dual k A) {c : k} (h1 : f 1 = c) (hg : f g = ζ * c)
    (hg2 : f (g ^ 2) = ζ ^ 2 * c) :
    TensorProduct.lid k A (f.rTensor A (rMatrix k (ζ ^ 2) g)) = c • g ^ 2 := by
  have e1 : f 1 + f g + f (g ^ 2) = 0 := by
    rw [h1, hg, hg2]; linear_combination c * hζ
  have e2 : f 1 + (ζ ^ 2) ^ 2 * f g + ζ ^ 2 * f (g ^ 2) = 0 := by
    rw [h1, hg, hg2]; linear_combination c * (1 + ζ ^ 3 - ζ) * hζ
  have e3 : f 1 + ζ ^ 2 * f g + (ζ ^ 2) ^ 2 * f (g ^ 2) = 3 * c := by
    rw [h1, hg, hg2]; linear_combination c * (ζ - 1) * (ζ ^ 3 + 2) * hζ
  rw [lid_rTensor_rMatrix, e1, e2, e3, zero_smul, zero_smul, zero_add, zero_add, smul_smul,
    invOf_mul_cancel_left]

end Contraction

section GroupAlgebra

universe u

variable (K : Type u) [Field K] {ζ : K}

/-- A cube root of unity to the power `n mod 3`. -/
theorem pow_mod_three (hζ3 : ζ ^ 3 = 1) (n : ℕ) : ζ ^ (n % 3) = ζ ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hζ3, one_pow, mul_one]

/-- The character `g^a ↦ ζ^a` of the group of order three, for a cube root of unity `ζ`. -/
noncomputable def character (hζ3 : ζ ^ 3 = 1) : Multiplicative (ZMod 3) →* K where
  toFun a := ζ ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, pow_mod_three K hζ3, pow_add]

/-- The character `g ↦ ζ` of the group of order three as a one-dimensional representation of
its group algebra. -/
noncomputable abbrev charRep (hζ3 : ζ ^ 3 = 1) :
    FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))) where
  V := K
  ρ := (Algebra.lmul K K).comp
    (MonoidAlgebra.lift K K (Multiplicative (ZMod 3)) (character K hζ3))

/-- In the character representation the generator acts by `ζ`. -/
theorem charRep_ρ_gen (hζ3 : ζ ^ 3 = 1) (x : K) : (charRep K hζ3).ρ (gen K) x = ζ * x := by
  change (MonoidAlgebra.lift K K (Multiplicative (ZMod 3)) (character K hζ3)) (gen K) * x = _
  rw [gen, MonoidAlgebra.lift_of]
  change ζ ^ (1 : ZMod 3).val * x = _
  rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]

/-- In the character representation the square of the generator acts by `ζ²`. -/
theorem charRep_ρ_gen_sq (hζ3 : ζ ^ 3 = 1) (x : K) :
    (charRep K hζ3).ρ (gen K ^ 2) x = ζ ^ 2 * x := by
  rw [map_pow, sq, Module.End.mul_apply, charRep_ρ_gen, charRep_ρ_gen, sq, mul_assoc]

/-- A root of `X² + X + 1` is a cube root of unity. -/
theorem pow_three_eq_one_of_root (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

/-- The antipode of the generator of the group algebra of `ℤ/3` is its square. -/
theorem antipode_gen : antipode K (gen K) = gen K ^ 2 :=
  antipode_eq_sq (isGroupLikeElem_gen K) (gen_pow_three K)

/-- The antipode of the square of the generator of the group algebra of `ℤ/3` is the
generator. -/
theorem antipode_gen_sq : antipode K (gen K ^ 2) = gen K := by
  rw [sq, antipode_mul_antidistrib, antipode_gen, ← pow_add]
  calc gen K ^ (2 + 2) = gen K ^ 3 * gen K := by ring
    _ = gen K := by rw [gen_pow_three, one_mul]

/-- A left inverse of the antipode of the group algebra of `ℤ/3` sends the generator to its
square. -/
theorem antipodeInv_gen {T : MonoidAlgebra K (Multiplicative (ZMod 3)) →ₗ[K]
    MonoidAlgebra K (Multiplicative (ZMod 3))} (hT : ∀ a, T (antipode K a) = a) :
    T (gen K) = gen K ^ 2 := by
  have h := hT (gen K ^ 2)
  rwa [antipode_gen_sq] at h

/-- A left inverse of the antipode of the group algebra of `ℤ/3` sends the square of the
generator to the generator. -/
theorem antipodeInv_gen_sq {T : MonoidAlgebra K (Multiplicative (ZMod 3)) →ₗ[K]
    MonoidAlgebra K (Multiplicative (ZMod 3))} (hT : ∀ a, T (antipode K a) = a) :
    T (gen K ^ 2) = gen K := by
  have h := hT (gen K)
  rwa [antipode_gen] at h

/-- In the character representation of a primitive cube root of unity, the generator and its
square act differently, when `3` is invertible. -/
theorem charRep_ρ_gen_ne_ρ_gen_sq [Invertible (3 : K)] (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hζ3 : ζ ^ 3 = 1) : (charRep K hζ3).ρ (gen K) ≠ (charRep K hζ3).ρ (gen K ^ 2) := by
  intro h
  have h1 := LinearMap.congr_fun h (1 : K)
  rw [charRep_ρ_gen, charRep_ρ_gen_sq, mul_one, mul_one] at h1
  have h3 : (3 : K) = 0 := by
    have hz : ζ * (ζ - 1) = 0 := by linear_combination -h1
    rcases mul_eq_zero.mp hz with h0 | h0
    · rw [h0] at hζ3; norm_num at hζ3
    · have h1' : ζ = 1 := by linear_combination h0
      rw [h1'] at hζ; linear_combination hζ
  exact (Invertible.ne_zero (3 : K)) h3

end GroupAlgebra

end CyclicThree

namespace CyclicTwo

section Contraction

variable {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A] [Invertible (2 : k)]

/-- The tensor `½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` contracted in its first leg against a linear
form with the values `c` at `1` and `-c` at `g` is `c g`. -/
theorem lid_rTensor_rMatrix_of_sign (g : A) (f : Module.Dual k A) {c : k} (h1 : f 1 = c)
    (hg : f g = -c) :
    TensorProduct.lid k A (f.rTensor A (Bicharacter.rMatrix k g g)) = c • g := by
  have h : c • (1 : A) + c • g + -c • (1 : A) - -c • g = (2 * c) • g := by module
  simp only [Bicharacter.rMatrix, Bicharacter.tensor, map_smul, map_add, map_sub,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h1, hg]
  rw [h, smul_smul, invOf_mul_cancel_left]

end Contraction

section GroupAlgebra

universe u

variable (K : Type u) [Field K]

/-- The generator of the group algebra of the group `ℤ/2`. -/
noncomputable def gen : MonoidAlgebra K (Multiplicative (ZMod 2)) :=
  MonoidAlgebra.of K (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)

/-- The generator is an involution. -/
theorem gen_mul_gen : gen K * gen K = 1 := by
  rw [gen, ← map_mul, show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 from by
    decide, map_one]

/-- The generator is group-like. -/
theorem isGroupLikeElem_gen : IsGroupLikeElem K (gen K) :=
  MonoidAlgebra.isGroupLikeElem_of _

/-- The antipode fixes the generator. -/
theorem antipode_gen : antipode K (gen K) = gen K :=
  antipode_eq_self_of_mul_self (isGroupLikeElem_gen K) (gen_mul_gen K)

/-- The sign character `g^a ↦ (-1)^a` of the group of order two. -/
noncomputable def sign : Multiplicative (ZMod 2) →* K where
  toFun a := (-1) ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- The sign character `g ↦ -1` of the group of order two as a one-dimensional representation
of its group algebra. -/
noncomputable abbrev signRep : FDRep K (MonoidAlgebra K (Multiplicative (ZMod 2))) where
  V := K
  ρ := (Algebra.lmul K K).comp (MonoidAlgebra.lift K K (Multiplicative (ZMod 2)) (sign K))

/-- In the sign representation the generator acts by `-1`. -/
theorem signRep_ρ_gen (x : K) : (signRep K).ρ (gen K) x = -x := by
  change (MonoidAlgebra.lift K K (Multiplicative (ZMod 2)) (sign K)) (gen K) * x = _
  rw [gen, MonoidAlgebra.lift_of]
  change (-1) ^ (1 : ZMod 2).val * x = _
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_mul]

/-- The generator of the group algebra of `ℤ/2` is not a scalar. -/
theorem gen_notMem_span_one :
    gen K ∉ Submodule.span K {(1 : MonoidAlgebra K (Multiplicative (ZMod 2)))} := by
  intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have e1 : MonoidAlgebra.basis (Multiplicative (ZMod 2)) K 1 = 1 := by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.one_def]
  have eg : MonoidAlgebra.basis (Multiplicative (ZMod 2)) K (Multiplicative.ofAdd 1) = gen K := by
    rw [MonoidAlgebra.basis_apply, gen, MonoidAlgebra.of_apply]
  rw [← e1, ← eg] at hc
  have h' := DFunLike.congr_fun
    (congrArg (MonoidAlgebra.basis (Multiplicative (ZMod 2)) K).repr hc) (Multiplicative.ofAdd 1)
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, if_true,
    show ((1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1) = False from
      eq_false (by decide), if_false, mul_zero] at h'
  exact zero_ne_one h'

end GroupAlgebra

end CyclicTwo

end Hopf
