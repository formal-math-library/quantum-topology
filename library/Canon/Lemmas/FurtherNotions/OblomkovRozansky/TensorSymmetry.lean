/-
The tensor product of equivariant matrix factorizations is associative and commutative.
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Mathlib.CategoryTheory.Products.Associator

/-!
# Associativity and commutativity of the tensor product

On the homotopy categories of equivariant matrix factorizations the tensor product is associative
and commutative, naturally in all factors.  The exchange of two factors has the sign of their
parities.

## Main results

* `MatrixFactorization.EquivariantHomotopyCategory.nonempty_equivariantTensor_assoc`
* `MatrixFactorization.EquivariantHomotopyCategory.nonempty_equivariantTensor_comm`
-/

noncomputable section

open CategoryTheory
open MatrixFactorization.EquivariantFactorization
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F' : S.Point → ℂ}

/-- Families of maps indexed by exterior monomials, the signs of which count the degrees, have
exterior products that the exchange of the factors intertwines. -/
theorem sum_paritySwap {I A A' B B' : Type*} [LinearOrder I] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B] [Module ℂ B] [AddCommGroup B'] [Module ℂ B']
    {σ : A →ₗ[ℂ] A} {σ' : A' →ₗ[ℂ] A'} {τ : B →ₗ[ℂ] B} {τ' : B' →ₗ[ℂ] B'}
    (hσ' : ∀ a, σ' (σ' a) = a) (hτ' : ∀ b, τ' (τ' b) = b) {φ : Finset I → A →ₗ[ℂ] A'}
    {ψ : Finset I → B →ₗ[ℂ] B'} (hφ : ∀ U a, σ' (φ U a) = (-1 : ℂ) ^ U.card • φ U (σ a))
    (hψ : ∀ U b, τ' (ψ U b) = (-1 : ℂ) ^ U.card • ψ U (τ b)) {L : B ⊗[ℂ] A →ₗ[ℂ] B' ⊗[ℂ] A'}
    {T : Finset I} (hL : ∀ b a, L (b ⊗ₜ a) = ∑ U ∈ T.powerset,
      Forms.shuffle U (T \ U) • (τ' ^ (T \ U).card) (ψ U b) ⊗ₜ[ℂ] φ (T \ U) a) (a : A) (b : B) :
    paritySwap σ' τ' (∑ U ∈ T.powerset,
      Forms.shuffle U (T \ U) • (σ' ^ (T \ U).card) (φ U a) ⊗ₜ[ℂ] ψ (T \ U) b) =
      L (paritySwap σ τ (a ⊗ₜ b)) := by
  have h : ∀ b a, L (b ⊗ₜ a) = ∑ U ∈ T.powerset,
      Forms.shuffle (T \ U) U • (τ' ^ U.card) (ψ (T \ U) b) ⊗ₜ[ℂ] φ U a := by
    intro b a
    rw [hL]
    refine Finset.sum_nbij' (T \ ·) (T \ ·) ?_ ?_ ?_ ?_ ?_
    · exact fun U _ => Finset.mem_powerset.2 Finset.sdiff_subset
    · exact fun U _ => Finset.mem_powerset.2 Finset.sdiff_subset
    · exact fun U hU => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hU)
    · exact fun U hU => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hU)
    · intro U hU
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hU)]
  rw [paritySwap_tmul, map_smul, map_sub, map_add, map_add, h, h, h, h, map_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hφ' : φ U (σ a) = (-1 : ℂ) ^ U.card • σ' (φ U a) := by
    rw [hφ, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have hψ' : ψ (T \ U) (τ b) = (-1 : ℂ) ^ (T \ U).card • τ' (ψ (T \ U) b) := by
    rw [hψ, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [map_smul, paritySwap_tmul, hφ', hψ', Forms.shuffle_comm Finset.disjoint_sdiff]
  generalize φ U a = x, ψ (T \ U) b = y, Forms.shuffle U (T \ U) = c, U.card = k, (T \ U).card = l
  have h0 {m : ℕ} (h : Even m) : m % 2 = 0 % 2 := Nat.even_iff.1 h
  have h1 {m : ℕ} (h : Odd m) : m % 2 = 1 % 2 := Nat.odd_iff.1 h
  rcases Nat.even_or_odd k with hk | hk <;> rcases Nat.even_or_odd l with hl | hl
  · rw [involution_pow_eq hσ' (h0 hl), involution_pow_eq hτ' (h0 hk), pow_mul, hk.neg_one_pow,
      hl.neg_one_pow]
    simp only [pow_zero, Module.End.one_apply, one_pow, one_mul, one_smul]
    module
  · rw [involution_pow_eq hσ' (h1 hl), involution_pow_eq hτ' (h0 hk), pow_mul, hk.neg_one_pow,
      hl.neg_one_pow]
    simp only [pow_zero, pow_one, Module.End.one_apply, one_pow, one_mul, one_smul, hσ',
      TensorProduct.neg_tmul, neg_smul]
    module
  · rw [involution_pow_eq hσ' (h0 hl), involution_pow_eq hτ' (h1 hk), pow_mul, hk.neg_one_pow,
      hl.neg_one_pow]
    simp only [pow_zero, pow_one, Module.End.one_apply, one_mul, one_smul, hτ',
      TensorProduct.tmul_neg, neg_smul]
    module
  · rw [involution_pow_eq hσ' (h1 hl), involution_pow_eq hτ' (h1 hk), pow_mul, hk.neg_one_pow,
      hl.neg_one_pow]
    simp only [pow_one, hσ', hτ', TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_smul,
      one_smul, map_neg, neg_mul, one_mul]
    module

/-- The exchange of two factors is natural. -/
theorem natural_paritySwapIso {X X' : MixedFactorization S F} {Y Y' : MixedFactorization S F'}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    ConstantIso.Natural (paritySwapIso X Y) (paritySwapIso X' Y') (tensorHom f g)
      (tensorHom g f) := by
  refine BorelSpace.Intertwines.of_tmul fun T z (w : X.carrier) (u : Y.carrier) => ?_
  refine (congrArg (paritySwap X'.sign Y'.sign)
    (congrFun (congrFun (tensorHom_field_tmul f g w u) T) z)).trans ?_
  exact sum_paritySwap (φ := fun U => f.field U z) (ψ := fun U => g.field U z) X'.sign_sign
    Y'.sign_sign (fun U a => by simpa using f.homogeneous.parity U z a)
    (fun U b => by simpa using g.homogeneous.parity U z b)
    (fun u w => congrFun (congrFun (tensorHom_field_tmul g f u w) T) z) w u

namespace EquivariantHomotopyCategory

variable (S F F')

/-- **Associativity.**  The two tensor products of three factors are naturally isomorphic on the
homotopy categories. -/
theorem nonempty_equivariantTensor_assoc (F'' : S.Point → ℂ) :
    Nonempty ((tensor S F F').prod (𝟭 _) ⋙ tensor S (F + F') F'' ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (tensor S F' F'') ⋙ tensor S F (F' + F'') ⋙
        ofPotentialEq fun z => (add_assoc (F z) (F' z) (F'' z)).symm) := by
  refine ⟨NatIso.ofComponents (fun P => (Quotient.functor _).mapIso
    ((ConstantIso.assoc P.1.1.as P.1.2.as P.2.as).trans
      (ConstantIso.ofPotentialEq _ fun z => (add_assoc (F z) (F' z) (F'' z)).symm).symm).iso) ?_⟩
  rintro P Q ⟨⟨f, g⟩, k⟩
  induction f using Quot.ind with | mk f
  induction g using Quot.ind with | mk g
  induction k using Quot.ind with | mk k
  exact congrArg (Quotient.functor (homotopic (S := S) (F := F + F' + F''))).map
    ((ConstantIso.natural_assoc f g k).trans
      (ConstantIso.natural_ofPotentialEq _ _).symm).iso_comm.symm

/-- **Commutativity.**  The two factors can be exchanged, naturally on the homotopy categories. -/
theorem nonempty_equivariantTensor_comm :
    Nonempty (tensor S F F' ≅ CategoryTheory.Prod.swap _ _ ⋙ tensor S F' F ⋙
      ofPotentialEq fun z => add_comm (F' z) (F z)) := by
  refine ⟨NatIso.ofComponents (fun P => (Quotient.functor _).mapIso
    ((paritySwapIso P.1.as P.2.as).trans
      (ConstantIso.ofPotentialEq _ fun z => add_comm (F' z) (F z)).symm).iso) ?_⟩
  rintro P Q ⟨f, g⟩
  induction f using Quot.ind with | mk f
  induction g using Quot.ind with | mk g
  exact congrArg (Quotient.functor (homotopic (S := S) (F := F + F'))).map
    ((natural_paritySwapIso f g).trans (ConstantIso.natural_ofPotentialEq _ _).symm).iso_comm.symm

end EquivariantHomotopyCategory

end MatrixFactorization
