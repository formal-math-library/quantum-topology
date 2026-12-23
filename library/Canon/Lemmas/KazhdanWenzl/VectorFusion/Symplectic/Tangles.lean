/-
The fusion categories of the symplectic quantum groups are made of tangles, at every root of unity.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Fusion
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic.Invertible
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symplectic.OfQuotient

/-!
# The fusion categories of the symplectic quantum groups by tangles

* `TubaWenzl.isVectorFusionCategory_iff_isKauffmanQuotient`: an object generates the fusion category
  of the quantum group of `𝔰𝔭_{2N}` exactly when it makes the category the quotient of the Kauffman
  category at the parameters of `Sp(N)`.
* `TubaWenzl.IsKauffmanQuotient.exists_isVectorFusionCategory_of_sq`: the quotients with kink value
  `1` or `-1` and loop value `1` are the smallest of these categories.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting TensorCat

universe v u

namespace TubaWenzl

variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] [BraidedCategory A] {V : A} {N : ℕ} {q r : ℂ}

/-- At the smallest order the kink value of `Sp(N)` is a sign. -/
theorem sq_eq_one_of_order (hl : orderOf (q ^ 2) = 2 * N + 1) (hr : r = -q ^ (2 * N + 1)) :
    r ^ 2 = 1 := by
  rw [hr, neg_sq, ← pow_mul, mul_comm, pow_mul, ← hl, pow_orderOf_eq_one]

/-- If the kink value is a sign, then the loop value is one. -/
theorem loop_eq_one_of_sq (hr : r ^ 2 = 1) : 1 + (r - r⁻¹) / (q - q⁻¹) = 1 := by
  rw [inv_eq_of_mul_eq_one_right (show r * r = 1 by rw [← sq, hr]), sub_self, zero_div, add_zero]

/-- **The fusion category of `𝔰𝔭_{2N}`** is the quotient of the Kauffman category at the parameters
of `Sp(N)`, and conversely. -/
theorem isVectorFusionCategory_iff_isKauffmanQuotient (hr : r = -q ^ (2 * N + 1)) :
    IsVectorFusionCategory .C N q V ↔ 1 ≤ N ∧ 2 * N < orderOf (q ^ 2) ∧
      1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0 ∧
      IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)) := by
  constructor
  · intro h
    have hl := h.two_mul_lt_orderOf
    refine ⟨h.minParam_le, hl, ?_⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with hl1 | hl1
    · have := h.isFusion
      let := IsLocallyFinite.toAbelian ℂ A
      have hK := h.isKauffmanQuotient_of_order hl1.symm (q - q⁻¹)
      rw [loop_eq_one_of_sq (sq_eq_one_of_order hl1.symm hr)]
      exact ⟨one_ne_zero, hr ▸ hK⟩
    · exact (h.isKauffmanQuotient hl1 hr).symm
  · rintro ⟨hN, hl, hd, h⟩
    have hl' := IsPrimitiveRoot.orderOf (q ^ 2)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with hl1 | hl1
    · have hr2 := sq_eq_one_of_order hl1.symm hr
      have := FurtherNotions.KauffmanQuotient.isFusion (symplectic := false) le_rfl
        (hl'.ne_one (by omega)) hl' ⟨by omega, by omega, by
          rw [Nat.sub_self, pow_zero]
          exact (sq_eq_one_iff.1 hr2).imp id fun h => ⟨odd_one, h⟩⟩ hd h
      let := IsLocallyFinite.toAbelian ℂ A
      obtain ⟨B, _, _, _, _, _, _, _, _, _, W, hW⟩ :=
        exists_isVectorFusionCategory_symplectic hN hl (by omega)
      have hW' := hW.isKauffmanQuotient_of_order hl1.symm (q - q⁻¹)
      rw [← hr, ← loop_eq_one_of_sq (q := q) hr2] at hW'
      obtain ⟨G, _, ⟨⟨_, _, _, -⟩, _⟩, ⟨e⟩⟩ := h.exists_braided_equivalence hW' hd
      exact hW.of_embedding G e h.hasFiniteBiproducts h.isIdempotentComplete h.exists_retract
    · exact h.isVectorFusionCategory hN hl' hl1 hr hd

/-- Every quotient of the Kauffman category with kink value `1` or `-1` and loop value `1` is the
smallest fusion category of the quantum group of `𝔰𝔭_{2N}`. -/
theorem IsKauffmanQuotient.exists_isVectorFusionCategory_of_sq (hN : 1 ≤ N) (hr : r = 1 ∨ r = -1)
    (h : ∀ z : ℂ, IsKauffmanQuotient ℂ V z r 1) :
    ∃ q : ℂ, orderOf (q ^ 2) = 2 * N + 1 ∧ IsVectorFusionCategory .C N q V := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 * N + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)⟩
  obtain ⟨q, hq, hqr⟩ : ∃ q : ℂ, q ^ 2 = ζ ^ 2 ∧ r = -q ^ (2 * N + 1) := by
    rcases hr with rfl | rfl
    · exact ⟨-ζ, neg_sq ζ, by rw [Odd.neg_pow ⟨N, rfl⟩, hζ.pow_eq_one, neg_neg]⟩
    · exact ⟨ζ, rfl, by rw [hζ.pow_eq_one]⟩
  have hl : orderOf (q ^ 2) = 2 * N + 1 := by
    rw [hq]
    exact (hζ.pow_of_coprime 2 (by simp)).eq_orderOf.symm
  have hd := loop_eq_one_of_sq (q := q) (sq_eq_one_iff.2 hr)
  refine ⟨q, hl, (isVectorFusionCategory_iff_isKauffmanQuotient hqr).2 ⟨hN, by omega, ?_, ?_⟩⟩
  · rw [hd]
    exact one_ne_zero
  · rw [hd]
    exact h _

end TubaWenzl
