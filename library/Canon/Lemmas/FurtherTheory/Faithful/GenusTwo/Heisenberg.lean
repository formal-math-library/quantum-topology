/-
Projective representations of a finite group of exponent two without common eigenvectors.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrices that commute up to scalars

Let an abelian group of exponent two with `m²` elements act projectively on `ℂᵐ` in such a way that
every non-trivial element has a partner with which it has no common eigenvector off a coordinate
hyperplane.  Then the matrices of the action span all matrices.

## Main results

* `FurtherTheory.Faithful.span_eq_top_of_partner`
* `FurtherTheory.Faithful.exists_eq_smul_one_of_span`: what commutes with them is a scalar.
-/

open Matrix Module

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ} {A C : Matrix (Fin m) (Fin m) ℂ}

/-- Two commuting matrices whose squares are scalars have a common eigenvector off every coordinate
hyperplane. -/
theorem exists_common_eigenvector (i : Fin m) (h : A * C = C * A) {α γ : ℂ} (hα : α ≠ 0)
    (hγ : γ ≠ 0) (hA : A * A = α • 1) (hC : C * C = γ • 1) :
    ∃ v : Fin m → ℂ, v i ≠ 0 ∧ (∃ a : ℂ, A *ᵥ v = a • v) ∧ ∃ c : ℂ, C *ᵥ v = c • v := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq α two_pos
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq γ two_pos
  by_contra! h0
  have key : ∀ ε δ : ℂ, ε ^ 2 = α → δ ^ 2 = γ →
      (((A + ε • 1) * (C + δ • 1)) *ᵥ Pi.single i 1) i = 0 := by
    intro ε δ hε hδ
    by_contra hne
    refine h0 _ hne ⟨ε, ?_⟩ δ ?_
    · have e : A * (A + ε • 1) = ε • (A + ε • 1) := by
        rw [mul_add, hA, mul_smul_comm, mul_one, smul_add, smul_smul, ← sq, hε, add_comm]
      rw [mulVec_mulVec, ← mul_assoc, e, smul_mul_assoc, smul_mulVec]
    · have e : C * (C + δ • 1) = δ • (C + δ • 1) := by
        rw [mul_add, hC, mul_smul_comm, mul_one, smul_add, smul_smul, ← sq, hδ, add_comm]
      have e' : C * (A + ε • 1) = (A + ε • 1) * C := by
        rw [mul_add, add_mul, h, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
      rw [mulVec_mulVec, ← mul_assoc, e', mul_assoc, e, mul_smul_comm, smul_mulVec]
  have e : (A + a • 1) * (C + c • 1) - (A + (-a) • 1) * (C + c • 1) - (A + a • 1) * (C + (-c) • 1) +
      (A + (-a) • 1) * (C + (-c) • 1) = (4 * (a * c)) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have h1 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => (M *ᵥ Pi.single i 1) i) e
  simp only [add_mulVec, sub_mulVec, Pi.add_apply, Pi.sub_apply, key a c ha hc,
    key (-a) c (by rw [neg_sq, ha]) hc, key a (-c) ha (by rw [neg_sq, hc]),
    key (-a) (-c) (by rw [neg_sq, ha]) (by rw [neg_sq, hc]), smul_mulVec, one_mulVec, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, sub_zero, add_zero, mul_one] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · norm_num at h2
  · rcases mul_eq_zero.1 h2 with h2 | h2
    · exact hα (by rw [← ha, h2]; simp)
    · exact hγ (by rw [← hc, h2]; simp)

/-- A matrix that an invertible one multiplies by a number other than one, under conjugation, has
trace zero. -/
theorem trace_eq_zero_of_mul_eq (hC : IsUnit C) {e : ℂ} (he : e ≠ 1) (h : C * A = e • (A * C)) :
    Matrix.trace A = 0 := by
  obtain ⟨u, rfl⟩ := hC
  have h1 : Matrix.trace A = e * Matrix.trace A := by
    calc Matrix.trace A = Matrix.trace (u.1 * A * (u⁻¹).1) := by
          rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
      _ = e * Matrix.trace A := by
          rw [h, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one, trace_smul, smul_eq_mul]
  have h2 : (1 - e) * Matrix.trace A = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 he.symm)

/-- Matrices, as many as the entries of one, that are orthogonal for the trace span all matrices. -/
theorem span_eq_top_of_trace {ι : Type*} [Fintype ι] (hm : 0 < m) (hι : Fintype.card ι = m * m)
    {F F' : ι → Matrix (Fin m) (Fin m) ℂ} (h1 : ∀ i, F i * F' i = 1)
    (h0 : ∀ i j, i ≠ j → Matrix.trace (F i * F' j) = 0) :
    Submodule.span ℂ (Set.range F) = ⊤ := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (hι ▸ Nat.mul_pos hm hm)
  refine LinearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.linearIndependent_iff.2
    fun a ha j => ?_) (by rw [hι, finrank_matrix, Fintype.card_fin, finrank_self, mul_one])
  have h := congrArg (fun M => Matrix.trace (M * F' j)) ha
  simp only [Finset.sum_mul, trace_sum, smul_mul_assoc, trace_smul, zero_mul, trace_zero,
    smul_eq_mul] at h
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [h0 i j hij, mul_zero]) (by simp), h1,
    trace_one, Fintype.card_fin] at h
  exact (mul_eq_zero.1 h).resolve_right (by exact_mod_cast hm.ne')

/-- **Irreducibility of a projective representation.**  Let the matrices `F χ`, for `χ` in an
abelian group of exponent two with `m²` elements, multiply like the elements of the group up to
scalars, and let every `χ ≠ 0` have a partner with which it has no common eigenvector off a
coordinate hyperplane.  Then they span all matrices. -/
theorem span_eq_top_of_partner {G : Type*} [AddCommGroup G] [Fintype G] (i : Fin m)
    (hG : Fintype.card G = m * m) (h2 : ∀ χ : G, χ + χ = 0) {F : G → Matrix (Fin m) (Fin m) ℂ}
    (hF : ∀ χ, IsUnit (F χ)) (hmul : ∀ χ χ', ∃ c : ℂ, F χ * F χ' = c • F (χ + χ'))
    (hpartner : ∀ χ ≠ 0, ∃ χ', ∀ v : Fin m → ℂ, v i ≠ 0 → (∃ a : ℂ, F χ *ᵥ v = a • v) →
      ∀ c : ℂ, F χ' *ᵥ v ≠ c • v) : Submodule.span ℂ (Set.range F) = ⊤ := by
  have hm : 0 < m := i.pos
  have : Nonempty (Fin m) := ⟨i⟩
  choose c hc using hmul
  have hc0 : ∀ χ χ', c χ χ' ≠ 0 := fun χ χ' h => by
    have := hc χ χ'
    rw [h, zero_smul] at this
    exact ((hF χ).mul (hF χ')).ne_zero this
  have hzero : F 0 = c 0 0 • 1 := by
    have h := hc 0 0
    rw [add_zero] at h
    refine (hF 0).mul_left_cancel ?_
    rw [h, mul_smul_comm, mul_one]
  have hsq : ∀ χ, F χ * F χ = (c χ χ * c 0 0) • 1 := fun χ => by rw [hc, h2, hzero, smul_smul]
  have htr : ∀ χ ≠ 0, Matrix.trace (F χ) = 0 := by
    intro χ hχ
    obtain ⟨χ', hχ'⟩ := hpartner χ hχ
    have h : F χ' * F χ = (c χ' χ / c χ χ') • (F χ * F χ') := by
      rw [hc χ χ', hc χ' χ, smul_smul, div_mul_cancel₀ _ (hc0 _ _), add_comm]
    refine trace_eq_zero_of_mul_eq (hF χ') (fun he => ?_) h
    rw [he, one_smul] at h
    obtain ⟨v, hv, ha, b, hb⟩ := exists_common_eigenvector i h.symm
      (mul_ne_zero (hc0 _ _) (hc0 _ _)) (mul_ne_zero (hc0 _ _) (hc0 _ _)) (hsq χ) (hsq χ')
    exact hχ' v hv ha b hb
  refine span_eq_top_of_trace hm hG (F' := fun χ => (c χ χ * c 0 0)⁻¹ • F χ) (fun χ => ?_)
    fun χ χ' hne => ?_
  · rw [mul_smul_comm, hsq, smul_smul, inv_mul_cancel₀ (mul_ne_zero (hc0 _ _) (hc0 _ _)), one_smul]
  · rw [mul_smul_comm, hc, trace_smul, trace_smul, htr _ (fun h => hne ?_), smul_zero, smul_zero]
    exact add_right_cancel (h.trans (h2 χ').symm)

/-- What commutes with matrices that span all matrices is a scalar. -/
theorem exists_eq_smul_one_of_span {ι : Type*} {F : ι → Matrix (Fin m) (Fin m) ℂ}
    (hF : Submodule.span ℂ (Set.range F) = ⊤) (hA : ∀ i, A * F i = F i * A) :
    ∃ b : ℂ, A = b • 1 := by
  have hall : ∀ X, A * X = X * A := fun X => by
    have hX : X ∈ Submodule.span ℂ (Set.range F) := hF ▸ Submodule.mem_top
    induction hX using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact hA i
    | zero => simp
    | add _ _ _ _ h h' => rw [mul_add, add_mul, h, h']
    | smul a _ _ h => rw [mul_smul_comm, smul_mul_assoc, h]
  obtain ⟨b, hb⟩ := mem_range_scalar_of_commute_single fun {i j} _ => (hall (single i j 1)).symm
  exact ⟨b, by rw [← hb, scalar_apply, smul_one_eq_diagonal]⟩

end FurtherTheory.Faithful

end
