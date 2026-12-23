import Canon.Lemmas.Cluster.ToricSeedMutation
import Canon.Published3.Cluster.QuantumExchange

/-!
# Mutated toric frames

A column that is compatible with the form of a toric frame makes the frame a quantum seed with one
exchangeable index.  The form and the frame of the mutation of this seed are the mutated form and
the mutated frame, for both signs.

## Main definitions and results

* `Published3.QuantumExchange.seed`: the quantum seed with one exchangeable index.
* `Published3.QuantumSeed.mutatedForm_exchange`, `Published3.QuantumExchange.mutatedFrame_eq`: its
  mutation.
-/

noncomputable section

open Matrix

namespace Published3

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

namespace QuantumExchange

variable {Λ : Matrix ι ι ℤ} {i : ι} (e : QuantumExchange Λ i)

/-- The form pairs a vector with the column of an exchange at `i` to a multiple of its entry at
`i`. -/
theorem dotProduct_column (α : ι → ℤ) : α ⬝ᵥ Λ *ᵥ e.column = α i * (Λ *ᵥ e.column) i := by
  have h : Λ *ᵥ e.column = Pi.single i ((Λ *ᵥ e.column) i) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Pi.single_eq_of_ne hj]
      exact (e.compatible.2 ⟨i, Finset.mem_singleton_self i⟩).2 j hj
  rw [h, dotProduct_single]
  simp

/-- The column of an exchange at `i` vanishes at `i`. -/
theorem column_self : e.column i = 0 := by
  have h1 : Λᵀ = -Λ := Matrix.ext fun a b => e.compatible.1 b a
  have h2 : e.column ⬝ᵥ Λ *ᵥ e.column = -(e.column ⬝ᵥ Λ *ᵥ e.column) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, h1, neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  rw [dotProduct_column] at h2
  exact (mul_eq_zero.1 (self_eq_neg.1 h2)).resolve_right
    (e.compatible.2 ⟨i, Finset.mem_singleton_self i⟩).1.ne'

/-- The matrix `E_ε` trades the entry at `i` for that multiple of one of the two exponent vectors of
the exchange relation. -/
theorem exponentMatrix_mulVec (ε : ℤˣ) (α : ι → ℤ) : e.exponentMatrix ε *ᵥ α =
    Function.update α i 0 + α i • (((ε : ℤ) • e.column)⁻ - Pi.single i 1) := by
  ext j
  refine (Cluster.ToricSeed.signedE_mulVec_apply _ _ ε α j).trans ?_
  by_cases hj : j = i
  · subst hj
    simp [column_self]
  · simp [hj, mul_comm, max_comm, negPart_def]

end QuantumExchange

namespace QuantumSeed

variable (S : Cluster.QuantumSeed v F ex) (i : ex)

/-- The two exponent vectors of the exchange relation of a seed. -/
theorem ePlus_eq : S.ePlus i = (exchange S i).column⁺ - Pi.single (i : ι) 1 :=
  rfl

/-- The two exponent vectors of the exchange relation of a seed. -/
theorem eMinus_eq : S.eMinus i = (exchange S i).column⁻ - Pi.single (i : ι) 1 :=
  rfl

/-- The form of the mutated seed is the mutated form of the exchange. -/
theorem mutatedForm_exchange (ε : ℤˣ) : (exchange S i).mutatedForm ε = (S.mutate i).Λ := by
  refine Cluster.QuantumSeed.matrix_eq_of_dotProduct_eq fun α β => ?_
  have h0 (α : ι → ℤ) : Function.update α (i : ι) 0 i = 0 := Function.update_self _ _ _
  have h1 (β : ι → ℤ) := S.form_ePlus_eq_form_eMinus i (h0 β)
  have h2 (α : ι → ℤ) : S.form (Function.update α (i : ι) 0) (S.ePlus i) =
      S.form (Function.update α (i : ι) 0) (S.eMinus i) := by
    rw [S.form_skew, h1, ← S.form_skew]
  rw [QuantumExchange.mutatedForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, QuantumExchange.exponentMatrix_mulVec, QuantumExchange.exponentMatrix_mulVec]
  refine Eq.trans ?_ ((S.isMutation_mutate i).form_eq α β).symm
  obtain rfl | rfl := Int.units_eq_one_or ε
  · rw [Units.val_one, one_smul, ← eMinus_eq]
    change S.form _ _ = S.form (_ + _) (_ + _)
    simp only [S.form_add_left, S.form_add_right, S.form_smul_left, S.form_smul_right, S.form_self,
      h1, h2]
  · rw [Units.val_neg, Units.val_one, neg_smul, one_smul, negPart_neg, ← ePlus_eq]
    rfl

/-- The values of the frame of the mutated seed at the vectors with a nonnegative entry at the
index. -/
theorem frameSum_exchange (ε : ℤˣ) {α : ι → ℤ} (hα : 0 ≤ α i) :
    (exchange S i).frameSum ε v S.M α = (S.mutate i).M α := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hα
  have hd : (S.Λ *ᵥ (exchange S i).column) i = S.form (S.ePlus i) (S.eMinus i) := by
    have h := (exchange S i).dotProduct_column (S.ePlus i)
    change S.form (S.ePlus i) (S.col i) = _ at h
    rw [← S.ePlus_sub_eMinus, S.form_sub_right, S.form_self, S.ePlus_self] at h
    linarith
  have hcol : (exchange S i).column = S.ePlus i - S.eMinus i := (S.ePlus_sub_eMinus i).symm
  change _ = S.mutM i α
  rw [S.mutM_eq_sum i α n hn, QuantumExchange.frameSum, hd, hn, Int.toNat_natCast,
    QuantumExchange.exponentMatrix_mulVec, hn]
  obtain rfl | rfl := Int.units_eq_one_or ε
  · rw [Units.val_one, one_smul, ← eMinus_eq, hcol]
    refine Finset.sum_congr rfl fun p _ => congrArg _ (congrArg _ ?_)
    module
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp : p ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
    rw [Nat.add_sub_cancel, QuantumGroup.qBinomial_symm _ hp]
    refine congrArg _ (congrArg _ ?_)
    rw [Units.val_neg, Units.val_one, neg_smul, one_smul, negPart_neg, ← ePlus_eq, hcol,
      Nat.cast_sub hp]
    module

/-- The frame of the mutated seed is the mutated frame of the exchange. -/
theorem mutatedFrame_exchange (ε : ℤˣ) :
    (exchange S i).mutatedFrame ε v S.M = (S.mutate i).M := by
  ext α
  rw [QuantumExchange.mutatedFrame]
  split_ifs with h
  · exact frameSum_exchange S i ε h
  · rw [frameSum_exchange S i ε (by simpa using (not_le.1 h).le), ← (S.mutate i).M_neg, neg_neg]

end QuantumSeed

namespace QuantumExchange

variable {Λ : Matrix ι ι ℤ} {i : ι} (e : QuantumExchange Λ i) {M : (ι → ℤ) → F}
  (h₁ : ∀ α β, M α * M β = v ^ (α ⬝ᵥ Λ *ᵥ β) • M (α + β)) (h₂ : LinearIndependent k M)
  (h₃ : ∀ x : F, ∃ a ∈ Submodule.span k (Set.range M), ∃ b ∈ Submodule.span k (Set.range M),
    a ≠ 0 ∧ x = a⁻¹ * b)

/-- A toric frame with the form `Λ` and the column of an exchange at `i` are a quantum seed with `i`
as its one exchangeable index. -/
def seed : Cluster.QuantumSeed v F ({i} : Finset ι) where
  B := replicateCol _ e.column
  Λ := Λ
  M := M
  principal_skew := fun j l => by
    rw [Subsingleton.elim l j, replicateCol_apply, Finset.mem_singleton.1 j.2, column_self,
      neg_zero]
  Λ_skew := e.compatible.1
  compatible := ⟨fun _ => (Λ *ᵥ e.column) i,
    fun _ => (e.compatible.2 ⟨i, Finset.mem_singleton_self i⟩).1,
    (Cluster.QuantumSeed.compatible_iff_form _ _ _).2 fun α l => by
      rw [Finset.mem_singleton.1 l.2]
      exact e.dotProduct_column α⟩
  M_mul := h₁
  M_linearIndependent := h₂
  M_fractions := h₃

include h₁ h₂ h₃ in
/-- The mutated frame away from the index is the old one, and in the direction of the index it is
given by the powers of the exchange binomial. -/
theorem mutatedFrame_eq (ε : ℤˣ) (α : ι → ℤ) : e.mutatedFrame ε v M α =
    v ^ (-(α i * (Function.update α i 0 ⬝ᵥ Λ *ᵥ (e.column⁺ - Pi.single i 1)))) •
      (M (Function.update α i 0) * e.binomial M ^ α i) :=
  congrFun (QuantumSeed.mutatedFrame_exchange (e.seed h₁ h₂ h₃)
    ⟨i, Finset.mem_singleton_self i⟩ ε) α

end QuantumExchange

end Published3

end
