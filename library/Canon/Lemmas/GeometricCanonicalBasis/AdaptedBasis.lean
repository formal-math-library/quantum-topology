import Canon.Lemmas.GeometricCanonicalBasis.FreeQuotients
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Adapted bases of flags of subspaces

A flag of type `μ` in a finite dimensional vector space is a descending chain of subspaces, from the
whole space down to zero, whose quotients have the dimensions `μ r`. It has a basis in blocks of
`μ r` vectors such that every member of the chain is spanned by the blocks from its own number on.
-/

open Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ} {μ : Fin m → ℕ}
  {F : Fin (m + 1) → Submodule K V}

/-- `F` is a descending chain of subspaces from the whole space down to zero, and the quotient of
`F r` by the next subspace has the dimension `μ r`. -/
structure IsFlagOfType (μ : Fin m → ℕ) (F : Fin (m + 1) → Submodule K V) : Prop where
  zero : F 0 = ⊤
  last : F (Fin.last m) = ⊥
  le (r : Fin m) : F r.succ ≤ F r.castSucc
  finrank_castSucc (r : Fin m) : finrank K (F r.castSucc) = finrank K (F r.succ) + μ r

/-- A flag of graded subspaces consists of a flag in every degree. -/
theorem forall_isFlagOfType_iff {I : Type*} {V : I → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] {ν : Fin m → I → ℕ} {F : Fin (m + 1) → ∀ i, Submodule K (V i)} :
    (∀ i, IsFlagOfType (ν · i) (F · i)) ↔ F 0 = ⊤ ∧ F (Fin.last m) = ⊥ ∧
      ∀ r : Fin m, F r.succ ≤ F r.castSucc ∧
        ∀ i, finrank K (F r.castSucc i) = finrank K (F r.succ i) + ν r i :=
  ⟨fun h => ⟨funext fun i => (h i).zero, funext fun i => (h i).last,
    fun r => ⟨fun i => (h i).le r, fun i => (h i).finrank_castSucc r⟩⟩,
    fun ⟨h₀, h₁, h⟩ i => ⟨congrFun h₀ i, congrFun h₁ i, fun r => (h r).1 i, fun r => (h r).2 i⟩⟩

/-- In a flag of type `(i, a)` the quotient with number `r` is concentrated in degree `i r` and has
the dimension `a r` there. -/
theorem forall_isFlagOfType_single_iff {I : Type*} [DecidableEq I] {V : I → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] [∀ j, FiniteDimensional K (V j)]
    {F : Fin (m + 1) → ∀ j, Submodule K (V j)} {i : Fin m → I} {a : Fin m → ℕ} :
    (∀ j, IsFlagOfType (fun r => (Pi.single (i r) (a r) : I → ℕ) j) (F · j)) ↔
      F 0 = ⊤ ∧ F (Fin.last m) = ⊥ ∧ ∀ r : Fin m, F r.succ ≤ F r.castSucc ∧
        (∀ j, j ≠ i r → F r.succ j = F r.castSucc j) ∧
        finrank K (F r.castSucc (i r)) = finrank K (F r.succ (i r)) + a r := by
  refine (forall_isFlagOfType_iff (ν := fun r => Pi.single (i r) (a r))).trans (and_congr_right'
    (and_congr_right' (forall_congr' fun r => and_congr_right fun h => ⟨fun H =>
      ⟨fun j hj => Submodule.eq_of_le_of_finrank_eq (h j) ?_, ?_⟩, fun H j => ?_⟩)))
  · simpa [hj] using (H j).symm
  · simpa using H (i r)
  · rcases eq_or_ne j (i r) with rfl | hj
    · simpa using H.2
    · rw [H.1 j hj]
      simp [hj]

/-- The quotient of a subspace by a smaller one has the dimension `n` if and only if the dimensions
of the two subspaces differ by `n`. -/
theorem nonempty_quotient_iff_finrank [FiniteDimensional K V] {A B : Submodule K V} (h : B ≤ A)
    {n : ℕ} : Nonempty ((A ⧸ B.submoduleOf A) ≃ₗ[K] (Fin n → K)) ↔
      finrank K A = finrank K B + n := by
  rw [FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq, finrank_fin_fun,
    ← (B.submoduleOf A).finrank_quotient_add_finrank,
    (Submodule.submoduleOfEquivOfLe h).finrank_eq, add_comm, add_right_inj]

/-- A flag of subspaces has an adapted basis. -/
theorem IsFlagOfType.exists_basis [FiniteDimensional K V] (h : IsFlagOfType μ F) :
    ∃ b : Basis (Σ r, Fin (μ r)) K V, ∀ r, F r = Submodule.span K (b '' {j | r.1 ≤ j.1.1}) :=
  exists_basis_of_free_quotients h.zero h.last h.le fun r =>
    (nonempty_quotient_iff_finrank (h.le r)).2 (h.finrank_castSucc r)

/-- The spans of the blocks of a basis from a number on form a flag. -/
theorem isFlagOfType_of_basis (b : Basis (Σ r, Fin (μ r)) K V) :
    IsFlagOfType μ fun r : Fin (m + 1) => Submodule.span K (b '' {j | r.1 ≤ j.1.1}) where
  zero := by simp [b.span_eq]
  last := by
    rw [show {j : Σ r, Fin (μ r) | (Fin.last m).1 ≤ j.1.1} = ∅ from
      Set.eq_empty_of_forall_notMem fun j hj => absurd hj (not_le.2 j.1.2), Set.image_empty,
      Submodule.span_empty]
  le r := Submodule.span_mono (Set.image_mono fun j hj => Nat.le_of_succ_le hj)
  finrank_castSucc r :=
    have := b.finiteDimensional_of_finite
    (nonempty_quotient_iff_finrank (Submodule.span_mono (Set.image_mono fun j hj =>
      Nat.le_of_succ_le hj))).1 (nonempty_quotient_span_blocks b r)

/-- A flag with two quotients in a line is determined by the place of the quotient that is not
zero. -/
theorem isFlagOfType_line {K : Type*} [Field K] {μ : Fin 2 → ℕ}
    {F : Fin 3 → Submodule K (Fin 1 → K)} (h : μ 0 + μ 1 = 1) :
    IsFlagOfType μ F ↔ F 0 = ⊤ ∧ F 1 = (if μ 0 = 0 then ⊤ else ⊥) ∧ F 2 = ⊥ := by
  have h₁ : finrank K (⊤ : Submodule K (Fin 1 → K)) = 1 := by simp
  have h₀ : finrank K (⊥ : Submodule K (Fin 1 → K)) = 0 := by simp
  constructor
  · rintro ⟨ht, hb, -, hF⟩
    replace hb : F 2 = ⊥ := hb
    have hF₀ : finrank K (F 0) = finrank K (F 1) + μ 0 := hF 0
    rw [ht, h₁] at hF₀
    refine ⟨ht, ?_, hb⟩
    split_ifs with hμ
    · exact Submodule.eq_top_of_finrank_eq (by simp; omega)
    · exact Submodule.finrank_eq_zero.1 (by omega)
  · rintro ⟨ht, hm, hb⟩
    have hF₁ : finrank K (F 1) = μ 1 := by
      by_cases hμ : μ 0 = 0
      · rw [hm, if_pos hμ]
        omega
      · rw [hm, if_neg hμ]
        omega
    refine ⟨ht, hb, Fin.forall_fin_two.2 ⟨ht ▸ le_top, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (hb : F 2 = ⊥) ▸ bot_le
    · change finrank K (F 0) = finrank K (F 1) + μ 0
      rw [ht, hF₁]
      omega
    · change finrank K (F 1) = finrank K (F 2) + μ 1
      rw [hb, hF₁]
      omega

end ComparisonTheorems.GeometricCanonicalBasis
