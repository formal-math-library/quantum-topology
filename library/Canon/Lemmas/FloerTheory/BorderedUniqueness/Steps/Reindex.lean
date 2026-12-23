/-
Split quotients with the second coordinate numbered another way.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient

/-!
# Renumbered second coordinates

A bijection of the second coordinates that keeps the idempotents carries split quotients and
equivalence cycles, with the matrix of the second coordinate renumbered.

## Main results

* `FloerTheory.BorderedUniqueness.IsIdemCompatible.reindex`: compatible matrices.
* `FloerTheory.BorderedUniqueness.IsSplitQuotient.reindex`: the quotient.
* `FloerTheory.BorderedUniqueness.HasEquivalenceCycle.reindex`: its cycles.
-/

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A Y Y' X : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype X] {s : A → ZMod 2} {t : Y → ZMod 2} {t' : Y' → ZMod 2} (σ : Y' ≃ Y)
  (ht : ∀ y, t' y = t (σ y)) {e : {p : A × Y // s p.1 = t p.2} → X}
  {e' : {p : A × Y' // s p.1 = t' p.2} → X}
  (he : ∀ (p : {p : A × Y // s p.1 = t p.2}) (q : {p : A × Y' // s p.1 = t' p.2}),
    p.1.1 = q.1.1 → p.1.2 = σ q.1.2 → e' q = e p)
  {d : Matrix X X (ZMod 2)} {dA : Matrix A A (ZMod 2)} {dR : Matrix Y Y (ZMod 2)}

omit [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] in
include ht in
/-- The renumbered matrix is compatible. -/
theorem IsIdemCompatible.reindex (h : IsIdemCompatible t t dR) :
    IsIdemCompatible t' t' (dR.submatrix σ σ) :=
  fun y z hne => h _ _ (by rwa [ht, ht] at hne)

omit [Fintype A] [Fintype Y] [Fintype Y'] [Fintype X] in
include ht he in
/-- **Renumbered split quotients.** -/
theorem IsSplitQuotient.reindex (h : IsSplitQuotient e d dA dR) :
    IsSplitQuotient e' d dA (dR.submatrix σ σ) := by
  obtain ⟨hinj, hout, hblock⟩ := h
  have hval : ∀ q : {p : A × Y' // s p.1 = t' p.2},
      e' q = e ⟨(q.1.1, σ q.1.2), q.2.trans (ht _)⟩ := fun q => he _ q rfl rfl
  refine ⟨fun p q hpq => ?_, fun x hx q => ?_, fun p q => ?_⟩
  · rw [hval, hval] at hpq
    have h1 := congrArg Subtype.val (hinj hpq)
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h1
    exact Subtype.ext (Prod.ext h1.1 h1.2)
  · rw [hval]
    refine hout x ?_ _
    rintro ⟨p, rfl⟩
    exact hx ⟨⟨(p.1.1, σ.symm p.1.2), by rw [ht, σ.apply_symm_apply]; exact p.2⟩,
      he p _ rfl (σ.apply_symm_apply _).symm⟩
  · rw [hval p, hval q, hblock]
    simp only [Matrix.submatrix_apply, EmbeddingLike.apply_eq_iff_eq]

include ht he in
/-- **Renumbered equivalence cycles.** -/
theorem HasEquivalenceCycle.reindex (h : HasEquivalenceCycle e d dA dR) :
    HasEquivalenceCycle e' d dA (dR.submatrix σ σ) := by
  obtain ⟨c, hc, hm, cm, K, a, b, hK, ha, hb, cK, e₁, e₂⟩ := h
  have hq : quotientMatrix e' c = (quotientMatrix e c).submatrix id σ := by
    ext x y
    simp only [quotientMatrix, Matrix.submatrix_apply, id_eq]
    by_cases hxy : s x = t' y
    · rw [dif_pos hxy, dif_pos (hxy.trans (ht y)), he ⟨(x, σ y), hxy.trans (ht y)⟩ _ rfl rfl]
    · rw [dif_neg hxy, dif_neg fun h' => hxy (h'.trans (ht y).symm)]
  refine ⟨c, hc, ?_⟩
  rw [hq]
  refine ⟨fun x y hne => hm x _ (by rwa [← ht]), ?_, K.submatrix σ id, a, b.submatrix σ σ,
    fun y x hne => hK _ x (by rwa [← ht]), ha, fun y z hne => hb _ _ (by rwa [← ht, ← ht]),
    ?_, ?_, ?_⟩
  · calc dA * (quotientMatrix e c).submatrix id σ
        = (dA * quotientMatrix e c).submatrix id σ := rfl
      _ = (quotientMatrix e c * dR).submatrix id σ := by rw [cm]
      _ = _ := (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  · calc dR.submatrix σ σ * K.submatrix σ id = (dR * K).submatrix σ id :=
          Matrix.submatrix_mul_equiv _ _ _ _ _
      _ = (K * dA).submatrix σ id := by rw [cK]
      _ = _ := rfl
  · rw [Matrix.submatrix_mul_equiv, e₁, Matrix.submatrix_id_id]
  · calc K.submatrix σ id * (quotientMatrix e c).submatrix id σ
        = (K * quotientMatrix e c).submatrix σ σ := rfl
      _ = (1 + dR * b + b * dR).submatrix σ σ := by rw [e₂]
      _ = _ := by
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.submatrix_one_equiv σ]
        rfl

end FloerTheory.BorderedUniqueness
