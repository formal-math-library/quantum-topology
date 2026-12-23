/-
Null vectors and the indices of vertical reflections of affine Coxeter groups.
-/
import Canon.Lemmas.Links3.Coxeter.VerticalSequence
import Canon.Published3.Coxeter.NullVector
import Canon.Published3.Coxeter.VerticalReflection

/-!
# Null vectors and vertical reflections

The proofs about affine Artin groups choose one null vector of an irreducible affine Coxeter matrix,
and number the vertical reflections of a Coxeter element by the translates of the projective roots.
The official null vectors are the positive multiples of the chosen one, and the number of a
reflection is its official index, counted from one.

## Main results

* `Published3.Links.VerticalReflections.isNullVector_iff`: null vectors.
* `Published3.Links.VerticalReflections.vertIndex_eq_some_iff`: indices.
-/

namespace Published3.Links.VerticalReflections

open GarsideBaxter Published3.Coxeter

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- **Null vectors.**  The null vectors of an irreducible affine Coxeter matrix are the positive
multiples of the one that the proofs choose. -/
theorem isNullVector_iff (hM : M.IsIrreducibleAffine) {δ : B → ℝ} :
    IsPositiveNullVector M.geometricCartanMatrix δ ↔ ∃ a : ℝ, 0 < a ∧ δ = a • nullVector M := by
  constructor
  · rintro ⟨hpos, h0⟩
    obtain ⟨s⟩ := hM.1.nonempty
    exact ⟨_, div_pos (hpos s) (nullVector_pos hM s), eq_smul_nullVector_of_mulVec_eq_zero hM h0 s⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun s => mul_pos ha (nullVector_pos hM s), by simp [Matrix.mulVec_smul]⟩

/-- **Indices of vertical reflections.**  The index of the proofs is the official one, counted from
one. -/
theorem vertIndex_eq_some_iff (hM : M.IsIrreducibleAffine) {l : List B} (hl : l.Nodup)
    (hmem : ∀ b, b ∈ l) {t : M.Group} {n : ℤ} :
    vertIndex M l t = some n ↔ periodicInvSeq M.toCoxeterSystem l (n - 1) = t := by
  obtain ⟨b⟩ := hM.1.nonempty
  have hn : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_of_mem (hmem b)
  refine VerticalSequence.vertIndex_eq_some_iff (fun i hi => ?_) (fun k => ?_) hM hl hmem
  · have h1 : (i : ℤ) < l.length := by exact_mod_cast hi
    rw [periodicInvSeq, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg i) h1,
      Int.emod_eq_of_lt (Int.natCast_nonneg i) h1, CoxeterSystem.getD_leftInvSeq]
    simp [hi]
  · rw [periodicInvSeq, periodicInvSeq, Int.add_emod_right,
      Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hn.ne', zpow_add_one,
      (Commute.refl _).zpow_left _ |>.eq]
    group

end Published3.Links.VerticalReflections
