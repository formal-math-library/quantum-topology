/-
Branching, compression and the action of the generators for the path idempotents of regular
tableaux on words.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveLagrange
import Canon.Lemmas.KazhdanWenzl.WordPathAdmissible
import Canon.Lemmas.KazhdanWenzl.WordPathContinuity

/-!
# Path idempotents on words at a root of unity: compression, generators

Let `q` be a unit of `ℂ`, for instance a root of unity, and let `S` be a standard tableau that is
regular at `q ^ 2` (`HeckeAlgebraB.ContentRep.IsRegular`). The family of the elements of `S` in
the Hecke algebras with parameters `p ^ 2` acts continuously on words at `q`, so the identities
on words that hold at the admissible parameters hold at `q`:

* `QuantumGroup.OqSL.exists_pathIdem_comp_comp`: a compression by the path idempotent of `S` is
  a scalar multiple of it;
* `QuantumGroup.OqSL.heckeEnd_T_comp_pathIdem_of_right`: a generator at two consecutive entries
  of `S` in one row acts on the path idempotent of `S` by `q ^ 2`, on the left.
-/

open CategoryTheory HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Polynomial

namespace QuantumGroup

namespace OqSL

section Regular

variable (q : ℂˣ) (n : ℕ) {m : ℕ}

/-- **Compression.** Between two copies of the path idempotent of a regular tableau every
element of the Hecke algebra acts on words as a multiple of the idempotent. -/
theorem exists_pathIdem_comp_comp {S : Std m} (hS : IsRegular (q ^ 2) n S)
    (h : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    ∃ c : ℂ, pathIdem q n m S ≫ heckeEnd q n m h ≫ pathIdem q n m S =
      c • pathIdem q n m S := by
  obtain ⟨x, rfl, hx⟩ := exists_wordContinuousAt n q h
  have hp := wordContinuousAt_pathElt n q hS
  obtain ⟨c, hc⟩ := WordContinuousAt.exists_wordRep_eq_smul ((hp.mul hx).mul hp) hp
    (fun p hp' => by
      obtain ⟨c, hc⟩ := exists_heckeEnd_pathElt_mul_mul_of_admissible p n hp' S (x p)
      exact ⟨c, by rw [← map_smul]; exact (heckeEnd_eq_iff p n m _ _).1 hc⟩)
    (fun h0 => by rw [map_mul, h0, mul_zero])
  refine ⟨c, ?_⟩
  have h1 : heckeEnd q n m (pathElt q n m S * x q * pathElt q n m S) =
      heckeEnd q n m (c • pathElt q n m S) :=
    (heckeEnd_eq_iff q n m _ _).2 (by rw [map_smul]; exact hc)
  rw [map_mul, map_mul, map_smul, End.mul_def, End.mul_def] at h1
  exact h1

/-- A generator at two consecutive entries of a regular tableau the second of which lies
directly to the right of the first, followed by the path idempotent of the tableau, is `q ^ 2`
times the path idempotent. -/
theorem heckeEnd_T_comp_pathIdem_of_right {S : Std m} (hS : IsRegular (q ^ 2) n S)
    (i : Fin (m - 1))
    (h : S.box (TensorRep.posR i) =
      ((S.box (TensorRep.posL i)).1, (S.box (TensorRep.posL i)).2 + 1)) :
    heckeEnd q n m (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) ≫ pathIdem q n m S =
      ((q : ℂ) ^ 2) • pathIdem q n m S := by
  have hp := wordContinuousAt_pathElt n q hS
  have hc : ContinuousAt (fun p : ℂˣ => (p : ℂ) ^ 2) q :=
    (Units.continuous_val.pow 2).continuousAt
  have h' := (hp.mul (wordContinuousAt_T n i q)).heckeEnd_eq (hp.smul hc) fun p hp' =>
    heckeEnd_pathElt_mul_T_of_right_of_admissible p n hp' S i h
  rw [map_mul, map_smul, End.mul_def] at h'
  exact h'

end Regular

end OqSL

end QuantumGroup
