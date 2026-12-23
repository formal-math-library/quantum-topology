import Canon.Lemmas.Links2.Ptolemy.Minor
import Canon.Lemmas.Ptolemy.Hexagon.Frames
import Canon.Lemmas.Ptolemy.Hexagon.TupleFaces

/-!
# Determinants of initial columns

The proofs write the determinant of the first `t₀` columns of a matrix, the first `t₁` columns of
another one, and so on, separately for two, three, four and five matrices or cosets. All of them are
the official `Published2.Ptolemy.minor` and `Published2.Ptolemy.coordinate`, which take any number
of matrices or cosets.

## Main results

* `Published2.Links.Ptolemy.blockDet_eq`, `hexagonMinor_eq`: matrices.
* `Published2.Links.Ptolemy.cosetDet_eq`, `cosetPairDet_eq`: cosets.
* `Published2.Links.Ptolemy.quadGeneric_iff`, `fiveGeneric_iff`: generic tuples of cosets.
* `Published2.Links.Ptolemy.faceIndexEquiv`, `hasLogMinors_iff`: logarithms on a triangle.
-/

open Matrix _root_.Ptolemy

namespace Published2.Links.Ptolemy

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The official determinant of initial columns, when the columns are given as one sequence. -/
theorem minor_eq_seqDet {k : ℕ} (A : Fin (k + 1) → Matrix (Fin n) (Fin n) R) {t : Fin (k + 1) → ℕ}
    (ht : ∑ i, t i = n) {U : ℕ → Fin n → R} (hU : ∀ (i : Fin (k + 1)) (x : ℕ), x < t i →
      U (∑ l : Fin i, t (Fin.castLE i.2.le l) + x) = colSeq (A i) x) :
    Ptolemy.minor A t ht = seqDet U := by
  rw [Ptolemy.minor, seqDet]
  congr 1
  ext r j
  have h := finSigmaFinEquiv_apply (finSigmaFinEquiv.symm (Fin.cast ht.symm j))
  rw [Equiv.apply_symm_apply, Fin.val_cast] at h
  rw [Matrix.of_apply, Matrix.of_apply, h, hU _ _ (finSigmaFinEquiv.symm _).2.2]
  exact (colSeq_apply _ _ _).symm

/-- **The determinant of the first members of four sequences of vectors is the official determinant
of initial columns** of the matrices with these columns. -/
theorem blockDet_eq (c : Fin 4 → ℕ → Fin n → R) {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) :
    blockDet c t = Ptolemy.minor (k := 3) (fun i => Matrix.of fun r j => c i j r) t ht := by
  refine (minor_eq_seqDet _ ht fun i x hx => ?_).symm
  have hn : x < n := hx.trans_le
    (ht ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hs : ∑ l : Fin i, t (Fin.castLE i.2.le l) = blockStart t i := by
    fin_cases i <;> simp [blockStart, Fin.sum_univ_succ]
  rw [hs, blockCol_start_add c hx]
  ext r
  rw [colSeq_apply _ hn, Matrix.of_apply]

/-- The determinant of the first members of three sequences of vectors. -/
theorem blockDet_three_eq (A : Fin 3 → Matrix (Fin n) (Fin n) R) {t : Fin 3 → ℕ}
    (ht : ∑ i, t i = n) :
    blockDet ![colSeq (A 0), colSeq (A 1), colSeq (A 2), 0] ![t 0, t 1, t 2, 0] =
      Ptolemy.minor (k := 2) A t ht := by
  refine (minor_eq_seqDet _ ht fun i x hx => ?_).symm
  fin_cases i <;> simp [Fin.sum_univ_succ, blockCol] at hx ⊢ <;>
    intros <;> first | omega | (split_ifs <;> first | rfl | omega)

/-- **The minors of the corner frames of a hexagon are the official determinants** of their initial
columns. -/
theorem hexagonMinor_eq (H : Hexagon n) {a b c : ℕ} (h : ∑ i, ![a, b, c] i = n) :
    H.minor a b c = Ptolemy.minor (k := 2) ![H.A01, H.A12, H.A20] ![a, b, c] h :=
  blockDet_three_eq ![H.A01, H.A12, H.A20] h

/-- **The coordinates of four cosets in the proofs are the official Ptolemy coordinates.** -/
theorem cosetDet_eq (q : Fin 4 → Coset n) {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) :
    cosetDet q t = Ptolemy.coordinate (k := 3) q t ht := by
  rw [cosetDet, blockDet_eq _ ht, Ptolemy.coordinate]
  congr 1
  ext i r j
  exact colSeq_apply _ j.2 r

/-- **The coordinates of two cosets in the proofs are the official Ptolemy coordinates.** -/
theorem cosetPairDet_eq (x y : Coset n) {a b : ℕ} (h : ∑ i, ![a, b] i = n) :
    cosetPairDet x y a b = Ptolemy.coordinate (k := 1) ![x, y] ![a, b] h := by
  refine (minor_eq_seqDet _ h fun i x hx => ?_).symm
  fin_cases i <;> simp [blockCol] at hx ⊢ <;> omega

/-- **Four cosets are generic in the proofs exactly when they are officially.** -/
theorem quadGeneric_iff (q : Fin 4 → Coset n) : QuadGeneric q ↔ Ptolemy.IsGeneric (k := 3) q :=
  forall₂_congr fun _ ht => by rw [cosetDet_eq q ht]

/-- **Five cosets are generic in the proofs exactly when they are officially.** -/
theorem fiveGeneric_iff (q : Fin 5 → Coset n) : FiveGeneric q ↔ Ptolemy.IsGeneric (k := 4) q := by
  refine forall₂_congr fun t ht => ?_
  rw [Ptolemy.coordinate, minor_eq_seqDet _ ht fun i x hx => ?_]
  fin_cases i <;> simp [Fin.sum_univ_succ, fiveCol, concatSeq, blockCol, fiveCosetCols] at hx ⊢ <;>
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- **The integral points of a triangle in the proofs are the official ones** of a `2`-simplex. -/
def faceIndexEquiv : FaceIndex n ≃ Ptolemy.Index 2 n where
  toFun t := ⟨t.val, t.property⟩
  invFun t := ⟨t.1, t.2⟩

/-- **Numbers on a triangle are logarithms of the minors of three matrices in the proofs exactly
when they officially lift the Ptolemy coordinates** of the cosets of the matrices. All matrices with
such logarithms have determinant one. -/
theorem hasLogMinors_iff (A : Fin 3 → SpecialLinearGroup (Fin n) ℂ) (ℓ : Ptolemy.Index 2 n → ℂ) :
    HasLogMinors (fun i => (A i).1) (ℓ ∘ faceIndexEquiv) ↔
      Ptolemy.IsLift (k := 2) (fun i => (A i : Coset n)) ℓ := by
  have key (t : Fin 3 → ℕ) (ht : ∑ i, t i = n) :
      tripleDet (colSeq (A 0).1) (colSeq (A 1).1) (colSeq (A 2).1) (t 0) (t 1) (t 2) =
        Ptolemy.coordinate (k := 2) (fun i => (A i : Coset n)) t ht :=
    (blockDet_three_eq (fun i => (A i).1) ht).trans (Ptolemy.coordinate_mk A t ht).symm
  refine ⟨fun h t => ?_, fun h t ht => ?_⟩
  · rw [← key, h t.1 t.2.1, faceLog, dif_pos t.2]
    rfl
  · by_cases hv : ∀ i, t i ≠ n
    · rw [key t ht, ← h ⟨t, ht, hv⟩, faceLog, dif_pos ⟨ht, hv⟩]
      rfl
    · push Not at hv
      obtain ⟨i, hi⟩ := hv
      obtain rfl : t = Pi.single i n := by
        rw [Fin.sum_univ_three] at ht
        funext j
        fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega
      rw [faceLog_single, Complex.exp_zero]
      fin_cases i <;>
        simp [tripleDet_all_left, tripleDet_all_middle, tripleDet_all_right, seqDet_colSeq]

end Published2.Links.Ptolemy
