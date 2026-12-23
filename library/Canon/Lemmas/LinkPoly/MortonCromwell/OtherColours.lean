import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.AltClosing
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.AltCrossing
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymClosed0
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymClosed1
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymClosed2
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymClosed3
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymClosing
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymCrossing0
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymCrossing1
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymCrossing2
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymCrossing3
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymPre0
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymPre1
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymPre2
import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.SymPre3
import Canon.Lemmas.LinkPoly.MortonCromwell.ColourSum
import Canon.Lemmas.LinkPoly.MortonCromwell.TableMatrix

/-!
# The two words on the symmetric and the antisymmetric colour

On these colours the closed middle piece commutes with the crossing, so the diagonal entries of
the open closures of colours of the two words agree.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter Sparse

attribute [local instance] prime_oneHundredOne

/-- On a colour on which the closed middle piece commutes with the crossing the two words have the
same diagonal entries. -/
theorem colourOpen_eq_of_commute {o n c : ℕ} [NeZero (n * n)] (ho : o + n ≤ 64)
    (hcol : ∀ x : Fin 64, colourIndex x.val = c ↔ o ≤ x.val ∧ x.val < o + n)
    {S S' E : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)}
    (hS : Restricts (colourEmb o n ho) colourCrossing S) (hinv : S * S' = 1)
    (hE : closeThird (fun x : Fin n => (colourWeight (o + x.val) : ZMod 101))
      (wordMatrix S S' 3 middleWord) = E)
    (hcomm : E * S = S * E) (a : Fin n) :
    colourOpen kinoshitaTerasakaWord (colourEmb o n ho a) (colourEmb o n ho a) =
      colourOpen conwayWord (colourEmb o n ho a) (colourEmb o n ho a) := by
  have hS' := restricts_colourCrossingInv _ _ _ hS hinv
  rw [colourOpen_apply_emb ho hcol hS hS' isSingleCycle_kinoshitaTerasakaWord,
    colourOpen_apply_emb ho hcol hS hS' isSingleCycle_conwayWord, oneTangle_conwayWord _ _ _ hE,
    oneTangle_kinoshitaTerasakaWord _ _ _ hE, Matrix.mul_assoc S' E S, hcomm, ← Matrix.mul_assoc,
    mul_eq_one_symm hinv, Matrix.one_mul]

/-- The two words agree on the symmetric colour. -/
theorem colourOpen_sym (a : Fin 20) :
    colourOpen kinoshitaTerasakaWord (colourEmb 40 20 (by omega) a) (colourEmb 40 20 (by omega) a) =
      colourOpen conwayWord (colourEmb 40 20 (by omega) a) (colourEmb 40 20 (by omega) a) := by
  refine colourOpen_eq_of_commute (c := 2) (S := colMatrix 20 (tableCol Tables.symCross 20))
    (S' := colMatrix 20 (tableCol Tables.symCrossInv 20))
    (E := colMatrix 20 (tableCol Tables.symClosed 20)) _ ?_ ?_ ?_ ?_ ?_ a
  · decide +kernel
  · exact restricts_colourCrossing _ _ (crossing_apply_of_checked (by omega)
      (vec_eq_of_quarters (q := 100) rfl symCross_checked0 symCross_checked1 symCross_checked2
        symCross_checked3))
  · exact (colMatrix_mul_of_checked (n := 20) symCross_inv_checked).trans colMatrix_one
  · exact closeThird_of_checked (μ' := fun x => colourWeight (40 + x)) (fun _ => rfl)
      (colMatrix_mul_of_checked symCrossSq_checked)
      (colMatrix_mul_of_checked symCrossInvSq_checked)
      (vec_eq_of_quarters (q := 100) rfl symPre_checked0 symPre_checked1 symPre_checked2
        symPre_checked3)
      (vec_eq_of_quarters (q := 100) rfl symClosed_checked0 symClosed_checked1 symClosed_checked2
        symClosed_checked3)
  · exact colMatrix_mul_eq_mul_of_checked symClosed_comm_checked

/-- The two words agree on the antisymmetric colour. -/
theorem colourOpen_alt (a : Fin 4) :
    colourOpen kinoshitaTerasakaWord (colourEmb 60 4 (by omega) a) (colourEmb 60 4 (by omega) a) =
      colourOpen conwayWord (colourEmb 60 4 (by omega) a) (colourEmb 60 4 (by omega) a) := by
  refine colourOpen_eq_of_commute (c := 3) (S := colMatrix 4 (tableCol Tables.altCross 4))
    (S' := colMatrix 4 (tableCol Tables.altCrossInv 4))
    (E := colMatrix 4 (tableCol Tables.altClosed 4)) _ ?_ ?_ ?_ ?_ ?_ a
  · decide +kernel
  · exact restricts_colourCrossing _ _ (crossing_apply_of_checked (by omega) fun j hj =>
      of_checkCols altCross_checked j (Nat.zero_le _) (by omega))
  · exact (colMatrix_mul_of_checked (n := 4) altCross_inv_checked).trans colMatrix_one
  · exact closeThird_of_checked (μ' := fun x => colourWeight (60 + x)) (fun _ => rfl)
      (colMatrix_mul_of_checked altCrossSq_checked)
      (colMatrix_mul_of_checked altCrossInvSq_checked)
      (fun j hj => of_checkCols altPre_checked j (Nat.zero_le _) (by omega))
      (fun j hj => of_checkCols altClosed_checked j (Nat.zero_le _) (by omega))
  · exact colMatrix_mul_eq_mul_of_checked altClosed_comm_checked

end LinkPoly.MortonCromwell
