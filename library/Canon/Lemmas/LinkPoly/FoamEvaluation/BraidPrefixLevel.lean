/-
The level at an index of a drawn braid closure from the first level and the choices before it.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylEvents

/-!
# Levels after the first letters

The choices at the present letters before an index lead from the first level to that of the index.

* `GlFoam.Vinyl.bottomLevel_take`: the level after the first letters.
-/

namespace GlFoam

namespace Vinyl

variable {k n : ℕ} {K : Type*} [DecidableEq K] {pos : Fin n → ℕ} {wd : Fin n → Bool}
  {a : Fin (n + 1) → Fin k → K}

/-- The present letters before an index lead from the first level to that of the index. -/
theorem bottomLevel_take (hp : ∀ d, pos d + 1 < k)
    (ha : ∀ d, IsStep pos wd d (a d.castSucc) (a d.succ)) :
    ∀ c : ℕ, ∀ hc : c ≤ n,
      bottomLevel ((((List.finRange n).take c).filter wd).map pos) (a 0)
          ((((List.finRange n).take c).filter wd).map fun d => decide (a d.succ ≠ a d.castSucc)) =
        a ⟨c, Nat.lt_succ_of_le hc⟩
  | 0, _ => rfl
  | c + 1, hc => by
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_finRange,
      List.filter_append, List.map_append, List.map_append, bottomLevel_append _ _ _ _ _ (by simp),
      bottomLevel_take hp ha c (by omega)]
    have h := ha ⟨c, hc⟩
    cases hw : wd ⟨c, hc⟩
    · rw [IsStep, hw, if_neg Bool.false_ne_true] at h
      simpa [hw, bottomLevel] using h.symm
    · simpa [hw, bottomLevel] using (h.eq_crossLevel (hp _) hw).symm

end Vinyl

end GlFoam
