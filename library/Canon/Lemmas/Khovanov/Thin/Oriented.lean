/-
Two diagonals placed by the corner signature and the writhe.
-/
import Canon.Lemmas.Goeritz.Alternating
import Canon.Lemmas.Goeritz.AlternatingDeterminant
import Canon.Lemmas.Khovanov.Thin.AlternatingThin
import Canon.Lemmas.LinkPoly.StateSumBridge

/-!
# Two diagonals placed by the corner signature and the writhe

Let `cs` be the corner signature of a diagram with `n` crossings and `w` the writhe for an
orientation.  The bracket homology lives on the diagonals `(cs - n) / 2 ± 1` of `j - 2 * i`
exactly when the homology of the oriented diagram lives on `(cs + w) / 2 ± 1`.  This is the case
for every connected alternating diagram.

## Main results

* `KhovanovB.bracketHomology_thin_iff_homology`: the shift;
* `KhovanovB.thin_of_isAlternating`: connected alternating diagrams.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R]

/-- The numbers of crossings of the two signs add up to the number of crossings. -/
theorem card_sign_add (D : PD) (o : D.Orientation) :
    ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ) +
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = D.numCrossings := by
  have h : (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1) =
      Finset.univ.filter fun c => ¬D.sign o c = 1 :=
    Finset.filter_congr fun c _ => by rcases D.sign_eq_one_or o c with h | h <;> simp [h]
  rw [h, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]

/-- The bracket homology lies on the two diagonals given by the corner signature exactly when
the homology of the oriented diagram lies on those given by it and the writhe. -/
theorem bracketHomology_thin_iff_homology (D : PD) (o : D.Orientation) :
    (∀ i j : ℤ, 2 * (j - 2 * i) ≠ Goeritz.cornerSig D - D.numCrossings - 2 →
        2 * (j - 2 * i) ≠ Goeritz.cornerSig D - D.numCrossings + 2 →
          Subsingleton (bracketHomology R D i j)) ↔
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ Goeritz.cornerSig D + D.writhe o - 2 →
        2 * (j - 2 * i) ≠ Goeritz.cornerSig D + D.writhe o + 2 →
          Subsingleton (homology R D o i j) := by
  have hn := card_sign_add D o
  rw [LinkPoly.writhe_eq_sub]
  unfold homology
  generalize ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) = b
    at hn ⊢
  generalize ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ) = a
    at hn ⊢
  refine ⟨fun h i j h₁ h₂ => h _ _ (by omega) (by omega), fun h i j h₁ h₂ => ?_⟩
  have := h (i - b) (j + a - 2 * b) (by omega) (by omega)
  rwa [sub_add_cancel, show j + a - 2 * b - a + 2 * b = j by ring] at this

/-- The corner signature of a connected alternating diagram. -/
theorem cornerSig_sub_numCrossings_of_isAlternating {D : PD} (halt : D.IsAlternating)
    (hc : D.IsConnected) :
    Goeritz.cornerSig D - D.numCrossings = 2 - 2 * (D.numCircles (fun _ => false) : ℤ) := by
  have h := halt.numCircles_add_numCircles D.isPlanar
  rw [D.isConnected_iff_numPieces_add_loops.1 hc] at h
  rw [Goeritz.cornerSig_eq_of_isAlternating halt]
  omega

/-- **A connected alternating diagram is thin.**  Its sum at minus one is not zero and its bracket
homology lives on the two diagonals given by the corner signature. -/
theorem thin_of_isAlternating {D : PD} (halt : D.IsAlternating) (hc : D.IsConnected) :
    Goeritz.oneCircleSum D ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ Goeritz.cornerSig D - D.numCrossings - 2 →
        2 * (j - 2 * i) ≠ Goeritz.cornerSig D - D.numCrossings + 2 →
          Subsingleton (bracketHomology R D i j) := by
  refine ⟨Goeritz.oneCircleSum_ne_zero_of_isAlternating halt hc, fun i j h₁ h₂ => ?_⟩
  have hcs := cornerSig_sub_numCrossings_of_isAlternating halt hc
  exact subsingleton_bracketHomology_of_isAlternating R halt hc i j (by omega) (by omega)

end KhovanovB
