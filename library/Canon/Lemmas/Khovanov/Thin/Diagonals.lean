/-
The reduced homology of a thin oriented diagram.
-/
import Canon.Lemmas.Khovanov.ReducedDiagonal
import Canon.Lemmas.Khovanov.ReducedTorsionFree
import Canon.Lemmas.Khovanov.Thin.Oriented

/-!
# The diagonals of a thin oriented diagram

For a diagram with bracket homology on the two diagonals given by the corner signature, let `a`
be half the sum of the corner signature and the writhe of an orientation.  The homology of the
oriented diagram lies on `a ± 1` and the reduced homology on `a`; over the integers the latter is
free if the diagram is thin over every residue field.

## Main results

* `KhovanovB.subsingleton_homology_of_thin`, `KhovanovB.subsingleton_reducedHomology_of_thin`;
* `KhovanovB.free_reducedHomology_of_thin`.
-/

open Diagram Goeritz

namespace KhovanovB

universe u

variable {D : PD} (o : D.Orientation) {a : ℤ}

/-- The homology of a thin oriented diagram lies on two diagonals. -/
theorem subsingleton_homology_of_thin {R : Type u} [CommRing R]
    (h : ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig D - D.numCrossings - 2 →
      2 * (j - 2 * i) ≠ cornerSig D - D.numCrossings + 2 →
        Subsingleton (bracketHomology R D i j))
    (ha : 2 * a = cornerSig D + D.writhe o) (i j : ℤ) (h₁ : j - 2 * i ≠ a - 1)
    (h₂ : j - 2 * i ≠ a + 1) : Subsingleton (homology R D o i j) :=
  (bracketHomology_thin_iff_homology R D o).1 h i j (by omega) (by omega)

/-- The reduced homology of a thin oriented diagram lies on one diagonal, for every marked
arc. -/
theorem subsingleton_reducedHomology_of_thin {R : Type u} [CommRing R] (p : D.Edge)
    (h : ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig D - D.numCrossings - 2 →
      2 * (j - 2 * i) ≠ cornerSig D - D.numCrossings + 2 →
        Subsingleton (bracketHomology R D i j))
    (ha : 2 * a = cornerSig D + D.writhe o) :
    ∀ i j : ℤ, j - 2 * i ≠ a → Subsingleton (reducedHomology R D o p i j) :=
  (homology_twoDiagonals_iff R p D.isPlanar o a).1 (subsingleton_homology_of_thin o h ha)

/-- Half the sum of the corner signature and the writhe of a diagram whose sum at minus one is not
zero is an integer. -/
theorem exists_two_mul_eq_cornerSig_add_writhe (hD : oneCircleSum D ≠ 0) :
    ∃ a : ℤ, 2 * a = cornerSig D + D.writhe o := by
  obtain ⟨k, hk, -⟩ := exists_oneCircleSum_eq_zpow_mul_norm hD
  have hn := card_sign_add D o
  exact ⟨((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ) - k,
    by rw [LinkPoly.writhe_eq_sub]; linarith⟩

/-- The reduced integral homology of a diagram that is thin over every ring is free of finite
rank. -/
theorem free_reducedHomology_of_thin (p : D.Edge)
    (hD : ∀ (R : Type) [CommRing R], oneCircleSum D ≠ 0 ∧
      ∀ i j : ℤ, 2 * (j - 2 * i) ≠ cornerSig D - D.numCrossings - 2 →
        2 * (j - 2 * i) ≠ cornerSig D - D.numCrossings + 2 →
          Subsingleton (bracketHomology R D i j)) (i j : ℤ) :
    Module.Free ℤ (reducedHomology ℤ D o p i j) ∧
      Module.Finite ℤ (reducedHomology ℤ D o p i j) := by
  obtain ⟨a, ha⟩ := exists_two_mul_eq_cornerSig_add_writhe o (hD ℤ).1
  exact free_reducedHomology_int p D.isPlanar o
    (subsingleton_reducedHomology_of_thin o p (hD ℤ).2 ha)
    (fun q _ => subsingleton_reducedHomology_of_thin o p (hD (ZMod q)).2 ha) i j

end KhovanovB
