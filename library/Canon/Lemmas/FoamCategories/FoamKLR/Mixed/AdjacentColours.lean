/-
Dots and double crossings of rungs of neighbouring colours.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.CrossingFoams
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.SquareExchanges

/-!
# Dots and double crossings of rungs of neighbouring colours

* `FoamCat.dotFoam_upWeb`, `FoamCat.dotFoam_downWeb`: the dots on the rungs of the two webs.
* `FoamCat.upDot_mul_crossUpFoam`, `FoamCat.downDot_mul_crossDownFoam`: dots slide through the
  crossings.
* `FoamCat.crossUpFoam_mul_crossDownFoam`, `FoamCat.crossDownFoam_mul_crossUpFoam`,
  `FoamCat.downDot_eq_of_lt`: the double crossings.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {a b c : ℕ} {R : List ℕ}

/-- The dots on the rungs of `E_i E_{i+1}`. -/
theorem dotFoam_upWeb :
    whisk k [] (eRung (L ++ [a]) (b + 1) c 1) (dotFoam k L a (b + 1) (c :: R)) =
        upDotI k L a b c R ∧
      whisk k (eRung L a (b + 1) 1) [] (dotFoam k (L ++ [a]) (b + 1) c R) =
        upDotJ k L a b c R := by
  constructor <;>
    simp [dotFoam, placed, upDotI, upDotJ, eRung, squareI, whisk_whisk, Nat.add_comm 1 b]

/-- The dots on the rungs of `E_{i+1} E_i`. -/
theorem dotFoam_downWeb :
    whisk k (eRung (L ++ [a + 1]) b c 1) [] (dotFoam k L a b ((c + 1) :: R)) =
        downDotI k L a b c R ∧
      whisk k [] (eRung L a b 1) (dotFoam k (L ++ [a + 1]) b c R) = downDotJ k L a b c R := by
  constructor <;> simp [dotFoam, placed, downDotI, downDotJ, eRung, whisk_whisk]

/-- The dots slide through the crossing from `E_i E_{i+1}`. -/
theorem upDot_mul_crossUpFoam (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upWeb L a b c) (downWeb L a b c)
        (upDotI k L a b c R * crossUpFoam k L a b c R)
        (crossUpFoam k L a b c R * downDotI k L a b c R) ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upWeb L a b c)
        (downWeb L a b c) (upDotJ k L a b c R * crossUpFoam k L a b c R)
        (crossUpFoam k L a b c R * downDotJ k L a b c R) := by
  obtain ⟨s₁, s₂⟩ := upDot_mul_upSquare (k := k) (L := L) (a := a) (c := c) (R := R) hb
  have e₁ := squareDotI_mul_upExchanges (k := k) (L := L) (c := c) (R := R) ha
    (show b + 1 ≤ n by omega)
  have e₂ := squareDotJ_mul_upExchanges (k := k) (L := L) (c := c) (R := R) ha
    (show b + 1 ≤ n by omega)
  have mX := upExchanges_mem (k := k) (L := L) (c := c) (R := R) ha (show b + 1 ≤ n by omega)
  have mS := upSquare_mem (k := k) (L := L) (a := a) (c := c) (R := R) hb
  simp only [crossUpFoam_eq, ← mul_assoc]
  constructor
  · refine (s₁.mul_right mX).trans ?_
    simpa only [mul_assoc] using FoamEq.mul_left mS.1 e₁
  · refine (s₂.mul_right mX).trans ?_
    simpa only [mul_assoc] using FoamEq.mul_left mS.1 e₂

/-- The dots slide through the crossing from `E_{i+1} E_i`. -/
theorem downDot_mul_crossDownFoam (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c) (upWeb L a b c)
        (downDotI k L a b c R * crossDownFoam k L a b c R)
        (crossDownFoam k L a b c R * upDotI k L a b c R) ∧
      FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
        (upWeb L a b c) (downDotJ k L a b c R * crossDownFoam k L a b c R)
        (crossDownFoam k L a b c R * upDotJ k L a b c R) := by
  obtain ⟨s₁, s₂⟩ := squareDot_mul_downSquare (k := k) (L := L) (a := a) (c := c) (R := R) hb
  obtain ⟨e₁, e₂⟩ := downDot_mul_downExchanges (k := k) (L := L) (c := c) (R := R) ha
    (show b + 1 ≤ n by omega)
  have mX := downExchanges_mem (k := k) (L := L) (c := c) (R := R) ha (show b + 1 ≤ n by omega)
  have mS := upSquare_mem (k := k) (L := L) (a := a) (c := c) (R := R) hb
  simp only [crossDownFoam_eq, ← mul_assoc]
  constructor
  · refine (e₁.mul_right mS.2).trans ?_
    simpa only [mul_assoc] using FoamEq.mul_left mX s₁
  · refine (e₂.mul_right mS.2).trans ?_
    simpa only [mul_assoc] using FoamEq.mul_left mX s₂

/-- The double crossing on `E_i E_{i+1}` is the difference of the dots. -/
theorem crossUpFoam_mul_crossDownFoam (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (upWeb L a b c) (upWeb L a b c)
      (crossUpFoam k L a b c R * crossDownFoam k L a b c R)
      (upDotJ k L a b c R - upDotI k L a b c R) := by
  simpa only [crossUpFoam_eq, crossDownFoam_eq] using
    upSquare_exchanges_mul (k := k) (L := L) (c := c) (R := R) ha hb

/-- The double crossing on `E_{i+1} E_i` is the difference of the dots. -/
theorem crossDownFoam_mul_crossUpFoam (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
      (downWeb L a b c) (crossDownFoam k L a b c R * crossUpFoam k L a b c R)
      (downDotJ k L a b c R - downDotI k L a b c R) := by
  simpa only [crossUpFoam_eq, crossDownFoam_eq, if_pos hb] using
    downExchanges_square_mul (k := k) (L := L) (c := c) (R := R) ha (show b + 1 ≤ n by omega)

/-- On `E_{i+1} E_i` the two dots agree when the middle upright carries `n`. -/
theorem downDot_eq_of_lt (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) (h : n < b + 2) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1] ++ R))) (downWeb L a b c)
      (downWeb L a b c) 0 (downDotJ k L a b c R - downDotI k L a b c R) := by
  simpa only [if_neg (show ¬ b + 2 ≤ n by omega)] using
    downExchanges_square_mul (k := k) (L := L) (c := c) (R := R) ha hb

end FoamCat
