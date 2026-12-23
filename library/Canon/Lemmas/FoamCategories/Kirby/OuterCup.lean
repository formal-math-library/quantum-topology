import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves

/-!
# Turnbacks as caps and cups

A turnback is a cap followed by a cup, however the numbers of strands beside them are written.

## Main results

* `FoamCat.DottedTL.turnback_eq`: a turnback through any name of the middle object.
-/

noncomputable section

namespace FoamCat.DottedTL

open CategoryTheory PresentedBicategory

variable {k : Type} [CommRing k]

/-- A turnback is a cap followed by a cup, however the number of strands between them is
written. -/
theorem turnback_eq {n m a b : ℕ} (i : Fin n) (ha : a = i) (hb : b = n - 1 - i)
    (h₁ : a + DottedTLGen.cap.dom + b = n + 1) (h₂ : a + DottedTLGen.cap.cod + b = m)
    (h₃ : a + DottedTLGen.cup.dom + b = m) (h₄ : a + DottedTLGen.cup.cod + b = n + 1) :
    turnback (k := k) i = gen .cap a b h₁ h₂ ≫ gen .cup a b h₃ h₄ := by
  obtain rfl : m = n - 1 := by
    simp only [DottedTLGen.cod] at h₂
    omega
  subst ha hb
  rfl

end FoamCat.DottedTL
