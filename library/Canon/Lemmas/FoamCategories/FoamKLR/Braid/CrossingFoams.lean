/-
The crossings of rungs of two neighbouring colours as foams.
-/
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.NormalForm

/-!
# The crossings of rungs of two neighbouring colours

* `FoamCat.crossUpFoam_eq`, `FoamCat.crossDownFoam_eq`: the crossings are a square and the
  exchanges; they join `E_i E_{i+1}` and `E_{i+1} E_i` by `FoamCat.crossUpFoam_mem`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] (L : List ℕ) (a b c : ℕ) (R : List ℕ)

/-- The crossing from `E_i E_{i+1}` is the square followed by the exchanges. -/
theorem crossUpFoam_eq :
    crossUpFoam k L a b c R = whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
      (squareToN k (L ++ [a]) 1 1 b (c :: R)) * upExchanges k L a b c R := by
  simp [crossUpFoam, upExchanges, mul_assoc]

/-- The crossing from `E_{i+1} E_i` is the exchanges followed by the square. -/
theorem crossDownFoam_eq :
    crossDownFoam k L a b c R = downExchanges k L a b c R *
      whisk k (mergeWord L a 1) (splitWord (L ++ [a, b + 1]) 1 c)
        (squareToI k (L ++ [a]) 1 1 b (c :: R)) := by
  simp [crossDownFoam, downExchanges, mul_assoc]

end FoamCat
