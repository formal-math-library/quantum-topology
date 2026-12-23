/-
A rung of E is left adjoint to the rung of F.
-/
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# A rung of `E` is left adjoint to the rung of `F`

* `FoamCat.isWebAdjoint_rung`: the unit cups the digon on the right upright and zips it with the
  left one, the counit unzips the right upright and caps the left one.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A rung of `E` of label `1` is left adjoint to that of `F`. -/
theorem isWebAdjoint_rung (L : List ℕ) (a b : ℕ) (R : List ℕ) (ha : a + 1 ≤ n) (hb : b + 1 ≤ n) :
    IsWebAdjoint k n (some (eraseZeros (L ++ [a, b + 1] ++ R)))
      (some (eraseZeros (L ++ [a + 1, b] ++ R))) (eRung L a b 1) (fRung L a b 1)
      (placed k [] (L ++ [a]) (.cup 1 b) R [] *
        placed k (mergeWord (L ++ [a]) 1 b) L (.zip a 1) (b :: R) (splitWord (L ++ [a]) 1 b))
      (placed k (mergeWord L a 1) (L ++ [a]) (.unzip 1 b) R (splitWord L a 1) *
        placed k [] L (.cap a 1) (b :: R) []) := by
  have h₁ := isWebAdjoint_split (k := k) (L ++ [a]) 1 b R (n := n) (by omega)
  have h₂ := isWebAdjoint_merge (k := k) L a 1 (b :: R) (n := n) ha
  simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_comm 1 b] at h₁ h₂ ⊢
  simpa [eRung, fRung, placed] using h₁.comp h₂

end FoamCat
