import Canon.Lemmas.KhovanovRozansky.Rasmussen.SoergelSide
import Canon.Lemmas.Soergel.Rasmussen.Staircase

/-!
# The homology of the filtered complex of the model of a Rouquier complex

The bigraded filtered complex `modelBFC n w` of the model of the Rouquier complex of a braid
word `w` on `m` strands carries the shifts of Rasmussen's statement. When the Koszul homology
of the model is concentrated in the top exterior degree, its homology in bidegree `(i, j)` is
the homology, in degree `j - n e` and homological degree `i + e`, of the complex formed by the
cohomologies of `dKR n` on the terms of the model, where `e` is the writhe of `w`.
-/

open Soergel

namespace KhovanovRozansky.Rasmussen

/-- The homology of the bigraded filtered complex of the model of the Rouquier complex of a
braid word, when the Koszul homology of the model is concentrated in the top exterior degree:
it is the homology of the complex of the cohomologies of `dKR n` on the terms of the model. -/
theorem nonempty_homology_modelBFC_equiv_totalHomology_of_isConcentrated (n : ℕ) {m : ℕ}
    (w : List (Fin (m - 1) × Bool)) (hc : (rouquierModel ℚ m w).IsConcentrated n) (i j : ℤ) :
    Nonempty ((modelBFC n w).homology i j ≃ₗ[ℚ]
      (rouquierModel ℚ m w).totalHomology n (j - n * writhe w) (i + writhe w)) := by
  have h := hc.nonempty_homology_rasBFC_equiv_totalHomology (isBalanced_rouquierModel ℚ m w n)
    (writhe w + m) (-(m : ℤ) - n * (writhe w + m)) (writhe w + m) i j
  rw [show j + (-(m : ℤ) - n * (writhe w + m)) + ((n : ℤ) + 1) * m = j - n * writhe w by ring,
    show i + (writhe w + m) - m = i + writhe w by ring] at h
  exact h

end KhovanovRozansky.Rasmussen
