/-
The correction term as the bottom of the tower of the plus flavour.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.MinusTop
import Canon.Lemmas.HeegaardFloer.TowerImage

/-!
# The correction term in the plus flavour

The correction term of a rational homology sphere is the least degree of an element of the infinite
tower of `HF⁺`, that is of a non-zero class that every power of `U` divides.  The library reads it
from the top of the tower of `HF⁻`.

## Main result

* `HeegaardFloer.isCorrectionTerm_iff_isLeast_plus`: the two readings agree.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial FloerAnalysis

noncomputable section

namespace HeegaardFloer

/-- **The correction term is the least degree in the infinite `U`-tower of `HF⁺`.**  Let the counts
`c` of disks, graded by `M`, give a complex `CF^∞` whose homology is one tower `F[U, U⁻¹]`, as for a
rational homology sphere, and let `[x, i]` have the absolute degree `M x + 2 i + a`.  The number `d`
read from `CF⁻` is the least degree of a non-zero class of the homology of `CF⁺` that lies in the
image of every power of `U`. -/
theorem isCorrectionTerm_iff_isLeast_plus {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}
    {M : G → ℤ} (H : GradedTower.IsGradedBy c M)
    (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) (a d : ℚ) :
    IsCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelDegree M) (a + 2) d ↔
      IsLeast {r : ℚ | ∃ (k : ℤ) (x : polynomialHomology (lowerLevel (ZMod 2) G Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels)),
        x ∈ homologyPiece (lowerLevel (ZMod 2) G Flavour.plus.levels)
          (levelDifferential c Flavour.plus.levels) (levelDegree M) k ∧ x ≠ 0 ∧
          (∀ n : ℕ, ∃ y, (X ^ n : (ZMod 2)[X]) • y = x) ∧ r = k + a} d := by
  refine (FloerTheory.CorrectionTerm.isCorrectionTerm_minus_iff H (LinearMap.congr_fun hsq) e a
    d).trans (iff_of_eq (congrArg (IsLeast · d) (Set.ext fun r => exists_congr fun k =>
      exists_congr fun x => and_congr_right fun hx => ?_)))
  have h : (∀ s : ZMod 2, s ≠ 0 → (C s : (ZMod 2)[X]) • x ≠ 0) ↔ x ≠ 0 :=
    ⟨fun h => by simpa using h 1 one_ne_zero, fun h s hs => by
      obtain rfl : s = 1 := Fin.eq_one_of_ne_zero s hs
      rwa [map_one, one_smul]⟩
  rw [GradedTower.mem_infinityImage_iff_forall_pow_smul H hx, h]
  tauto

end HeegaardFloer

end
