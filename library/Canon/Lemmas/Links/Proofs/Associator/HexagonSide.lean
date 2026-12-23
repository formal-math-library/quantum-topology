import Canon.Lemmas.Associator.PentagonHexagon.LowDegree
import Canon.Published.Associator.HexagonSide

/-!
# The right-hand side of the hexagon relation in two versions

`Published.Associator.hexagonSide` has the parameter `μ` and exponentials with `μ / 2`, and
`Associator.hexagonSide` has the parameter `c = μ / 2`. The order of the three elements differs.
-/

namespace Published.Links.HexagonSide

/-- **The hexagon side.** `Associator.hexagonSide` with the parameter `c` at `P`, `Q`, `U` is
`Published.Associator.hexagonSide` with the parameter `2 * c` at `U`, `P`, `Q`. -/
theorem hexagonSide_eq {K S : Type*} [Field K] [Algebra ℚ K] [Ring S] [Algebra K S]
    (Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))) (c : K) (P Q U : S) :
    _root_.Associator.hexagonSide Φ c P Q U =
      Published.Associator.hexagonSide (2 * c) Φ U P Q := by
  have h : (2⁻¹ : ℚ) • (2 * c) = c := by
    rw [two_mul, ← two_smul ℚ c, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [_root_.Associator.hexagonSide, Published.Associator.hexagonSide, h]

end Published.Links.HexagonSide
