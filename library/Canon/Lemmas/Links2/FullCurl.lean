import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pairing.ContentSumLower
import Canon.Published2.FullCurl

/-!
# The framing factors of Young diagrams

The exponents in the framing factor are natural numbers, and the Schur functions are eigenvectors of
the framing operator.
-/

noncomputable section

namespace Published2.FullCurl

variable {R : Type*} [CommRing R]

/-- The sum of the contents of a diagram is at most the number of pairs of its cells. -/
theorem contentSum_le_choose (μ : YoungDiagram) : μ.contentSum ≤ μ.card.choose 2 :=
  SkeinStructure.PlaneCurve.contentSum_le μ

/-- The sum of the contents of a diagram is at least minus the number of pairs of its cells. -/
theorem neg_contentSum_le_choose (μ : YoungDiagram) : -μ.contentSum ≤ μ.card.choose 2 :=
  SkeinStructure.PlaneCurve.neg_contentSum_le μ

/-- The framing factor when curls and the first eigenvalue of the crossing are `1`. -/
theorem framingFactor_one_one (b : R) (μ : YoungDiagram) :
    framingFactor 1 1 b μ = b ^ (μ.card.choose 2 - μ.contentSum).toNat := by
  rw [framingFactor, one_pow, one_pow, one_mul, one_mul]

/-- The Schur functions are eigenvectors of the framing operator. -/
@[simp]
theorem framingOperator_schur (u a b : R) (μ : YoungDiagram) :
    framingOperator u a b (SymmetricFunction.schur R μ) =
      framingFactor u a b μ • SymmetricFunction.schur R μ := by
  have h := (SymmetricFunction.schurBasis R).constr_basis R
    (fun μ => framingFactor u a b μ • SymmetricFunction.schur R μ) μ
  rwa [SymmetricFunction.schurBasis_apply] at h

end Published2.FullCurl

end
