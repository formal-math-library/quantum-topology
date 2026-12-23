/-
The naturality squares of the second map of a twisted triangle from weighted counts.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedCounts

/-!
# Moves under the second map

The second map of a twisted triangle counts triangles of `(α, δ, β)` at the corners `θ'`.  When
`α` moves to `α'`, associativity in `(α', α, δ, β)` gives a square with the triangle maps of the
move at its top cycle, up to the rectangles.  When `β` moves to `β'`, associativity in
`(α, δ, β, β')` gives one that leaves the first complex unchanged, provided the product of each
corner with the top cycle of the move is, up to a boundary, a corner for `β'` with one label: that
label shifts the map of the move, so that the new map is the old one moved.
-/

noncomputable section

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen exponent)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

variable (N m : ℕ) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {d : ℕ} (a b c : Fin d → Circle → S) (w : Fin 3 → S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The triangles with the second corner fixed. -/
def secondCornerMap (θ : Gen b c) : Matrix (Gen a b) (Gen a c) (TwistedRing N m) :=
  Matrix.of fun x v => triangleSum (twistedValue N m) a b c w K x θ v

variable {N m a b c w Jab Jbc Jac K} [Fintype (Gen a b)] [Fintype (Gen b c)] [Fintype (Gen a c)]

/-- Triangles at a cycle in the second corner commute with the discs. -/
theorem middleDifferential_mul_secondCornerMap (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {θ : Gen b c}
    (hθ : ∀ y, discSum (twistedValue N m) b c w Jbc θ y = 0) :
    middleDifferential N m a b w Jab * secondCornerMap N m a b c w K θ =
      secondCornerMap N m a b c w K θ * middleDifferential N m a c w Jac := by
  refine Matrix.ext fun x v => ?_
  simp only [Matrix.mul_apply, middleDifferential, secondCornerMap, Matrix.of_apply]
  have hu : TriangleEnds (twistedValue N m) a b c w Jab Jbc Jac K :=
    h.of_values fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)
  rw [triangleSum_leibniz ha hb hc hab hbc hac hu x θ v]
  simp [hθ]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The second map commutes with the differentials. -/
theorem middleDifferential_mul_secondMap (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (h : TriangleEnds (baseValue N) a b c w Jab Jbc Jac K) {θ : ι → Gen b c}
    (hθ : ∀ k y, discSum (twistedValue N m) b c w Jbc (θ k) y = 0) :
    middleDifferential N m a b w Jab * secondMap N m a b c w K θ =
      secondMap N m a b c w K θ * labelledDifferential N m a c w Jac := by
  refine Matrix.ext fun x ⟨v, k⟩ => ?_
  have := congrFun (congrFun
    (middleDifferential_mul_secondCornerMap (m := m) ha hb hc hab hbc hac h (hθ k)) x) v
  simpa [Matrix.mul_apply, secondMap, secondCornerMap, labelledDifferential, middleDifferential,
    Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using this

section Moves

variable (N m) (α α' δ β β' : Fin d → Circle → S) (w)
  (Jα'α Jαδ Jδβ Jα'δ Jαβ Jα'β Jββ' Jδβ' Jαβ' : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

variable {N m α α' δ β β' w Jα'α Jαδ Jδβ Jα'δ Jαβ Jα'β Jββ' Jδβ' Jαβ' K₁ K₂ K₃ K₄ Jr}

/-- A matrix of discs of equal multiplicities at `w` and `z` has label zero. -/
theorem isUntwisted_middleDifferential
    (hf : ∀ x y, (support (discWeight (baseValue N) α δ w Jαδ (x := x) (y := y))).Finite)
    (h : ∀ x y (t : Degeneration.Disc α δ Jαδ x y),
      exponent α δ w t.1.1 1 = exponent α δ w t.1.1 2) :
    IsUntwisted (middleDifferential N m α δ w Jαδ) := fun x y _ hℓ =>
  coeff_finsum_weight_eq_zero (finite_support_of_values
    (fun _ => weight_labelledValue_eq_zero (baseValue N) (labelStep m)) (hf x y))
    (fun t _ => h x y t) hℓ

end Moves

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
