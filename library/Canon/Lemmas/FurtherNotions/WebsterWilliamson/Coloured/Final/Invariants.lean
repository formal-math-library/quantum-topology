import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Final.EulerSeries
import Canon.Lemmas.Soergel.Singular.Outer.EulerResult

/-!
# The invariants of coloured links from the comparison of the second pages

If the second page of a weight filtration for a coloured diagram is coloured homology after a change
of the indices, then the invariance of coloured homology is that of the second page, and the graded
Euler characteristic of the second page is the coloured HOMFLY-PT invariant.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_shift_page_of_page_equiv`
* `FurtherNotions.WebsterWilliamson.exists_isEulerSeries_eq_colouredHomfly`
-/

open Soergel.Singular WebsterWilliamson
open scoped Manifold

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {h : endColours w μ = μ}
  {Fq F : Type} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F] [IsAlgClosure Fq F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : Fq)] {S : QuotientStack Fq} [S.IsAlgebraic]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : Adic.RationalComplex S F E}
  (hK : ∃ a b c : ℤ, ∀ W : Adic.PureFiltration K, W.IsPerverse → ∀ j k l : ℤ,
    Nonempty (W.page 2 j k l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
      colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ w h (a - l) (b + j - k) (c - k)))

include hK

/-- **Invariance of the second page** from that of coloured homology. -/
theorem exists_shift_page_of_page_equiv {n' : ℕ} {μ' : Fin n' → ℕ}
    {w' : List (Fin (n' - 1) × Bool)} {h' : endColours w' μ' = μ'} {S' : QuotientStack Fq}
    [S'.IsAlgebraic] {K' : Adic.RationalComplex S' F E}
    (hK' : ∃ a b c : ℤ, ∀ W : Adic.PureFiltration K', W.IsPerverse → ∀ j k l : ℤ,
      Nonempty (W.page 2 j k l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ' w' h' (a - l) (b + j - k) (c - k)))
    (H : ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ' w' h' i j l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ w h (i + a) (j + b) (l + c))) :
    ∃ a b c : ℤ, ∀ (W : Adic.PureFiltration K) (W' : Adic.PureFiltration K'),
      W.IsPerverse → W'.IsPerverse → ∀ j k l : ℤ,
        Nonempty (W'.page 2 j k l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          W.page 2 (j + a) (k + b) (l + c)) := by
  obtain ⟨a, b, c, e⟩ := hK
  obtain ⟨a', b', c', e'⟩ := hK'
  obtain ⟨i, j, l, H⟩ := H
  refine ⟨b' + j - b + (c - c' - l), c - c' - l, a - a' - i, fun W W' hW hW' x y z ↦ ?_⟩
  obtain ⟨e₁⟩ := e' W' hW' x y z
  obtain ⟨e₂⟩ := H (a' - z) (b' + x - y) (c' - y)
  have e₃ := e W hW (x + (b' + j - b + (c - c' - l))) (y + (c - c' - l)) (z + (a - a' - i))
  rw [show a - (z + (a - a' - i)) = a' - z + i by ring,
    show b + (x + (b' + j - b + (c - c' - l))) - (y + (c - c' - l)) = b' + x - y + j by ring,
    show c - (y + (c - c' - l)) = c' - y + l by ring] at e₃
  exact e₃.map fun e₃ ↦ e₁.trans (e₂.trans e₃.symm)

/-- **The Euler characteristic of the second page** is the coloured HOMFLY-PT invariant of
columns. -/
theorem exists_isEulerSeries_eq_colouredHomfly
    (hw : HasCabledSeries (AlgebraicClosure ℚ_[ℓ]) μ w h) {m : ℕ} (f : Fin m → Fin n)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hL : Braid.IsLabelledClosure w f L)
    {P : (Fin m → YoungDiagram) → Homfly.AQField} (hP : Homfly.IsColouredHomfly L P) :
    ∃ (χ : LaurentSeries (LaurentPolynomial ℤ)) (S : LaurentSeries (RatFunc ℚ)) (ε : ℤˣ) (s t : ℤ),
      (∀ W : Adic.PureFiltration K, W.IsPerverse → W.IsEulerSeries χ) ∧
        Homfly.IsMonomialSubstitution (-1, 0, 2) (1, 2, 2) χ S ∧
          S = HahnSeries.single t (((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ s) *
            Homfly.halfPowerExpansion (P fun c ↦ YoungDiagram.ofRowLens
              (List.replicate (μ (f c)) 1) (List.pairwise_replicate_of_refl).sortedGE) := by
  obtain ⟨a, b, c, e⟩ := hK
  obtain ⟨χ, S, hχ, hS, ε, s, t, rfl⟩ :=
    exists_isColouredEulerSeries_eq_colouredHomfly hw f L hL P hP
  refine ⟨_, _, a.negOnePow * ((-1) ^ (c - b) * 1 ^ c) * ε, 0 * (c - b) + 2 * c + s,
    2 * (c - b) + 2 * c + t, fun W hW ↦ isEulerSeries_of_page_equiv (e W hW) hχ,
    hS.single_mul _ _ _, ?_⟩
  rw [← mul_assoc, HahnSeries.single_mul_single, zpow_add₀ RatFunc.X_ne_zero _ s,
    mul_mul_mul_comm, ← Int.cast_mul, ← Units.val_mul]

end FurtherNotions.WebsterWilliamson
