import Canon.LanglandsStatement.Satake.ConvolutionStructure

/-!
# The convolution product and convolution pairings

If the product of the Satake category is the convolution product, the delta module is the unit, and
the products of two objects have classes to the external products of their lifts.

## Main results

* `LanglandsStatement.MatrixRealisation.IsConvolutionProduct.exists_isConvolutionPairing`
-/

universe u

open CategoryTheory CategoryTheory.MonoidalCategory LanglandsSatake

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [M : MonoidalCategory (ρ.SatakeCategory P)]

/-- **A convolution product has a convolution pairing**: it is the tensor product, its unit is the
delta module at the base point, and there are classes from the products of objects to the external
products of their lifts. -/
theorem IsConvolutionProduct.exists_isConvolutionPairing
    {T : ρ.SatakeCategory P → ρ.SatakeCategory P → ρ.SatakeCategory P}
    (h : ρ.IsConvolutionProduct P T) :
    (∀ A B, T A B = A ⊗ B) ∧ IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)) ∧
      ∃ ψ, IsConvolutionPairing ρ P ψ := by
  obtain ⟨⟨c, rfl⟩, hT⟩ := h
  exact ⟨hT, c.unit, c.pairing, c.isConvolutionPairing⟩

end LanglandsStatement.MatrixRealisation
