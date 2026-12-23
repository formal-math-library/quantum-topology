/-
The monoidal structures on the Satake category that are convolution.
-/
import Canon.Lemmas.LanglandsStatement.ConvolutionTransport
import Canon.Lemmas.LanglandsStatement.ConvolutionUnique

/-!
# The monoidal structures that are convolution

For a connected reductive group, a monoidal structure on the Satake category is a convolution
structure exactly when the identity is a monoidal functor to it from a given one.

## Main results

* `LanglandsStatement.MatrixRealisation.ConvolutionStructure.exists_eq_iff_nonempty_monoidal`
-/

universe u

open CategoryTheory

namespace LanglandsStatement.MatrixRealisation.ConvolutionStructure

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

/-- **Which monoidal structures are convolution.**  For a connected reductive group with a
convolution structure `c` on its Satake category, a monoidal structure on this category is
convolution exactly when the identity is a monoidal functor from `c` to it. -/
theorem exists_eq_iff_nonempty_monoidal [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (c : ρ.ConvolutionStructure P)
    (M : MonoidalCategory (ρ.SatakeCategory P)) :
    (∃ c' : ρ.ConvolutionStructure P, c'.toMonoidalCategory = M) ↔
      Nonempty (@Functor.Monoidal _ _ c.toMonoidalCategory _ _ M (𝟭 (ρ.SatakeCategory P))) := by
  refine ⟨?_, fun ⟨F⟩ => c.exists_of_monoidal M F⟩
  rintro ⟨c', rfl⟩
  exact (exists_unique_monoidal_identity hG c c').nonempty

end LanglandsStatement.MatrixRealisation.ConvolutionStructure
