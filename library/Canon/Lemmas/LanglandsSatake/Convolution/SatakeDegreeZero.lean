import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionExact

/-!
# Convolution of objects of the Satake category is in degree zero

From some level `N` on, the members at the levels `2 N` and `N` of two objects of the Satake
category have level `N`, so their twisted exterior product has the charts of their exterior
product and their convolution is a module of the Satake category in degree zero.

## Main results

* `LanglandsSatake.exists_forall_convolution_iso_single`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement
open AlgebraicGeometry (JetAlgebra)

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG in
/-- **The convolution of two objects of the Satake category is, at large levels, an object of it
in degree zero.** -/
theorem exists_forall_convolution_iso_single
    (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ N, n₀ ≤ N →
      letI := HasDerivedCategory.standard
        (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + N) k)))
      ∃ C : ρ.SatakeModule P (N + N), Nonempty
        (((LanglandsSatake.convolution ρ N (N + N)).obj (StableSystem.obj A.obj (N + N))).obj
            (StableSystem.obj B.obj N) ≅ (DerivedCategory.singleFunctor _ 0).obj C.obj) := by
  obtain ⟨nA, -, hA⟩ := exists_hasSatakeLevel ρ P A
  obtain ⟨nB, -, hB⟩ := exists_hasSatakeLevel ρ P B
  refine ⟨max nA nB, fun N hN => ?_⟩
  obtain ⟨hA', hAoff⟩ := hA (N + N) (by omega)
  obtain ⟨hB', -⟩ := hB N (by omega)
  exact exists_convolution_iso_single_of_vanishesOffLevel hG ρ P ⟨_, hA'⟩ ⟨_, hB'⟩
    (hAoff.mono (le_of_max_le_left hN))

end LanglandsSatake

end
