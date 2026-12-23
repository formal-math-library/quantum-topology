import Canon.ClassicalLanglands.BunBorel.Proofs
import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality

/-!
# The dimension of `Bun_{N,F}`

For every torsor of the torus of a Borel subgroup on a smooth projective curve the stack `Bun_{N,F}`
is smooth of some dimension.

## Main results

* `LanglandsStatement.exists_isSmoothOfDimension_bunFixedTorus`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

/-- `Bun_{N,F}` has a dimension. -/
theorem exists_isSmoothOfDimension_bunFixedTorus {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k (A := H))
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom]
    (F : SchemeTorsor
      ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C) :
    ∃ d : ℤ, (HopfAlgebra.BorelTorus.BunFixedTorus.toBase (P := P) (C := C)
      (F := F)).IsSmoothOfDimension d := by
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨-, -, -, -, -, d, n, -, -, h⟩ :=
    bunFixedTorus_isSmooth_quasiCompact_unipotent_proved hG P C F
  exact ⟨_, h⟩

end LanglandsStatement

end
