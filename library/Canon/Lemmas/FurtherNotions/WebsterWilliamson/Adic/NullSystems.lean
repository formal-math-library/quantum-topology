import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.FlatModules
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes

/-!
# Maps to systems that are zero in the sense of Artin and Rees

A constructible complex of `ℓ`-adic sheaves has no maps to the complexes of modules over the rings
`O / ℓ ^ m` whose cohomology is zero in the sense of Artin and Rees. So the maps between
constructible complexes do not change, if these are inverted.

## Main result

* `FurtherNotions.WebsterWilliamson.leftOrthogonal_of_constructibleComplex`: constructible complexes.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson
open Supplements.WebsterWilliamson (IsAdicSystem)

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- A constructible complex has no maps to the complexes whose cohomology is zero in the sense of
Artin and Rees. -/
theorem leftOrthogonal_of_constructibleComplex [S.IsAlgebraic] [NeZero (ℓ : k)]
    [FiniteDimensional ℚ_[ℓ] E] {K : Plus (Adic.ModuleSystem S F E)}
    (hK : Adic.constructibleComplex S F E K) : (nullComplex S F E).leftOrthogonal K := by
  have : HasExt.{1} (Adic.ModuleSystem S F E) := hasExt_of_enoughInjectives _
  have : (nullComplex S F E).leftOrthogonal.IsStableUnderRetracts := ⟨fun r h N f hN ↦ by
    rw [← Category.id_comp f, ← r.retract, Category.assoc, h (r.r ≫ f) hN, comp_zero]⟩
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_ K hK
  rintro K ⟨V, hV, ⟨e⟩⟩
  have hV' : IsAdicSystem ℓ V.obj.obj.a := fun m ↦ (hV.1 m).2.2
  exact (nullComplex S F E).leftOrthogonal.prop_of_iso e (leftOrthogonal_cohomologyProperty
    fun W ⟨r, hr⟩ n x ↦ ext_eq_zero_of_null hV' (flatModule_of_isTorsionFree hV' hV.2) hr x)

end FurtherNotions.WebsterWilliamson
