import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.AffineLine
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CartesianStalks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SchemePoints

/-!
# The stalks of a complex at the points of an atlas

Every geometric point of a quotient stack has a map to a point of an atlas, in the same open parts.
So a complex has no stalks at a geometric point, if it has none at such points, for the Frobenius
isomorphisms that come from schemes.

## Main results

* `FurtherNotions.WebsterWilliamson.isZeroAt_of_isFromScheme`
-/

open CategoryTheory WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {T : Type} [CommRing T] [Algebra k T] [Algebra.FiniteType k T] {x : S.Points T}

/-- The image of a geometric point in an atlas is a point of the atlas. -/
theorem exists_value_eq_atlasPoint [Algebra.IsAlgebraic k F] (hx : IsSmooth x)
    {P : GeometricPoint S F} (f : P.scheme ⟶ hx.scheme F) :
    ∃ a : T →ₐ[k] F, P.value.comp f.algHom = (atlasPoint F hx a).value :=
  ⟨(P.value.comp f.algHom).comp Algebra.TensorProduct.includeRight, Algebra.TensorProduct.ext
    ((congrArg P.value.comp f.comp_structureMap).trans (P.value_comp_structureMap.trans
      (atlasPoint F hx _).value_comp_structureMap.symm)) (AlgHom.ext fun b ↦
        ((value_atlasPoint F hx _ 1 b).trans (one_mul _)).symm)⟩

variable [IsAlgClosure k F] [S.IsAlgebraic] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A complex has no stalks at a geometric point `P`, if its stalks at the points in the same open
parts have no invariants under the Frobenius isomorphisms that come from schemes. -/
theorem isZeroAt_of_isFromScheme (hx : IsAtlas x) {P : GeometricPoint S F}
    {X : Weil.RationalComplex S F E} (h : ∀ Q : GeometricPoint S F,
      (∀ U : OpenPart S, Q.point ∈ U.1 F ↔ P.point ∈ U.1 F) →
        ∀ {r : ℕ} {φ : frobeniusPoint^[r] Q.toPoint ≅ Q.toPoint}, r ≠ 0 →
          IsFromScheme (IntegerRing E) φ →
            ∀ (j : ℤ) (v : (largeCohomology φ j).obj ((toLarge S F E).obj X)),
              ((largeCohomology φ j).obj ((toLarge S F E).obj X)).ρ (1, .ofAdd 1) v = v → v = 0) :
    IsZeroAt P ((toLarge S F E).obj X) := by
  obtain ⟨f⟩ := hx.1.nonempty_hom_scheme F hx.2 P.scheme
  obtain ⟨a, ha⟩ := exists_value_eq_atlasPoint hx.1 f
  obtain ⟨r, hr, φ, hφ⟩ := exists_isFromScheme F (IntegerRing E) hx.1 a
  refine isZeroAt_of_scheme_hom φ f ha (h _ (fun U ↦ ?_) hr hφ)
  rw [← mapPoint_mem_iff f, ha]
  rfl

end FurtherNotions.WebsterWilliamson
