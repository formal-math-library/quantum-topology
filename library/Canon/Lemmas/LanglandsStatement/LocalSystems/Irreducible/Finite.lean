import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Characters
import Canon.Lemmas.LanglandsStatement.LocalSystems.Irreducible.Isomorphisms
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.SystemCoproducts

/-!
# Coproducts with irreducible families of local systems

The isomorphisms between an irreducible family of local systems and another family are finite over
the parameters of the two families.

## Main result

* `LanglandsSpectral.TwoChartSystem.finite_productMap`
-/

noncomputable section

universe u

open CategoryTheory Limits Module TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (PointDerivation adjointCoact)

namespace LanglandsSpectral.TwoChartSystem

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCurve k}
  {E : C.CoordinateFields} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {N U V : TwoChartSystem H E}
  {u : N ⟶ V} {v : U ⟶ V}

/-- **The coproduct with an irreducible family** of local systems for a semisimple group is finite
over the product of the parameters. -/
theorem finite_productMap (hH : HopfAlgebra.IsReductive k H)
    (hZ : LieAlgebra.center k (PointDerivation k H) = ⊥) (h : IsColimit (BinaryCofan.mk u v))
    (hN : N.connection.IsIrreducible hb)
    (hu : ((algebra H E).map u).hom.toRingHom.FiniteType) :
    (Algebra.TensorProduct.productMap ((algebra H E).map u).hom
      ((algebra H E).map v).hom).toRingHom.Finite := by
  let f := Algebra.TensorProduct.productMap ((algebra H E).map u).hom ((algebra H E).map v).hom
  have h₁ : (f.comp Algebra.TensorProduct.includeLeft).toRingHom.FiniteType := by
    rwa [Algebra.TensorProduct.productMap_left]
  exact RingHom.IsIntegral.to_finite ((isUniversalPair_of_isColimit h).isIntegral hH
    (fun _ hχ ↦ hH.eq_one_of_isGroupLikeElem hZ hχ) hN) (.of_comp_finiteType h₁)

end LanglandsSpectral.TwoChartSystem
