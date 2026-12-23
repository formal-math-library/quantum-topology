import Canon.LanglandsStatement.SatakeFunctor.SatakeMap

/-!
# The classifying stack of a pinned dual group

## Main results

* `HopfAlgebra.Pinning.IsDual.isDualClassifyingStack`: pinnings that are dual to each other give
  Borel subgroups and tori as a Satake functor asks for them.
-/

universe u

open AlgebraicGeometry DerivedGeometry LanglandsStatement

namespace HopfAlgebra.Pinning

variable {k H Hd : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- The classifying stack of a group dual to a connected reductive group, with pinnings. -/
theorem IsDual.isDualClassifyingStack (h : P.IsDual Pd) (hH : IsReductive k H)
    (hHd : IsReductive k Hd) (hη : IsClassifyingStack k Hd η) :
    IsDualClassifyingStack P.toBorelTorus Pd.toBorelTorus η :=
  ⟨⟨hH, inferInstance⟩, ⟨hHd, inferInstance⟩, ⟨P, Pd, rfl, rfl, h⟩, hη⟩

end HopfAlgebra.Pinning
