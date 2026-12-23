import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidExtension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.DirectImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.Scalars
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.StalkScalars
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedOver
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Cycles

/-!
# Direct images of constant sheaves as complexes of `ℓ`-adic systems

The direct images of the constant sheaves on closed parts of smooth quotient stacks are complexes of
sheaves on the charts, over the `ℓ`-adic integers. After an extension of scalars they come from
complexes of `ℓ`-adic systems. These are constructible, if the stalks of the cohomology have a basis
of global classes.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_adicι_iso_image`: the complex of `ℓ`-adic systems.
* `FurtherNotions.WebsterWilliamson.exists_constructibleComplex_image`: it is constructible.
* `FurtherNotions.WebsterWilliamson.nonempty_iso_constantSheaf`: the case of the constant sheaf.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- Let a complex of sheaves on the charts and a complex of `ℓ`-adic systems give the same complex
of Weil systems. Then so do their restrictions to a closed substack. -/
theorem nonempty_closedPart_obj_iso {K : Plus (Charts.WeilSheaf S F (IntegerRing E))}
    {L : Plus (Adic.ModuleSystem S F E)}
    (e : (toSystem S F _).mapDerivedPlus.obj K ≅ (adicι S F E).mapDerivedPlus.obj L)
    (U : OpenPart S) (b : Bool) :
    Nonempty ((toSystem S F _).mapDerivedPlus.obj ((Charts.closedPart F _ U b).obj K) ≅
      (adicι S F E).mapDerivedPlus.obj ((adicClosedPart F E U b).obj L)) := by
  obtain ⟨i⟩ := nonempty_closedPart_toSystem_iso F (IntegerRing E) U b
  obtain ⟨i'⟩ := nonempty_adicClosedPart_iso F E U b
  exact ⟨i.app K ≪≫ (Weil.closedPart F (IntegerRing E) U b ⋙
    (Weil.closedImage F (IntegerRing E) U).mapDerivedPlus).mapIso e ≪≫ i'.symm.app L⟩

variable [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

variable (S F E) in
/-- The twists of the constant sheaf are twists of the constant `ℓ`-adic sheaf. -/
theorem nonempty_constantSheaf_obj_iso (b : ℤ) :
    Nonempty ((toSystem S F _).mapDerivedPlus.obj
      ((scalarExtension S F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus.obj
        ((Plus.singleFunctor _ 0).obj (Charts.constantSheaf F ℓ ∅ b))) ≅
      (adicι S F E).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (closedConstant F (Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
          ((isUnit_natCard k ℓ).unit ^ (-b))) ∅))) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  obtain ⟨β⟩ := nonempty_adicQuotients_iso ℓ ℤ_[ℓ] (IntegerRing E)
  let X := scalarExtension S F ℤ_[ℓ] (IntegerRing E)
  let T := toSystem S F (IntegerRing E)
  exact ⟨T.mapDerivedPlus.mapIso ((singlePlusIso X).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso
    (scalarExtensionLocallyConstantIso β ∅ _)) ≪≫ (singlePlusIso T).app _ ≪≫
      (singlePlusIso (adicι S F E)).symm.app (closedConstant F _ ∅)⟩

/-- An `ℓ`-adic complex is the constant sheaf, if it comes from the constant sheaf. -/
theorem nonempty_iso_constantSheaf {K : Plus (Charts.WeilSheaf S F ℤ_[ℓ])}
    {L : Plus (Adic.ModuleSystem S F E)} (e : (toSystem S F _).mapDerivedPlus.obj
      ((scalarExtension S F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus.obj K) ≅
        (adicι S F E).mapDerivedPlus.obj L)
    (h : Nonempty (K ≅ (Plus.singleFunctor _ 0).obj (Charts.constantSheaf F ℓ ∅ 0))) :
    Nonempty (L ≅ (Plus.singleFunctor _ 0).obj (Adic.constantSheaf S F E)) := by
  obtain ⟨h⟩ := h
  obtain ⟨e₀⟩ := nonempty_constantSheaf_obj_iso S F E 0
  obtain ⟨c⟩ := nonempty_constantSheaf_iso (S := S) F E
  have hu : Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
      ((isUnit_natCard k ℓ).unit ^ (-0 : ℤ)) = 1 := by simp
  rw [hu] at e₀
  let X := scalarExtension S F ℤ_[ℓ] (IntegerRing E)
  obtain ⟨i⟩ := nonempty_single_iso_of_mapDerivedPlus (adicι S F E) (d := 0) ⟨e.symm ≪≫
    (toSystem S F _).mapDerivedPlus.mapIso (X.mapDerivedPlus.mapIso h) ≪≫ e₀ ≪≫
      (singlePlusIso (adicι S F E)).app _ ≪≫ (shiftFunctorZero _ ℤ).symm.app _⟩
  exact ⟨i ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso c.symm⟩

/-- The direct image of a twist of the constant sheaf comes from a complex of `ℓ`-adic systems. -/
theorem exists_adicι_iso_image (P : ClosedOver S) (b : ℤ) :
    ∃ L : Plus (Adic.ModuleSystem S F E), Nonempty ((toSystem S F _).mapDerivedPlus.obj
      ((scalarExtension S F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus.obj (P.image F ℓ b)) ≅
        (adicι S F E).mapDerivedPlus.obj L) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  obtain ⟨e₀⟩ := nonempty_constantSheaf_obj_iso P.source F E b
  let X := (scalarExtension P.source F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus
  let T := (toSystem P.source F (IntegerRing E)).mapDerivedPlus
  let e := T.mapIso ((X.commShiftIso (2 * b)).app _) ≪≫ (T.commShiftIso (2 * b)).app _ ≪≫
    (shiftFunctor _ (2 * b)).mapIso e₀ ≪≫
      ((adicι P.source F E).mapDerivedPlus.commShiftIso (2 * b)).symm.app _
  obtain ⟨e₁⟩ := nonempty_closedPart_scalarExtension_iso F ℤ_[ℓ] (IntegerRing E) P.closed false
  obtain ⟨e₂⟩ := nonempty_closedPart_scalarExtension_iso F ℤ_[ℓ] (IntegerRing E) P.support true
  obtain ⟨e₃⟩ := nonempty_derivedChartImage_scalarExtension_iso F ℤ_[ℓ] (IntegerRing E) P.isSmooth
  obtain ⟨i₁⟩ := nonempty_closedPart_obj_iso e P.closed false
  obtain ⟨i₂⟩ := nonempty_closedPart_obj_iso i₁ P.support true
  obtain ⟨i₃⟩ := nonempty_derivedDirectImage_obj_iso P.isSmooth i₂
  let D := (QuotientStack.inverseImage (F := F) P.isSmooth
    (IntegerRing E)).rightAdjoint.rightDerivedFunctorPlus
  exact ⟨_, ⟨(toSystem S F _).mapDerivedPlus.mapIso (e₃.app _ ≪≫ D.mapIso (e₂.app _ ≪≫
    (Charts.closedPart F _ P.support true).mapIso (e₁.app _))) ≪≫ i₃⟩⟩

/-- The direct image of a twist of the constant sheaf comes from a constructible complex of `ℓ`-adic
systems, if the stalks of its cohomology have a basis of global classes. -/
theorem exists_constructibleComplex_image [S.IsAlgebraic] (P : ClosedOver S) (b : ℤ) {d : ℤ}
    (hd : ∀ n > d, IsZero ((Plus.homologyFunctor _ n).obj (P.image F ℓ b)))
    (hP : ∀ n, ∃ (ι : Type) (u : ι → ℤ_[ℓ]ˣ) (s : _)
      (N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι),
        IsStalkBasis ℓ ((Plus.homologyFunctor _ n).obj (P.image F ℓ b)) u s N) :
    ∃ L : (Adic.constructibleComplex S F E).FullSubcategory,
      Nonempty ((toSystem S F _).mapDerivedPlus.obj
        ((scalarExtension S F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus.obj (P.image F ℓ b)) ≅
          (adicι S F E).mapDerivedPlus.obj L.obj) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  obtain ⟨L, ⟨e⟩⟩ := exists_adicι_iso_image (F := F) (E := E) P b
  let X := scalarExtension S F ℤ_[ℓ] (IntegerRing E)
  obtain ⟨t, ht⟩ := HasFrobeniusForm.exists_bijective (A := ℤ_[ℓ]) (O := IntegerRing E)
  refine ⟨⟨L, constructibleComplex_of_isStalkBasis e (b := d) (fun n hn ↦ ?_) fun n ↦ ?_⟩, ⟨e⟩⟩
  · exact (X.map_isZero (hd n hn)).of_iso ((X.mapDerivedPlusHomologyIso n).app _)
  · obtain ⟨ι, u, s, N, h⟩ := hP n
    exact ⟨ι, _, _, N, (h.scalarExtension ht).of_iso ((X.mapDerivedPlusHomologyIso n).symm.app _)⟩

end FurtherNotions.WebsterWilliamson
