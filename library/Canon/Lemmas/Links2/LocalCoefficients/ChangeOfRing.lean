import Canon.Published2.LocalCoefficients.ChangeOfRing

/-!
# Lemmas on the change of the coefficient ring

The change of coefficients carries the class of a relative cycle to the class of its image.

## Main definitions

* `Published2.LocalCoefficients.ofUnitsMap φ h`: the map over a ring homomorphism `φ` of two systems
  of rank one, if `φ` carries the units of the first to those of the second.
-/

universe u v v' w

open CategoryTheory

namespace Published2.LocalCoefficients

/-- The comparison of the homology of a complex with that of its image under an exact functor, on
the classes of cycles. -/
private theorem homologyπ_comp_mapHomologyIso {C D : Type*} [Category* C] [Category* D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let d := S.leftHomologyData
  have h : (S.map F).homologyπ ≫ (d.map F).homologyIso.hom = (d.map F).cyclesIso.hom ≫ F.map d.π :=
    (d.map F).homologyπ_comp_homologyIso_hom
  have h' : d.π ≫ d.homologyIso.inv = d.cyclesIso.inv ≫ S.homologyπ :=
    d.π_comp_homologyIso_inv
  calc
    _ = (S.map F).homologyπ ≫ (d.map F).homologyIso.hom ≫ F.map d.homologyIso.inv :=
      congrArg ((S.map F).homologyπ ≫ ·) (congrArg Iso.hom (d.mapHomologyIso_eq F))
    _ = (d.map F).cyclesIso.hom ≫ F.map d.π ≫ F.map d.homologyIso.inv :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map d.homologyIso.inv) h).trans
        (Category.assoc _ _ _))
    _ = (d.map F).cyclesIso.hom ≫ F.map d.cyclesIso.inv ≫ F.map S.homologyπ :=
      congrArg ((d.map F).cyclesIso.hom ≫ ·) ((F.map_comp _ _).symm.trans
        ((congrArg F.map h').trans (F.map_comp _ _)))
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F.map S.homologyπ) (congrArg Iso.hom (d.mapCyclesIso_eq F)).symm)

variable {R : Type v} {S : Type v'} [CommRing R] [CommRing S] {X : Type u} [TopologicalSpace X]
  {L : LocalSystem.{u, v, w} R X} {M : LocalSystem.{u, v', w} S X} {φ : R →+* S}
  {f : L ⟶ M ⋙ ModuleCat.restrictScalars φ} {A : Set X} {n : ℕ}

/-- The change of coefficients carries the class of a relative cycle `z` to the class of its image,
a relative cycle `z'`. -/
theorem exists_homologyChangeOfRing_eq (z : (relativeChainComplex L A).cycles n) :
    ∃ z' : (relativeChainComplex M A).cycles n,
      (relativeChainComplex M A).iCycles n z' =
        (relativeChangeOfRing φ f A).f n ((relativeChainComplex L A).iCycles n z) ∧
      homologyChangeOfRing φ f A n ((relativeChainComplex L A).homologyπ n z) =
        (relativeChainComplex M A).homologyπ n z' := by
  let K := relativeChainComplex M A
  let F := ModuleCat.restrictScalars φ
  let g := relativeChangeOfRing φ f A
  refine ⟨((K.sc n).mapCyclesIso F).hom (HomologicalComplex.cyclesMap g n z), ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom ((K.sc n).mapCyclesIso_hom_iCycles F)
      (HomologicalComplex.cyclesMap g n z)).trans
        (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g n) z)
  · exact (congrArg ((K.sc n).mapHomologyIso F).hom
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g n) z)).trans
        (ConcreteCategory.congr_hom (homologyπ_comp_mapHomologyIso (K.sc n) F)
          (HomologicalComplex.cyclesMap g n z))

/-- The **map of systems of rank one** over a ring homomorphism `φ` which carries the unit of each
path for the first system to the unit for the second.  On every fibre it is `φ`. -/
noncomputable def ofUnitsMap {R S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
    {χ : FundamentalGroupoid X ⥤ SingleObj Rˣ} {χ' : FundamentalGroupoid X ⥤ SingleObj Sˣ}
    (h : ∀ {x y} (γ : x ⟶ y), (Units.val (χ'.map γ) : S) = φ (Units.val (χ.map γ))) :
    ofUnits χ ⟶ ofUnits χ' ⋙ ModuleCat.restrictScalars φ where
  app _ := ModuleCat.semilinearMapAddEquiv φ (.of R R) (.of S S) φ.toSemilinearMap
  naturality x y γ := ModuleCat.hom_ext <| LinearMap.ext fun (a : R) => by
    change φ (Units.val (χ.map γ) * a) = Units.val (χ'.map γ) * φ a
    rw [h, map_mul]

end Published2.LocalCoefficients
