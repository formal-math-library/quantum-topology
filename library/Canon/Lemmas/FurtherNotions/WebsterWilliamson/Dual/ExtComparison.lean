import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeilComplexes
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FamilyMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.StatementNotions.WebsterWilliamson.Adic.ExtSystem

/-!
# The sheaves `Ext^j` for two rings of coefficients

The sheaves `Ext^j(K, L)` of complexes of `ℓ`-adic systems are taken over the rings `O / ℓ ^ m`.
They map to those of the complexes of Weil systems, which are taken over `O`. On the charts, this is
the map that the inclusion of the `ℓ`-adic systems gives on the maps of complexes.

## Main results

* `WebsterWilliamson.Adic.exists_presheaf_map`: the map of presheaves.
* `WebsterWilliamson.Adic.exists_presheaf_map_of_smul`: its kernel and its cokernel.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

namespace Adic

open QuotientStack FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

variable (S F E) in
/-- The sheaf on the charts that belongs to an `ℓ`-adic system. -/
def chartSheaf : ModuleSystem S F E ⥤ Charts.WeilSheaf S F (IntegerRing E) :=
  ObjectProperty.ι _ ⋙ (toSystem S F (IntegerRing E)).inv

/-- The restriction of an `ℓ`-adic system to a chart, extended by zero, as a sheaf on the charts. -/
def chartSheafSquare (X : Chart S F) :
    chartSheaf S F E ⋙ (extendedRestriction (S.etaleTopology F) (IntegerRing E)).obj X ≅
      (chartRestriction S F E).obj X ⋙ chartSheaf S F E :=
  Functor.isoWhiskerLeft (chartSheaf S F E ⋙ (extendedRestriction _ _).obj X)
    (toSystem S F (IntegerRing E)).asEquivalence.unitIso

theorem chartSheafSquare_naturality {X Y : Chart S F} (f : X ⟶ Y) :
    Functor.whiskerLeft (chartSheaf S F E) ((extendedRestriction _ _).map f) ≫
      (chartSheafSquare Y).hom = (chartSheafSquare X).hom ≫
        Functor.whiskerRight ((chartRestriction S F E).map f) (chartSheaf S F E) :=
  NatTrans.ext (funext fun _ ↦
    (toSystem S F (IntegerRing E)).asEquivalence.unitIso.hom.naturality _)

instance : (toSystem S F (IntegerRing E)).inv.Linear (IntegerRing E) :=
  let e := (toSystem S F (IntegerRing E)).asEquivalence
  have : e.functor.Linear (IntegerRing E) := ⟨fun _ _ ↦ rfl⟩
  inferInstanceAs (e.inverse.Linear (IntegerRing E))

instance : (chartSheaf S F E).Full := inferInstanceAs (_ ⋙ _).Full

instance : (chartSheaf S F E).Faithful := inferInstanceAs (_ ⋙ _).Faithful

instance : (chartSheaf S F E).Additive := inferInstanceAs (_ ⋙ _).Additive

instance : (chartSheaf S F E).Linear (IntegerRing E) := inferInstanceAs ((_ ⋙ _).Linear _)

instance : PreservesFiniteLimits (chartSheaf S F E) :=
  inferInstanceAs (PreservesFiniteLimits (_ ⋙ _))

instance : PreservesFiniteColimits (chartSheaf S F E) :=
  inferInstanceAs (PreservesFiniteColimits (_ ⋙ _))

variable (S F E) in
/-- The complexes of `ℓ`-adic systems as complexes of sheaves on the charts. -/
def chartComplex : Plus (ModuleSystem S F E) ⥤ Plus (Charts.WeilSheaf S F (IntegerRing E)) :=
  (adicι S F E).mapDerivedPlus ⋙ (toSystem S F (IntegerRing E)).inv.rightDerivedFunctorPlus

variable (S F E) in
/-- The sheaves on the charts that belong to the terms of a complex of `ℓ`-adic systems. -/
def chartComplexIso : chartComplex S F E ≅ (chartSheaf S F E).mapDerivedPlus :=
  have : PreservesFiniteLimits (adicι S F E ⋙ (toSystem S F (IntegerRing E)).inv) := inferInstance
  have : PreservesFiniteColimits (adicι S F E ⋙ (toSystem S F (IntegerRing E)).inv) := inferInstance
  Functor.isoWhiskerLeft _ (rightDerivedExactIso (toSystem S F (IntegerRing E)).inv) ≪≫
    ((adicι S F E).mapDerivedPlusComp (toSystem S F (IntegerRing E)).inv).symm

variable (S F E) in
/-- The restriction of a complex of `ℓ`-adic systems to a chart, extended by zero, as a complex of
sheaves on the charts. -/
def chartComplexRestrictionIso :
    chartComplex S F E ⋙ (derivedRestriction (S.etaleTopology F) (IntegerRing E)).flip ≅
      (derivedFamily (chartRestriction S F E)).flip ⋙
        (Functor.whiskeringRight _ _ _).obj (chartComplex S F E) :=
  Functor.isoWhiskerRight (chartComplexIso S F E) _ ≪≫
    derivedFamilySquareIso (E' := extendedRestriction (S.etaleTopology F) (IntegerRing E))
      chartSheafSquare chartSheafSquare_naturality ≪≫
    Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso (chartComplexIso S F E).symm)

instance : (chartComplex S F E).Additive := inferInstanceAs (_ ⋙ _).Additive

instance : (chartComplex S F E).Linear (IntegerRing E) :=
  inferInstanceAs ((_ ⋙ _).Linear (IntegerRing E))

attribute [local instance] Functor.rightDerivedPlusCommShift

instance : (chartComplex S F E).CommShift ℤ := inferInstanceAs ((_ ⋙ _).CommShift ℤ)

/-- A fully faithful functor, on the maps between objects that are isomorphic to its values. -/
def mapAddEquiv {D D' : Type*} [Category* D] [Category* D'] [Preadditive D] [Preadditive D']
    (T : D ⥤ D') [T.Full] [T.Faithful] [T.Additive] {X Y : D} {A B : D'} (a : A ≅ T.obj X)
    (c : T.obj Y ≅ B) : (X ⟶ Y) ≃+ (A ⟶ B) where
  toFun x := (a.hom ≫ T.map x) ≫ c.hom
  invFun y := T.preimage (a.inv ≫ y ≫ c.inv)
  left_inv x := T.map_injective (by simp)
  right_inv y := by simp
  map_add' x y := by simp

/-- The sheaves `Ext^j(K, L)` of two complexes of `ℓ`-adic systems belong to a presheaf with a map
to a presheaf for those of the complexes of Weil systems. Over a chart, it is the map that the
inclusion of the `ℓ`-adic systems gives on the maps from the restriction of `K`. -/
theorem exists_presheaf_map (K L : Plus (ModuleSystem S F E)) (j : ℤ) :
    ∃ (P Q : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} (IntegerRing E)) (φ : P ⟶ Q),
      Nonempty (((extSystem S F E j).obj (op K)).obj L ≅
        (toSystem S F _).obj ((presheafToSheaf _ _).obj P)) ∧
      Nonempty (((Weil.extSystem S F _ j).obj (op ((adicι S F E).mapDerivedPlus.obj K))).obj
        ((adicι S F E).mapDerivedPlus.obj L) ≅
          (toSystem S F _).obj ((presheafToSheaf _ _).obj Q)) ∧
      ∀ X : Chart S F,
        ∃ (a : (((chartRestriction S F E).obj X).mapDerivedPlus.obj K ⟶ L⟦j⟧) ≃+ P.obj (op X))
          (b : ((adicι S F E).mapDerivedPlus.obj (((chartRestriction S F E).obj
            X).mapDerivedPlus.obj K) ⟶ (adicι S F E).mapDerivedPlus.obj (L⟦j⟧)) ≃+ Q.obj (op X)),
          ∀ x, φ.app (op X) (a x) = b ((adicι S F E).mapDerivedPlus.map x) := by
  let T := (toSystem S F (IntegerRing E)).inv.rightDerivedFunctorPlus
  have hT : T.IsEquivalence := Functor.isEquivalence_of_iso (rightDerivedExactIso _).symm
  let G := chartComplex S F E
  let e := chartComplexRestrictionIso S F E
  let c : G.obj (L⟦j⟧) ≅ (G.obj L)⟦j⟧ := (G.commShiftIso j).app L
  let φ := (mapsPresheafMap e (L⟦j⟧)).app (op K) ≫ ((mapsPresheaf (IntegerRing E)
    (derivedRestriction (S.etaleTopology F) (IntegerRing E))).map c.hom).app (op (G.obj K))
  exact ⟨_, _, φ, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, fun X ↦ ⟨(mapsToEquiv (IntegerRing E)).toAddEquiv,
    (mapAddEquiv T ((e.app K).app X) c).trans (mapsToEquiv (IntegerRing E)).toAddEquiv, fun x ↦
      (congrArg ((((mapsPresheaf (IntegerRing E) (derivedRestriction (S.etaleTopology F)
        (IntegerRing E))).map c.hom).app (op (G.obj K))).app (op X))
          (mapsPresheafMap_app_app e x)).trans (map_app_mapsToEquiv c.hom _)⟩⟩

/-- If a number `n` kills the kernels and cokernels on the maps over all charts, then it kills those
of the map of presheaves. -/
theorem exists_presheaf_map_of_smul {K L : Plus (ModuleSystem S F E)} {j : ℤ} {n : ℕ}
    (h : ∀ X : Chart S F,
      (∀ f : ((chartRestriction S F E).obj X).mapDerivedPlus.obj K ⟶ L⟦j⟧,
        (adicι S F E).mapDerivedPlus.map f = 0 → n • f = 0) ∧
      ∀ g : (adicι S F E).mapDerivedPlus.obj (((chartRestriction S F E).obj
        X).mapDerivedPlus.obj K) ⟶ (adicι S F E).mapDerivedPlus.obj (L⟦j⟧),
          ∃ f, (adicι S F E).mapDerivedPlus.map f = n • g) :
    ∃ (P Q : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} (IntegerRing E)) (φ : P ⟶ Q),
      Nonempty (((extSystem S F E j).obj (op K)).obj L ≅
        (toSystem S F _).obj ((presheafToSheaf _ _).obj P)) ∧
      Nonempty (((Weil.extSystem S F _ j).obj (op ((adicι S F E).mapDerivedPlus.obj K))).obj
        ((adicι S F E).mapDerivedPlus.obj L) ≅
          (toSystem S F _).obj ((presheafToSheaf _ _).obj Q)) ∧
      ∀ X, (∀ s, φ.app X s = 0 → n • s = 0) ∧ ∀ t, ∃ s, φ.app X s = n • t := by
  obtain ⟨P, Q, φ, i₁, i₂, hφ⟩ := exists_presheaf_map K L j
  refine ⟨P, Q, φ, i₁, i₂, fun X ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hφ X.unop
  refine ⟨a.surjective.forall.2 fun x hx ↦ ?_, b.surjective.forall.2 fun y ↦ ?_⟩
  · rw [← map_nsmul, (h X.unop).1 x (b.map_eq_zero_iff.1 ((hab x).symm.trans hx)), map_zero]
  · obtain ⟨x, hx⟩ := (h X.unop).2 y
    exact ⟨a x, (hab x).trans (by rw [hx, map_nsmul])⟩

end Adic

end WebsterWilliamson
