import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ExtComparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact

/-!
# The sheaves `Ext^j` of complexes of `ℓ`-adic systems

The sheaves `Ext^j(K, L)` of complexes of `ℓ`-adic systems are additive and linear in `K`, exact on
distinguished triangles in both arguments, and compatible with shifts. For `ℓ`-adic systems `K` and
`L`, the sheaf `Ext^0(K, L)` is that of the Weil systems, the sheaf of the maps from `K` to `L`.

## Main results

* `WebsterWilliamson.Adic.isHomological_extSystem_obj`
* `WebsterWilliamson.Adic.nonempty_shift_extSystem_iso`
* `WebsterWilliamson.Adic.nonempty_single_extSystem_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {C : Type*} [Category* C]
  (E : C ⥤ A ⥤ A) [∀ X, (E.obj X).Additive] [∀ X, PreservesFiniteLimits (E.obj X)]
  [∀ X, PreservesFiniteColimits (E.obj X)] (X : C)

instance {R : Type*} [Ring R] [Linear R A] [∀ X, (E.obj X).Linear R] :
    ((derivedFamily E).obj X).Linear R :=
  inferInstanceAs ((E.obj X).mapDerivedPlus.Linear R)

instance : ((derivedFamily E).obj X).CommShift ℤ :=
  inferInstanceAs ((E.obj X).mapDerivedPlus.CommShift ℤ)

instance : ((derivedFamily E).obj X).IsTriangulated :=
  inferInstanceAs (E.obj X).mapDerivedPlus.IsTriangulated

instance {Y : C} (f : X ⟶ Y) : NatTrans.CommShift ((derivedFamily E).map f) ℤ :=
  inferInstanceAs (NatTrans.CommShift (NatTrans.mapDerivedPlus (E.map f)) ℤ)

end

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [CommRing R] [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]

/-- For sheaves `K` and `L`, the sheaf `Ext^0(K, L)` is the sheaf of the maps from `K` to `L`. -/
theorem nonempty_single_extSheaf_iso (L : Sheaf J (ModuleCat.{0} R)) :
    Nonempty ((Plus.singleFunctor _ 0).op ⋙
      (extSheaf J R 0).flip.obj ((Plus.singleFunctor _ 0).obj L) ≅
        (mapsSheaf J R (extendedRestriction J R)).obj L) := by
  have i : Nonempty ((Plus.singleFunctor _ 0).op ⋙ (sheafMaps J R).obj
      ((Plus.singleFunctor _ 0).obj L) ≅ (mapsSheaf J R (extendedRestriction J R)).obj L) := by
    rw [show sheafMaps J R = mapsSheaf J R (derivedFamily (extendedRestriction J R)) from rfl]
    exact ⟨mapsSheafSingle J (extendedRestriction J R) L⟩
  exact i.map fun i ↦ Functor.isoWhiskerLeft (Plus.singleFunctor _ 0).op ((sheafMaps J R).mapIso
    ((shiftFunctorZero _ ℤ).app ((Plus.singleFunctor _ 0).obj L))) ≪≫ i

end

namespace Adic

open QuotientStack FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {L : Plus (ModuleSystem S F E)} {j : ℤ}

instance (X : Chart S F) : ((chartRestriction S F E).obj X).Linear (IntegerRing E) := by
  let T := toSystem S F (IntegerRing E)
  have : T.Linear (IntegerRing E) := ⟨fun _ _ ↦ rfl⟩
  have : ((weilRestriction S F E).obj X).Linear (IntegerRing E) :=
    inferInstanceAs ((chartSheaf S F E ⋙ (extendedRestriction _ _).obj X ⋙ T).Linear _)
  exact ⟨fun f r ↦ ObjectProperty.hom_ext _ (((weilRestriction S F E).obj X).map_smul r f)⟩

instance : ((extSystem S F E j).flip.obj L).rightOp.IsHomological :=
  isHomological_op_comp (𝟭 _) ((mapsSheaf (S.etaleTopology F) (IntegerRing E)
    (derivedFamily (chartRestriction S F E))).obj (L⟦j⟧)) (toSystem S F (IntegerRing E))

instance : ((extSystem S F E j).flip.obj L).Additive where
  map_add {_ _ f g} := congrArg Quiver.Hom.unop
    (((extSystem S F E j).flip.obj L).rightOp.map_add (f := f.unop) (g := g.unop))

theorem extSystem_map_smul {K K' : Plus (ModuleSystem S F E)} (r : IntegerRing E) (f : K ⟶ K') :
    ((extSystem S F E j).flip.obj L).map (r • f).op =
      r • ((extSystem S F E j).flip.obj L).map f.op :=
  congrArg (toSystem S F (IntegerRing E)).map (mapsSheaf_map_smul (IntegerRing E)
    (S.etaleTopology F) (derivedFamily (chartRestriction S F E)) (L⟦j⟧) r f)

/-- A distinguished triangle gives exact sequences for a complex `K`. -/
theorem isHomological_extSystem_obj (K : Plus (ModuleSystem S F E)) :
    ((extSystem S F E j).obj (op K)).IsHomological :=
  have := isHomological_mapsSheaf (IntegerRing E) (derivedFamily (chartRestriction S F E))
    (S.etaleTopology F) K j
  isHomological_comp _ (toSystem S F (IntegerRing E)) fun _ h ↦ h.map _

/-- The sheaves `Ext^j(K, L)` for a shift of `K`. -/
theorem nonempty_shift_extSystem_iso {a b : ℤ} (h : b + a = j) :
    Nonempty ((shiftFunctor _ a).op ⋙ (extSystem S F E j).flip.obj L ≅
      (extSystem S F E b).flip.obj L) :=
  let M := mapsSheaf (S.etaleTopology F) (IntegerRing E) (derivedFamily (chartRestriction S F E))
  ⟨Functor.isoWhiskerRight (mapsSheafShift (L⟦j⟧) _ _ (add_neg_cancel a) ≪≫
    M.mapIso ((shiftFunctorAdd' _ j (-a) b (by lia)).symm.app L)) (toSystem S F (IntegerRing E))⟩

variable (L : ModuleSystem S F E)

/-- The sheaf of the maps between two `ℓ`-adic systems, on the charts. -/
theorem nonempty_mapsSheaf_chartRestriction_iso :
    Nonempty ((mapsSheaf (S.etaleTopology F) (IntegerRing E) (chartRestriction S F E)).obj L ≅
      (chartSheaf S F E).op ⋙ (mapsSheaf (S.etaleTopology F) (IntegerRing E)
        (extendedRestriction _ _)).obj ((chartSheaf S F E).obj L)) := by
  let G := chartSheaf S F E
  let J := S.etaleTopology F
  let sq : G ⋙ (extendedRestriction J (IntegerRing E)).flip ≅
      (chartRestriction S F E).flip ⋙ (Functor.whiskeringRight _ _ _).obj G :=
    NatIso.ofComponents (fun V ↦ NatIso.ofComponents (fun X ↦ (chartSheafSquare X).app V)
      fun f ↦ congr_app (chartSheafSquare_naturality f) V)
        fun f ↦ NatTrans.ext (funext fun X ↦ (chartSheafSquare X).hom.naturality f)
  exact ⟨(mapsSheafIso (L := G.obj L) J sq (mapsToFullyFaithful (IntegerRing E) G L)).symm⟩

theorem nonempty_single_extSystem_mapsSheaf_iso :
    Nonempty ((Plus.singleFunctor _ 0).op ⋙
      (extSystem S F E 0).flip.obj ((Plus.singleFunctor _ 0).obj L) ≅
        (mapsSheaf (S.etaleTopology F) (IntegerRing E) (chartRestriction S F E)).obj L ⋙
          toSystem S F (IntegerRing E)) :=
  ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Plus.singleFunctor _ 0).op
      ((mapsSheaf (S.etaleTopology F) (IntegerRing E) (derivedFamily
        (chartRestriction S F E))).mapIso ((shiftFunctorZero _ ℤ).app
          ((Plus.singleFunctor _ 0).obj L))) ≪≫ mapsSheafSingle _ (chartRestriction S F E) L)
            (toSystem S F (IntegerRing E))⟩

theorem nonempty_single_weilExtSystem_iso :
    Nonempty ((adicι S F E ⋙ Plus.singleFunctor _ 0).op ⋙
      (Weil.extSystem S F (IntegerRing E) 0).flip.obj ((Plus.singleFunctor _ 0).obj L.obj) ≅
        ((chartSheaf S F E).op ⋙ (mapsSheaf (S.etaleTopology F) (IntegerRing E)
          (extendedRestriction _ _)).obj ((chartSheaf S F E).obj L)) ⋙
            toSystem S F (IntegerRing E)) := by
  let T := toSystem S F (IntegerRing E)
  let G := chartSheaf S F E
  let c : G ⋙ T ≅ adicι S F E := Functor.isoWhiskerLeft _ T.asEquivalence.counitIso
  let s : adicι S F E ⋙ Plus.singleFunctor _ 0 ≅
      (G ⋙ Plus.singleFunctor _ 0) ⋙ T.mapDerivedPlus :=
    (Functor.isoWhiskerLeft G (singlePlusIso T) ≪≫
      Functor.isoWhiskerRight c (Plus.singleFunctor _ 0)).symm
  obtain ⟨i⟩ := Weil.nonempty_toSystem_extSystem_iso (j := 0) ((singlePlusIso T).app (G.obj L) ≪≫
    (Plus.singleFunctor _ 0).mapIso (c.app L))
  obtain ⟨i'⟩ := nonempty_single_extSheaf_iso _ _ (G.obj L)
  exact ⟨Functor.isoWhiskerRight ((NatIso.op s).symm ≪≫ Functor.opComp _ _) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫
    Functor.isoWhiskerRight (Functor.opComp _ _) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i' T) ≪≫
    (Functor.associator _ _ _).symm⟩

/-- For `ℓ`-adic systems `K` and `L`, the sheaf `Ext^0(K, L)` is that of the Weil systems, the sheaf
of the maps from `K` to `L`. -/
theorem nonempty_single_extSystem_iso :
    Nonempty ((Plus.singleFunctor _ 0).op ⋙
      (extSystem S F E 0).flip.obj ((Plus.singleFunctor _ 0).obj L) ≅
        (adicι S F E ⋙ Plus.singleFunctor _ 0).op ⋙
          (Weil.extSystem S F (IntegerRing E) 0).flip.obj
            ((Plus.singleFunctor _ 0).obj L.obj)) := by
  obtain ⟨i₁⟩ := nonempty_single_extSystem_mapsSheaf_iso L
  obtain ⟨i₂⟩ := nonempty_mapsSheaf_chartRestriction_iso L
  obtain ⟨i₃⟩ := nonempty_single_weilExtSystem_iso L
  exact ⟨i₁ ≪≫ Functor.isoWhiskerRight i₂ _ ≪≫ i₃.symm⟩

end Adic

end WebsterWilliamson
