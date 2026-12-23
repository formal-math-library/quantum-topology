import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ConstantComplex
import Canon.Lemmas.GeometricCanonicalBasis.DerivedComposition
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedSingle

/-!
# Maps of right derived functors and resolutions

Let `F ⋙ T ≅ T' ⋙ F'` be a commutative square of functors between abelian categories such that `T`
and `T'` are exact, for example the direct images of sheaves of modules and of their underlying
sheaves of abelian groups. We compare maps of right derived functors along `F` and along `F'`. A map
`M ⟶ F N` of objects then gives an isomorphism of right derived functors if and only if a map of
resolutions of `T M` and `T' N` does so on complexes.

## Main definitions

* `squareMap`: a commutative square of functors on complexes up to homotopy.

## Main results

* `isIso_derivedMap_square_iff`: maps of right derived functors after exact functors.
* `isIso_derivedMap_single_iff`: maps of right derived functors and maps of resolutions.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D C' D' E : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Category* E] [Abelian C] [Abelian D] [Abelian C'] [Abelian D'] [Abelian E] {F : C ⥤ D}
  {T : D ⥤ D'} {T' : C ⥤ C'} {F' : C' ⥤ D'} {G : D' ⥤ E} {H : C' ⥤ E} [F.Additive] [T.Additive]
  [T'.Additive] [F'.Additive] [G.Additive] [H.Additive] (e : F ⋙ T ≅ T' ⋙ F')

section Single

omit [F'.Additive] in
/-- The map in degree zero from the image of an object to a complex. -/
lemma comp_fromSingle_f {N : C} {L : CochainComplex C' ℤ} {b : T'.obj N ⟶ L.X 0}
    (hb : b ≫ L.d 0 1 = 0) :
    ((HomologicalComplex.singleMapHomologicalComplex T' (.up ℤ) 0).hom.app N ≫ fromSingle hb).f 0 =
      T'.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).hom ≫ b := by
  have h := HomologicalComplex.mkHomFromSingle_f (c := .up ℤ) (K := L) (j := 0) b fun k hk ↦ by
    obtain rfl : 1 = k := hk
    exact hb
  refine (HomologicalComplex.comp_f _ _ _).trans ((congrArg₂ (· ≫ ·)
    (HomologicalComplex.singleMapHomologicalComplex_hom_app_self T' (.up ℤ) 0 N) h).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))

variable {M : D} {N : C} (c : M ⟶ F.obj N) {K : CochainComplex D' ℤ} {L : CochainComplex C' ℤ}
  {a : T.obj M ⟶ K.X 0} (ha : a ≫ K.d 0 1 = 0) {b : T'.obj N ⟶ L.X 0} (hb : b ≫ L.d 0 1 = 0)
  {r : K ⟶ (F'.mapHomologicalComplex (.up ℤ)).obj L}
  (hr : a ≫ r.f 0 = T.map c ≫ e.hom.app N ≫ F'.map b)

include hr

/-- A map between resolutions that is compatible with a map of objects. -/
theorem map_single_comp_fromSingle :
    (T.mapHomologicalComplex (.up ℤ)).map ((HomologicalComplex.single D (.up ℤ) 0).map c ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app N) ≫
      (NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app
        ((HomologicalComplex.single C (.up ℤ) 0).obj N) ≫
      (F'.mapHomologicalComplex (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex T' (.up ℤ) 0).hom.app N ≫ fromSingle hb) =
    ((HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).hom.app M ≫
      fromSingle ha) ≫ r := by
  let i := (HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).inv.app M
  rw [← cancel_epi i]
  apply HomologicalComplex.from_single_hom_ext
  refine congrArg (i.f 0 ≫ ·) ?_
  have h₁ : ((HomologicalComplex.single D (.up ℤ) 0).map c ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app N).f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom ≫ c ≫
          F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv := by
    refine (HomologicalComplex.comp_f _ _ _).trans ((congrArg₂ (· ≫ ·)
      (HomologicalComplex.single_map_f_self _ _ _)
      (HomologicalComplex.singleMapHomologicalComplex_inv_app_self F (.up ℤ) 0 N)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))))
  have h₂ {A : D} {B : C} (i : A ≅ M) (j : B ≅ N) {x : K.X 0 ⟶ F'.obj (L.X 0)}
      (hx : a ≫ x = T.map c ≫ e.hom.app N ≫ F'.map b) :
      T.map (i.hom ≫ c ≫ F.map j.inv) ≫ e.hom.app B ≫ F'.map (T'.map j.hom ≫ b) =
        (T.map i.hom ≫ a) ≫ x := by
    have h₃ := e.hom.naturality j.inv
    dsimp only [Functor.comp_map, Functor.comp_obj] at h₃
    simp only [Category.assoc, hx, Functor.map_comp, reassoc_of% h₃]
    rw [← F'.map_comp_assoc, ← T'.map_comp, Iso.inv_hom_id]
    simp
  exact (congrArg₂ (T.map · ≫ e.hom.app _ ≫ F'.map ·) h₁ (comp_fromSingle_f hb)).trans
    ((h₂ _ _ hr).trans (congrArg (· ≫ r.f 0) (comp_fromSingle_f ha)).symm)

end Single

/-- A commutative square of functors on bounded below complexes up to homotopy. -/
def squareMap : F.mapHomotopyCategoryPlus ⋙ T.mapHomotopyCategoryPlus ⟶
    T'.mapHomotopyCategoryPlus ⋙ F'.mapHomotopyCategoryPlus :=
  (Functor.mapHomotopyCategoryPlusCompIso e).hom ≫
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl _)).inv

/-- The components of `squareMap` are given by the values of `e`. -/
theorem squareMap_app_hom (K : HomotopyCategory.Plus C) :
    ((squareMap e).app K).hom = (HomotopyCategory.quotient D' (.up ℤ)).map
      ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K.obj.as) := by
  refine ((HomotopyCategory.quotient D' (.up ℤ)).map_comp _ _).symm.trans (congrArg _ ?_)
  ext n
  exact Category.comp_id _

variable {ρ : F ⋙ T ⋙ G ⟶ T' ⋙ H} {ρ' : F' ⋙ G ⟶ H}
  (h : ∀ N, ρ.app N = G.map (e.hom.app N) ≫ ρ'.app (T'.obj N))

include h

/-- The maps on complexes along the two sides of the square. -/
theorem compositionMap_square {M : HomotopyCategory.Plus D} {N : HomotopyCategory.Plus C}
    (φ : M ⟶ F.mapHomotopyCategoryPlus.obj N) :
    (T ⋙ G).mapHomotopyCategoryPlus.map φ ≫ (compositionMap ρ).app N =
      G.mapHomotopyCategoryPlus.map (T.mapHomotopyCategoryPlus.map φ ≫ (squareMap e).app N) ≫
        (compositionMap ρ').app (T'.mapHomotopyCategoryPlus.obj N) := by
  have h₁ : (compositionMap ρ).app N = G.mapHomotopyCategoryPlus.map ((squareMap e).app N) ≫
      (compositionMap ρ').app (T'.mapHomotopyCategoryPlus.obj N) := by
    apply ObjectProperty.hom_ext
    refine (compositionMap_app_hom ρ N).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
      (congrArg (G.mapHomotopyCategory (.up ℤ)).map (squareMap_app_hom e N))
        (compositionMap_app_hom ρ' _)).symm)
    refine Eq.trans (congrArg _ ?_) ((HomotopyCategory.quotient E (.up ℤ)).map_comp _ _)
    ext n
    exact h _
  rw [h₁, Functor.map_comp, Category.assoc]
  obtain ⟨φ⟩ := φ
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient D (.up ℤ)).map_surjective
    (X := M.obj.as) (Y := (F.mapHomotopyCategoryPlus.obj N).obj.as) φ
  rfl

variable [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory C']
  [HasDerivedCategory D'] [HasDerivedCategory E] [EnoughInjectives C] [EnoughInjectives D]
  [EnoughInjectives C'] [EnoughInjectives D'] [F.PreservesInjectiveObjects]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits T']
  [PreservesFiniteColimits T'] [PreservesAcyclic T G] [PreservesAcyclic T' H]
  [PreservesAcyclic F' G]

/-- Maps of right derived functors after exact functors. -/
theorem isIso_derivedMap_square_iff {M : HomotopyCategory.Plus D} {N : HomotopyCategory.Plus C}
    (φ : M ⟶ F.mapHomotopyCategoryPlus.obj N) :
    IsIso (derivedMap ρ φ) ↔
      IsIso (derivedMap ρ' (T.mapHomotopyCategoryPlus.map φ ≫ (squareMap e).app N)) := by
  obtain ⟨I, I', s, t, a, hs, ht, h'⟩ := exists_injective_map φ
  have h₁ : IsIso (Plus.Qh.map s) := Localization.inverts Plus.Qh _ _ hs
  have h₂ : IsIso (Plus.Qh.map t) := Localization.inverts Plus.Qh _ _ ht
  have h₃ : IsIso (Plus.Qh.map (T.mapHomotopyCategoryPlus.map s)) :=
    isInvertedBy_mapHomotopyCategoryPlus_Qh _ _ hs
  have h₄ : IsIso (Plus.Qh.map (T'.mapHomotopyCategoryPlus.map t)) :=
    isInvertedBy_mapHomotopyCategoryPlus_Qh _ _ ht
  have h₅ : T.mapHomotopyCategoryPlus.map s ≫
      T.mapHomotopyCategoryPlus.map a ≫ (squareMap e).app _ =
        (T.mapHomotopyCategoryPlus.map φ ≫ (squareMap e).app N) ≫
          F'.mapHomotopyCategoryPlus.map (T'.mapHomotopyCategoryPlus.map t) := by
    have h₅ := (squareMap e).naturality t
    rw [← Category.assoc, ← Functor.map_comp, h', Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) h₅
  have h₆ := PreservesAcyclic.isIso (F := T) (G := G) I
  have h₇ := PreservesAcyclic.isIso (F := T') (G := H) I'
  rw [isIso_derivedMap_iff_of_comp_eq ρ s t h', isIso_derivedMap_iff,
    isIso_derivedMap_iff_of_comp_eq ρ' _ _ h₅, isIso_derivedMap_iff, compositionMap_square e h]
  rfl

variable {M : D} {N : C} (c : M ⟶ F.obj N) {K : CochainComplex.Plus D'}
  {L : CochainComplex.Plus C'} {a : T.obj M ⟶ K.obj.X 0} {ha : a ≫ K.obj.d 0 1 = 0}
  {b : T'.obj N ⟶ L.obj.X 0} {hb : b ≫ L.obj.d 0 1 = 0} (ha' : QuasiIso (fromSingle ha))
  (hb' : QuasiIso (fromSingle hb)) {r : K.obj ⟶ (F'.mapHomologicalComplex (.up ℤ)).obj L.obj}
  (hr : a ≫ r.f 0 = T.map c ≫ e.hom.app N ≫ F'.map b)
  [IsIso (G.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient D').obj K))]
  [IsIso (H.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C').obj L))]

include ha' hb' hr

/-- The map of right derived functors that a map of objects gives is an isomorphism if and only if
it is one on resolutions that compute the right derived functors. -/
theorem isIso_derivedMap_single_iff :
    IsIso (derivedMap ρ ((HomotopyCategory.Plus.singleFunctor D 0).map c ≫
      F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app N)) ↔
    QuasiIso ((G.mapHomologicalComplex _).map r ≫
      (NatTrans.mapHomologicalComplex ρ' _).app L.obj) := by
  let K' := (HomotopyCategory.Plus.quotient D').obj K
  let L' := (HomotopyCategory.Plus.quotient C').obj L
  let s : T.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor D 0).obj M) ⟶ K' :=
    ⟨(HomotopyCategory.quotient D' _).map
      ((HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).hom.app M ≫ fromSingle ha)⟩
  let t : T'.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.singleFunctor C 0).obj N) ⟶ L' :=
    ⟨(HomotopyCategory.quotient C' _).map
      ((HomologicalComplex.singleMapHomologicalComplex T' (.up ℤ) 0).hom.app N ≫ fromSingle hb)⟩
  let r' : K' ⟶ F'.mapHomotopyCategoryPlus.obj L' := ⟨(HomotopyCategory.quotient D' _).map r⟩
  let i : (T.mapHomologicalComplex (.up ℤ)).obj ((HomologicalComplex.single D (.up ℤ) 0).obj M) ≅
      (HomologicalComplex.single D' (.up ℤ) 0).obj (T.obj M) :=
    (HomologicalComplex.singleMapHomologicalComplex T (.up ℤ) 0).app M
  let j : (T'.mapHomologicalComplex (.up ℤ)).obj ((HomologicalComplex.single C (.up ℤ) 0).obj N) ≅
      (HomologicalComplex.single C' (.up ℤ) 0).obj (T'.obj N) :=
    (HomologicalComplex.singleMapHomologicalComplex T' (.up ℤ) 0).app N
  have hs : IsIso (Plus.Qh.map s) :=
    (isIso_Qh_map_iff_quasiIso rfl).2 (quasiIso_comp i.hom (fromSingle ha))
  have ht : IsIso (Plus.Qh.map t) :=
    (isIso_Qh_map_iff_quasiIso rfl).2 (quasiIso_comp j.hom (fromSingle hb))
  let φ := (HomotopyCategory.Plus.singleFunctor D 0).map c ≫
    F.mapHomotopyCategoryPlusSingleFunctorIso.inv.app N
  have h₁ : s ≫ r' = (T.mapHomotopyCategoryPlus.map φ ≫ (squareMap e).app _) ≫
      F'.mapHomotopyCategoryPlus.map t := by
    have h₁ : φ.hom = (HomotopyCategory.quotient D _).map
        ((HomologicalComplex.single D (.up ℤ) 0).map c ≫
          (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app N) :=
      (congrArg (_ ≫ ·) (mapHomotopyCategoryPlusSingleFunctorIso_inv_app_hom F N)).trans
        ((HomotopyCategory.quotient D (.up ℤ)).map_comp _ _).symm
    let Q := HomotopyCategory.quotient D' (.up ℤ)
    apply ObjectProperty.hom_ext
    refine (Q.map_comp _ r).symm.trans
      ((congrArg Q.map (map_single_comp_fromSingle e c ha hb hr).symm).trans ?_)
    refine ((Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact (congrArg₂ (fun x y ↦ (T.mapHomotopyCategory (.up ℤ)).map x ≫ y) h₁
      (squareMap_app_hom e _)).symm
  rw [isIso_derivedMap_square_iff e h, isIso_derivedMap_iff_of_comp_eq ρ' s t h₁,
    isIso_derivedMap_iff]
  refine isIso_Qh_map_iff_quasiIso ?_
  exact (congrArg (_ ≫ ·) (compositionMap_app_hom ρ' L')).trans
    ((HomotopyCategory.quotient E _).map_comp _ _).symm

end ComparisonTheorems.GeometricCanonicalBasis
