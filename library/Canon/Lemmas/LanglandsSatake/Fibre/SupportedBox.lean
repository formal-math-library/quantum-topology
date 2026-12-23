import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.Exact.SupportedPullback
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ShriekPullbackProduct
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.SourceChartConstant

/-!
# Boxes of sections with support at the points over the closed set

Let `E` be closed in `Z`, `N` a holonomic complex on `Z` and `B` a holonomic module on `V`. The cone
of `RΓ_E N ⟶ N` is built by triangles from extensions of modules from affine opens missing `E`,
whose extraordinary inverse images at the points of `E` vanish. So the box with `B` of
`RΓ_E N ⟶ N` is inverted at every point of `Z × V` over `E`.

## Main results

* `LanglandsSatake.isZero_shriekPullback_extendFromOpen`
* `LanglandsSatake.isZero_shriekPullback_box_extension`
* `LanglandsSatake.isIso_holPull_map_box`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison DerivedCategory

namespace LanglandsSatake

section General

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {T : Type*} [Category T] [HasZeroObject T]
  [Preadditive T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (G : DerivedCategory (SheafOfModules.{u} R) ⥤ T) [G.CommShift ℤ] [G.IsTriangulated]

/-- A triangulated functor that inverts the map from the sections with support off `W` of a module
vanishes on the extension from `W` of its resolution. -/
private theorem isZero_obj_extendComplex {E : Closeds X} {W : Opens X} (hW : E.compl = W)
    {K : SheafOfModules.{u} R} (Res : InjectiveResolution K)
    (hf : ∀ n, IsFlasqueModule (Res.cochainComplex.X n))
    (h : IsIso (G.map ((derivedSupportedSectionsι E R).app ((singleFunctor _ 0).obj K)))) :
    IsZero (G.obj (DerivedCategory.Q.obj (extendComplex W Res.cochainComplex))) := by
  subst hW
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing E.compl R)) :=
    HasDerivedCategory.standard _
  obtain ⟨J, adj, _, -⟩ := exists_derived_restrictModules_adjunction E.compl R
  obtain ⟨e⟩ := nonempty_obj_restrict_iso_extendFromOpen E.compl adj Res.cochainComplex 0 hf
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections (Z := E) adj
      ((singleFunctor _ 0).obj K)
  have hz := (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hΔ)).2 h
  have e₀ : (singleFunctor _ 0).obj K ≅ DerivedCategory.Q.obj Res.cochainComplex :=
    @asIso _ _ _ _ (DerivedCategory.Q.map Res.ι') (Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso _ _) Res.ι' (inferInstance : QuasiIso Res.ι'))
  exact hz.of_iso (G.mapIso (e.symm ≪≫
    J.mapIso ((restrictModules E.compl R).mapDerivedCategory.mapIso e₀.symm)))

/-- A triangulated property of the extensions from the opens of a family stable under intersection
holds for the direct image of the restriction of a module to a finite union of them. -/
private theorem prop_obj_restrict (D : Opens X)
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing D R))]
    {J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
      DerivedCategory (SheafOfModules.{u} R)}
    (adj : (restrictModules D R).mapDerivedCategory ⊣ J)
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {K : SheafOfModules.{u} R} (Res : InjectiveResolution K)
    (hf : ∀ n, IsFlasqueModule (Res.cochainComplex.X n)) (S : Set (Opens X))
    (hinf : ∀ U ∈ S, ∀ V ∈ S, U ⊓ V ∈ S)
    (h : ∀ U ∈ S, P (DerivedCategory.Q.obj (extendComplex U Res.cochainComplex)))
    {s : Finset (Opens X)} (hs : ∀ U ∈ s, U ∈ S) (hD : s.sup id = D) :
    P (J.obj ((restrictModules D R).mapDerivedCategory.obj ((singleFunctor _ 0).obj K))) := by
  obtain ⟨e⟩ := nonempty_obj_restrict_iso_extendFromOpen D adj Res.cochainComplex 0 hf
  have e₀ : (singleFunctor _ 0).obj K ≅ DerivedCategory.Q.obj Res.cochainComplex :=
    @asIso _ _ _ _ (DerivedCategory.Q.map Res.ι') (Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso _ _) Res.ι' (inferInstance : QuasiIso Res.ι'))
  refine P.prop_of_iso
    ((J.mapIso ((restrictModules D R).mapDerivedCategory.mapIso e₀)) ≪≫ e).symm ?_
  rw [← hD]
  exact prop_extendFromOpen_finset_sup (K := Res.cochainComplex) P hf S hinf h s hs

/-- A triangulated property of a module in degree zero holds of it in each degree. -/
private theorem prop_singleFunctor_obj {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (P : ObjectProperty (DerivedCategory C)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (n : ℤ) {M : C} (h : P ((singleFunctor C 0).obj M)) : P ((singleFunctor C n).obj M) :=
  P.prop_of_iso (((singleFunctors C).shiftIso (-n) n 0 (by omega)).app M) (P.le_shift (-n) _ h)

end General

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {Z V : SmoothVariety k}

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Holonomic modules are quasi-coherent. -/
private theorem isQuasicoherentDModule_of_holonomic {X : Over (Spec (CommRingCat.of k))}
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : IsHolonomicDModule K) :
    isQuasicoherentDModule X K :=
  hK.isQuasicoherent

include P in
/-- At the points of `E` the sections with support on `E` are the complex. -/
private theorem isIso_shriekPullback_map_supportedSectionsι (E : Closeds Z.obj.left.toTopCat)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hN : holonomicComplexes Z.obj N) (x : point ⟶ Z) (hx : pointImage x ∈ E) :
    IsIso ((shriekPullback x.hom).map
      ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N)) := by
  have := isIso_holPull_map_supportedSectionsι P E ⟨N, hN⟩ x hx
  exact (holonomicComplexes _).ι.map_isIso ((P.holPull x).map (holSupportedSectionsι E ⟨N, hN⟩))

include P in
/-- The extension of a holonomic module from an affine open has no costalk outside it. -/
theorem isZero_shriekPullback_extendFromOpen (x : point ⟶ Z) {W : Z.obj.left.Opens}
    (hW : IsAffineOpen W) (hx : pointImage x ∉ W)
    {K : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (hK : IsHolonomicDModule K) :
    IsZero ((shriekPullback x.hom).obj ((singleFunctor _ 0).obj
      ((extendFromOpen W (differentialOperatorSheaf Z.obj)).obj K))) := by
  have : Z.obj.left.IsSeparated := ⟨by
    rw [terminal.hom_ext (terminal.from Z.obj.left) (Z.obj.hom ≫ terminal.from _)]
    have := Z.property.2.1
    infer_instance⟩
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Z.obj)
  let Res : InjectiveResolution K := InjectiveResolution.of K
  obtain ⟨e'⟩ := nonempty_iso_extendComplex_cochainComplex
    (isQuasicoherentDModule_of_holonomic hK) Res hW
  let E : Closeds Z.obj.left.toTopCat := ⟨(W : Set Z.obj.left)ᶜ, W.2.isClosed_compl⟩
  exact (isZero_obj_extendComplex (shriekPullback x.hom) (E := E) (W := W)
    (Opens.ext (compl_compl _)) Res
    (fun n U V h => Scheme.Modules.surjective_map_of_injective (Res.cochainComplex.X n) (homOfLE h))
    (isIso_shriekPullback_map_supportedSectionsι P E (holonomicComplexes_single _ hK) x hx)).of_iso
      ((shriekPullback x.hom).mapIso e')

variable {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}

omit [IsAlgClosed k] in
/-- Where a module has no extraordinary inverse image its box has none. -/
theorem isZero_shriekPullback_box_single (x : point ⟶ Z)
    {K : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    (hK : IsZero ((shriekPullback x.hom).obj ((singleFunctor _ 0).obj K))) :
    IsZero ((shriekPullback (prodVarietyMap x V).hom).obj
      (((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.obj
        ((singleFunctor _ 0).obj K))) := by
  obtain ⟨e⟩ := nonempty_shriekPullback_prod_map_externalProduct_iso_of_degree x.hom 0 B
    (hK.iso ((singleFunctor _ 0).map_isZero (isZero_zero _)))
  refine IsZero.of_iso ?_ ((shriekPullback (prodVarietyMap x V).hom).mapIso
    ((((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategorySingleFunctor 0).app K) ≪≫ e)
  exact (singleFunctor _ 0).map_isZero
    (((externalProduct (point (k := k)).obj V.obj).flip.obj B).map_isZero (isZero_zero _))

include P in
/-- **The box of an extension from an open has no inverse image over a point outside it.** -/
theorem isZero_shriekPullback_box_extension (x : point ⟶ Z) (D : Z.obj.left.Opens)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj)))]
    (hx : pointImage x ∉ D)
    {J : DerivedCategory (SheafOfModules.{u}
        (restrictSheafRing D (differentialOperatorSheaf Z.obj))) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (adj : (restrictModules D (differentialOperatorSheaf Z.obj)).mapDerivedCategory ⊣ J)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hN : holonomicComplexes Z.obj N) :
    IsZero ((shriekPullback (prodVarietyMap x V).hom).obj
      (((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.obj
        (J.obj ((restrictModules D (differentialOperatorSheaf Z.obj)).mapDerivedCategory.obj
          N)))) := by
  have : CompactSpace Z.obj.left := compactSpace_of_quasiCompact (X := Z.obj)
  have : IsLocallyNoetherian Z.obj.left := LocallyOfFiniteType.isLocallyNoetherian Z.obj.hom
  have : IsNoetherian Z.obj.left := ⟨⟩
  have : Z.obj.left.IsSeparated := ⟨by
    rw [terminal.hom_ext (terminal.from Z.obj.left) (Z.obj.hom ≫ terminal.from _)]
    have := Z.property.2.1
    infer_instance⟩
  let R := differentialOperatorSheaf Z.obj
  let G := ((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory ⋙
    shriekPullback (prodVarietyMap x V).hom
  let : J.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : J.IsTriangulated := adj.isTriangulated_rightAdjoint
  let Q := ((restrictModules D R).mapDerivedCategory ⋙ J ⋙ G).kernel
  have : Q.IsTriangulated := Triangulated.isTriangulated_kernel _
  have := Triangulated.isTriangulated_kernel G
  have := Triangulated.isClosedUnderIsomorphisms_kernel G
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hN
  refine prop_of_homology_mem Q IsHolonomicDModule (fun n K hK => ?_) N a b fun i _ _ => hH i
  refine Q.prop_of_iso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app K)
    (Q.le_shift (-n) _ ?_)
  have := SheafOfModules.isGrothendieckAbelian R
  let Res : InjectiveResolution K := InjectiveResolution.of K
  obtain ⟨s, hs, hD⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.1
    ⟨(NoetherianSpace.isCompact (D : Set Z.obj.left)), D.2⟩
  classical
  have hsup : (hs.toFinset.image fun U => U.1).sup id = D := by
    refine Opens.ext ((Eq.trans ?_ hD.symm))
    rw [Finset.sup_image, Finset.sup_eq_iSup, Opens.coe_iSup]
    simp only [Opens.coe_iSup, Set.Finite.mem_toFinset, Function.comp_apply, id]
  refine prop_obj_restrict D adj G.kernel Res (fun n U V h =>
    Scheme.Modules.surjective_map_of_injective (Res.cochainComplex.X n) (homOfLE h))
    {U | IsAffineOpen U ∧ U ≤ D} (fun U hU U' hU' => ⟨hU.1.inf hU'.1, inf_le_left.trans hU.2⟩)
    (fun U hU => ?_) (fun U hU => ?_) hsup
  · obtain ⟨eU⟩ := nonempty_iso_extendComplex_cochainComplex
      (isQuasicoherentDModule_of_holonomic hK) Res hU.1
    exact G.kernel.prop_of_iso eU (isZero_shriekPullback_box_single x
      (isZero_shriekPullback_extendFromOpen P x hU.1 (fun h => hx (hU.2 h)) hK))
  · obtain ⟨U', -, rfl⟩ := Finset.mem_image.1 hU
    exact ⟨U'.2, hsup ▸ Finset.le_sup (f := id) hU⟩

omit [IsAlgClosed k] in
/-- The exterior product of a holonomic complex with a holonomic module is holonomic. -/
private theorem holonomicComplexes_externalProduct {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom]
    [Smooth Y.hom] [Smooth (X ⨯ Y).hom] {B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hB : IsHolonomicDModule B)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hN : holonomicComplexes X N) :
    holonomicComplexes (X ⨯ Y)
      (((externalProduct X Y).flip.obj B).mapDerivedCategory.obj N) := by
  have h : holonomicComplexes (X ⨯ Y) =
    boundedHomologyIn (IsHolonomicDModule (X := X ⨯ Y)) := rfl
  refine boundedHomologyIn_obj_of_single _ _ _ (fun n K hK => ?_) hN
  have h₁ := prop_singleFunctor_obj (holonomicComplexes (X ⨯ Y)) n (holonomicComplexes_single _
    (isHolonomicDModule_externalProduct ‹Smooth (X ⨯ Y).hom› hK hB))
  have h₂ := (holonomicComplexes (X ⨯ Y)).prop_of_iso
    ((((externalProduct X Y).flip.obj B).mapDerivedCategorySingleFunctor n).app K).symm h₁
  rwa [h] at h₂

variable (hB : IsHolonomicDModule B)

include hB in
omit [IsAlgClosed k] in
/-- The box of a holonomic complex with a holonomic module is holonomic. -/
theorem holonomicComplexes_box
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hN : holonomicComplexes Z.obj N) :
    holonomicComplexes (prodVariety Z V).obj
      (((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.obj N) :=
  holonomicComplexes_externalProduct hB hN

omit [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A point of a product lies on the slice through its first component. -/
theorem exists_comp_prodVarietyMap_eq (x : point ⟶ prodVariety Z V) :
    ∃ g : point ⟶ prodVariety (point (k := k)) V,
      g ≫ prodVarietyMap (x ≫ prodVarietyFst Z V) V = x :=
  ⟨ObjectProperty.homMk (prod.lift (𝟙 _) (x ≫ prodVarietySnd Z V).hom),
    ObjectProperty.hom_ext _ ((prod.lift_map _ _ (x ≫ prodVarietyFst Z V).hom (𝟙 _)).trans
      ((congrArg₂ prod.lift (Category.id_comp _) (Category.comp_id _)).trans
        (Limits.prod.hom_ext (prod.lift_fst _ _) (prod.lift_snd _ _))))⟩

include P in
/-- On the slice over a point of `E` the box inverts the map from the sections with support. -/
theorem isIso_shriekPullback_map_box (E : Closeds Z.obj.left.toTopCat) (N : Hol.{w} Z)
    (x : point ⟶ Z) (hx : pointImage x ∈ E) :
    IsIso ((shriekPullback (prodVarietyMap x V).hom).map
      (((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.map
        ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N.obj))) := by
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E.compl (differentialOperatorSheaf Z.obj))) :=
    HasDerivedCategory.standard _
  obtain ⟨J, adj, _, -⟩ := exists_derived_restrictModules_adjunction E.compl
    (differentialOperatorSheaf Z.obj)
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections (Z := E) adj N.obj
  let D : Z.obj.left.Opens := E.compl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf Z.obj))) := by assumption
  have hz := isZero_shriekPullback_box_extension P x D (fun h => h hx) adj N.property
    (V := V) (B := B)
  let G := ((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory ⋙
    shriekPullback (prodVarietyMap x V).hom
  exact (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hΔ)).1 hz

/-- **The box of the sections with support on `E`** is the box at the points over `E`. -/
theorem isIso_holPull_map_box (E : Closeds Z.obj.left.toTopCat) (N : Hol.{w} Z)
    (x : point ⟶ prodVariety Z V) (hx : pointImage (x ≫ prodVarietyFst Z V) ∈ E) :
    IsIso ((P.holPull x).map (ObjectProperty.homMk
      (((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.map
        ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N.obj)) :
      (⟨_, holonomicComplexes_box hB
        (holonomicComplexes_derivedSupportedSections E N.property)⟩ : Hol.{w} (prodVariety Z V)) ⟶
        ⟨_, holonomicComplexes_box hB N.property⟩)) := by
  obtain ⟨g, hg⟩ := exists_comp_prodVarietyMap_eq x
  let a : (⟨_, holonomicComplexes_box hB
        (holonomicComplexes_derivedSupportedSections E N.property)⟩ : Hol.{w} (prodVariety Z V)) ⟶
      ⟨_, holonomicComplexes_box hB N.property⟩ :=
    ObjectProperty.homMk (((externalProduct Z.obj V.obj).flip.obj B).mapDerivedCategory.map
      ((derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj)).app N.obj))
  have : IsIso ((P.holPull (prodVarietyMap (x ≫ prodVarietyFst Z V) V)).map a) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ ((P.holPull _).map a) (holonomicComplexes _).ι
      (isIso_shriekPullback_map_box P E N (x ≫ prodVarietyFst Z V) hx) _
  obtain ⟨pc⟩ := P.nonempty_holPullComp g (prodVarietyMap (x ≫ prodVarietyFst Z V) V)
  rw [hg] at pc
  exact (NatIso.isIso_map_iff pc a).1 (inferInstanceAs
    (IsIso ((P.holPull g).map ((P.holPull _).map a))))

end LanglandsSatake

end
