import Canon.Lemmas.LanglandsSatake.Convolution.PartsFamilies
import Canon.Lemmas.LanglandsSatake.DerivedCategory.KInjectiveMateResolution

/-!
# Images of universal families of classes

Let `F ⊣ G` and `F' ⊣ G'` be adjunctions, `a`, `b` exact functors and `θ : a ⋙ F' ⟶ F ⋙ b`.
A family `z` of classes from `F V` to parts `N k` of degrees `j k` has the image `θ · b z`, a
family from `F' (a V)` to the parts `b (N k)`. Where the derived mate of `θ` is invertible at the
shifts of the parts, the image of a universal family is universal, and the right derived functor
of the sum of the new parts is the image under `a` of that of the old ones, so it keeps the
bounds and its cohomology is the image of the old cohomology.

## Main results

* `LanglandsSatake.derivedSquare_app_single`: the derived square at an object in degree zero.
* `LanglandsSatake.gradedPre_gradedMap_mem_partsClasses`
* `LanglandsSatake.isIso_homology_homEquiv_productFamily`: images of universal families.
* `LanglandsSatake.mapDerivedPartsIso`: the right derived functor of the sum of the image parts.
-/

noncomputable section

universe e e' w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits DerivedCategory

namespace LanglandsSatake

section Square

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasDerivedCategory.{w₃} A']
  {B' : Type u₄} [Category.{v₄} B'] [Abelian B'] [HasDerivedCategory.{w₄} B']
  {F : A ⥤ B} [F.Additive] {F' : A' ⥤ B'} [F'.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : B ⥤ B'} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ F' ⟶ F ⋙ b)

/-- A map between composites of additive functors, on complexes. -/
def complexSquare (K : CochainComplex A ℤ) :
    (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((a.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      (b.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) where
  f i := θ.app (K.X i)
  comm' i j _ := (θ.naturality (K.d i j)).symm

omit [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} A']
  [HasDerivedCategory.{w₄} B'] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F'] [PreservesFiniteLimits a]
  [PreservesFiniteColimits a] [PreservesFiniteLimits b] [PreservesFiniteColimits b] in
/-- On the class of a complex the square of homotopy categories is the class of the square of
complexes. -/
theorem homotopySquare_app_quotient (K : CochainComplex A ℤ) :
    (homotopySquare θ).app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) =
      (HomotopyCategory.quotient B' (ComplexShape.up ℤ)).map (complexSquare θ K) := by
  let L := (Functor.mapHomologicalComplexCompIso (Iso.refl (a ⋙ F')) (ComplexShape.up ℤ)).hom.app K
  let M := (NatTrans.mapHomologicalComplex θ (ComplexShape.up ℤ)).app K
  let R := (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ b)) (ComplexShape.up ℤ)).inv.app K
  change (HomotopyCategory.quotient B' (ComplexShape.up ℤ)).map L ≫
      (HomotopyCategory.quotient B' (ComplexShape.up ℤ)).map M ≫
        (HomotopyCategory.quotient B' (ComplexShape.up ℤ)).map R = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ ?_
  ext i
  simp [L, M, R, complexSquare, Functor.mapHomologicalComplexCompIso]
  erw [Category.id_comp, Category.comp_id]

omit [HasDerivedCategory.{w₃} A'] [HasDerivedCategory.{w₄} B'] in
/-- The factorisations through the homotopy category and through complexes agree. -/
theorem mapDerivedCategoryFactorsh_hom_app_comp (K : CochainComplex A ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) ≫
        (quotientCompQhIso B).hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      F.mapDerivedCategory.map ((quotientCompQhIso A).hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app K := by
  have h : (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := rfl
  rw [F.mapDerivedCategoryFactorsh_hom_app, h]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  refine (congrArg (fun t => (_ ≫ t) ≫ _) ((Qh (C := B)).map_id _)).trans ?_
  exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Iso.inv_hom_id_app _ _)

/-- The derived square at a complex. -/
theorem derivedSquare_app_Q (K : CochainComplex A ℤ) :
    (derivedSquare θ).app (Q.obj K) ≫
        b.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
          b.mapDerivedCategoryFactors.hom.app _ =
      F'.mapDerivedCategory.map (a.mapDerivedCategoryFactors.hom.app K) ≫
        F'.mapDerivedCategoryFactors.hom.app _ ≫ Q.map (complexSquare θ K) := by
  let e := (quotientCompQhIso A).app K
  rw [← cancel_epi ((a.mapDerivedCategory ⋙ F'.mapDerivedCategory).map e.hom),
    (derivedSquare θ).naturality_assoc]
  change (derivedSquare θ).app (Qh.obj ((HomotopyCategory.quotient A _).obj K)) ≫ _ = _
  rw [derivedSquare_app, homotopySquare_app_quotient]
  have hF := mapDerivedCategoryFactorsh_hom_app_comp (F := F) K
  have ha := mapDerivedCategoryFactorsh_hom_app_comp (F := a) K
  have hb := mapDerivedCategoryFactorsh_hom_app_comp (F := b)
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  have hF' := mapDerivedCategoryFactorsh_hom_app_comp (F := F')
    ((a.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  dsimp [e]
  have k₁ : b.mapDerivedCategory.map (F.mapDerivedCategoryFactorsh.inv.app
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) ≫
      b.mapDerivedCategory.map (F.mapDerivedCategory.map ((quotientCompQhIso A).hom.app K)) ≫
        b.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) =
      b.mapDerivedCategory.map ((quotientCompQhIso B).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ?_
    erw [← hF]
    exact Iso.inv_hom_id_app_assoc _ _ _
  simp only [Category.assoc]
  erw [reassoc_of% k₁, ← hb, Iso.inv_hom_id_app_assoc,
    (quotientCompQhIso B').hom.naturality (complexSquare θ K)]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hF').trans (Category.assoc _ _ _)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((F'.mapDerivedCategory.map_comp _ _).symm.trans ((congrArg F'.mapDerivedCategory.map ha).trans
      (F'.mapDerivedCategory.map_comp _ _))))).trans (Category.assoc _ _ _)

omit [HasDerivedCategory.{w₃} A'] [HasDerivedCategory.{w₄} B'] in
/-- The comparison at an object in degree zero through complexes. -/
theorem mapDerivedCategorySingleFunctor_hom_app (V : A) :
    (F.mapDerivedCategorySingleFunctor 0).hom.app V =
      F.mapDerivedCategoryFactors.hom.app
          ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj V) ≫
        Q.map ((F.mapCochainComplexSingleFunctor 0).hom.app V) :=
  (Iso.hom_inv_id_app_assoc F.mapDerivedCategoryFactors _ _).symm.trans
    (congrArg (_ ≫ ·) (F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app V))

/-- The derived square at a complex followed by maps of complexes. -/
theorem derivedSquare_app_Q_comp {K : CochainComplex A ℤ} {L : CochainComplex B ℤ}
    {L' : CochainComplex A' ℤ} {M M' : CochainComplex B' ℤ}
    {sF : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ L}
    {sb : (b.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶ M}
    {sa : (a.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ L'}
    {sF' : (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj L' ⟶ M'} {t : M' ⟶ M}
    (h : complexSquare θ K ≫ (b.mapHomologicalComplex _).map sF ≫ sb =
      (F'.mapHomologicalComplex _).map sa ≫ sF' ≫ t) :
    (derivedSquare θ).app (Q.obj K) ≫
        b.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K ≫ Q.map sF) ≫
          b.mapDerivedCategoryFactors.hom.app L ≫ Q.map sb =
      F'.mapDerivedCategory.map (a.mapDerivedCategoryFactors.hom.app K ≫ Q.map sa) ≫
        (F'.mapDerivedCategoryFactors.hom.app L' ≫ Q.map sF') ≫ Q.map t := by
  simp only [Functor.map_comp, Category.assoc]
  erw [b.mapDerivedCategoryFactors_hom_naturality_assoc,
    F'.mapDerivedCategoryFactors_hom_naturality_assoc]
  rw [← Q.map_comp]
  erw [reassoc_of% (derivedSquare_app_Q θ K)]
  rw [← Q.map_comp, h]
  simp only [Functor.map_comp]

/-- **The derived square at an object in degree zero** is `θ` at that object. -/
theorem derivedSquare_app_single (V : A) :
    (derivedSquare θ).app ((singleFunctor A 0).obj V) ≫
        b.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).hom.app V) ≫
          (b.mapDerivedCategorySingleFunctor 0).hom.app (F.obj V) =
      F'.mapDerivedCategory.map ((a.mapDerivedCategorySingleFunctor 0).hom.app V) ≫
        (F'.mapDerivedCategorySingleFunctor 0).hom.app (a.obj V) ≫
          (singleFunctor B' 0).map (θ.app V) := by
  let S := (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj V
  have hsingle : ∀ {X : A} (x : X ⟶ V) {Y : B} (p : Y ≅ F.obj V) {Y' : A'} (p' : Y' ≅ a.obj V)
      {Z : B'} (q : Z ≅ b.obj (F.obj V)) {Z' : B'} (q' : Z' ≅ F'.obj (a.obj V)),
      θ.app X ≫ b.map (F.map x ≫ p.inv) ≫ b.map p.hom ≫ q.inv =
        F'.map (a.map x ≫ p'.inv) ≫ (F'.map p'.hom ≫ q'.inv) ≫ q'.hom ≫ θ.app V ≫ q.inv := by
    intro X x Y p Y' p' Z q Z' q'
    simp [← Functor.map_comp_assoc]
    exact (θ.naturality x).symm
  have hc : complexSquare θ S ≫
      (b.mapHomologicalComplex _).map ((F.mapCochainComplexSingleFunctor 0).hom.app V) ≫
        (b.mapCochainComplexSingleFunctor 0).hom.app (F.obj V) =
      (F'.mapHomologicalComplex _).map ((a.mapCochainComplexSingleFunctor 0).hom.app V) ≫
        (F'.mapCochainComplexSingleFunctor 0).hom.app (a.obj V) ≫
          (CochainComplex.singleFunctor B' 0).map (θ.app V) := by
    refine HomologicalComplex.to_single_hom_ext ?_
    simp [S, complexSquare, Functor.mapCochainComplexSingleFunctor,
      CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    simp only [HomologicalComplex.single_map_f_self]
    exact hsingle _ _ _ _ _
  rw [mapDerivedCategorySingleFunctor_hom_app, mapDerivedCategorySingleFunctor_hom_app,
    mapDerivedCategorySingleFunctor_hom_app, mapDerivedCategorySingleFunctor_hom_app]
  exact derivedSquare_app_Q_comp θ hc

end Square

section Image

/-- Renaming the degree of a shifted map commutes with functors and composition. -/
theorem comp_mk₀_id_map {D E : Type*} [Category D] [Category E] [HasShift D ℤ] [HasShift E ℤ]
    {G : D ⥤ E} [G.CommShift ℤ] {X Y : D} {W X' Y' : E} {m p : ℤ} (w : W ⟶ X') (u : X' ⟶ G.obj X)
    (f : ShiftedHom X Y m) (t : G.obj Y ⟶ Y') (hp : 0 + m = p) :
    ShiftedHom.comp (w ≫ u ≫ f.map G ≫ t⟦m⟧' : ShiftedHom W Y' m) (ShiftedHom.mk₀ 0 rfl (𝟙 Y'))
        hp =
      w ≫ u ≫ (f.comp (ShiftedHom.mk₀ 0 rfl (𝟙 Y)) hp).map G ≫ t⟦p⟧' := by
  obtain rfl : m = p := by omega
  simp only [ShiftedHom.comp_mk₀_id]

variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{e} B] [HasDerivedCategory.{w₂} B]
  {B' : Type u₄} [Category.{v₄} B'] [Abelian B'] [HasExt.{e'} B'] [HasDerivedCategory.{w₄} B']
  (b : B ⥤ B') [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  {κ : Type} {N : κ → B} {bN : Bicone N} (j : κ → ℤ) {P : B} {P' : B'} (g : P' ⟶ b.obj P)
  {z : ∀ n, Abelian.Ext P bN.pt n}

omit [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₄} B'] in
/-- The image of a family with the degrees of the parts has those degrees. -/
theorem gradedPre_gradedMap_mem_partsClasses (hz : z ∈ partsClasses bN j P) :
    gradedPre g (gradedMap b z) ∈ partsClasses (b.mapBicone bN) j P' := by
  intro n k hk
  have h := congrArg (Abelian.Ext.mapExactFunctor b) (hz n k hk)
  simp only [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mapExactFunctor_zero] at h
  change ((Abelian.Ext.mk₀ g).comp ((z n).mapExactFunctor b) (zero_add n)).comp
    (Abelian.Ext.mk₀ (b.map (bN.π k))) (add_zero n) = 0
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, h, Abelian.Ext.comp_zero]

/-- The components of the image of a family. -/
theorem familyPart_gradedPre_gradedMap (k : κ) :
    familyPart (b.mapBicone bN) j (gradedPre g (gradedMap b z)) k =
      (singleFunctor B' 0).map g ≫ (b.mapDerivedCategorySingleFunctor 0).inv.app P ≫
        (familyPart bN j z k).map b.mapDerivedCategory ≫
          ((b.mapDerivedCategorySingleFunctor 0).hom.app (N k))⟦j k⟧' := by
  by_cases hk : 0 ≤ j k
  · have hn : j k = ((j k).toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
    have h : ((Abelian.Ext.mk₀ g).comp ((z (j k).toNat).mapExactFunctor b) (zero_add _)).comp
        (Abelian.Ext.mk₀ (b.map (bN.π k))) (add_zero _) =
        (Abelian.Ext.mk₀ g).comp (((z (j k).toNat).comp (Abelian.Ext.mk₀ (bN.π k))
          (add_zero _)).mapExactFunctor b) (zero_add _) := by
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mapExactFunctor_comp,
        Abelian.Ext.mapExactFunctor_mk₀]
    rw [familyPart_eq_of_eq _ _ hn, familyPart_eq_of_eq _ _ hn]
    refine (congrArg (fun x : Abelian.Ext P' (b.obj (N k)) (j k).toNat => x.hom.comp
      (ShiftedHom.mk₀ 0 rfl (𝟙 _)) (by omega : (0 : ℤ) + ((j k).toNat : ℤ) = j k)) h).trans ?_
    simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mapExactFunctor_hom,
      ShiftedHom.mk₀_comp]
    exact comp_mk₀_id_map (G := b.mapDerivedCategory) _ _ _ _ _
  · rw [familyPart, familyPart, dif_neg hk, dif_neg hk]
    simp

end Image

section Mate

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasDerivedCategory.{w₃} A']
  {B' : Type u₄} [Category.{v₄} B'] [Abelian B'] [HasDerivedCategory.{w₄} B']
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
  {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F'.Additive] [G'.Additive]
  (adj : F ⊣ G) (adj' : F' ⊣ G')
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint]
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : B ⥤ B'} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ F' ⟶ F ⋙ b)
  {κ : Type} [Fintype κ] (N : κ → B) (j : κ → ℤ)
  [HasBiproduct fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧]
  [HasBiproduct fun k => ((singleFunctor B' 0).obj (b.obj (N k)))⟦j k⟧]

variable (b) in
/-- An exact functor carries a sum of shifted parts to the sum of the shifted images. -/
def mapShiftedPartsIso :
    b.mapDerivedCategory.obj (⨁ fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧) ≅
      ⨁ fun k => ((singleFunctor B' 0).obj (b.obj (N k)))⟦j k⟧ :=
  haveI := preservesBiproduct_of_preservesProduct b.mapDerivedCategory
    (f := fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧)
  b.mapDerivedCategory.mapBiproduct _ ≪≫ biproduct.mapIso fun k =>
    (b.mapDerivedCategory.commShiftIso (j k)).app _ ≪≫
      (shiftFunctor _ (j k)).mapIso ((b.mapDerivedCategorySingleFunctor 0).app (N k))

omit [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint] in
theorem mapShiftedPartsIso_hom_π (k : κ) :
    (mapShiftedPartsIso b N j).hom ≫ biproduct.π _ k =
      b.mapDerivedCategory.map (biproduct.π _ k) ≫
        (b.mapDerivedCategory.commShiftIso (j k)).hom.app _ ≫
          ((b.mapDerivedCategorySingleFunctor 0).hom.app (N k))⟦j k⟧' := by
  simp only [mapShiftedPartsIso, Iso.trans_hom, Category.assoc, Functor.mapBiproduct_hom,
    biproduct.mapIso_hom, biproduct.map_π]
  erw [biproduct.lift_π_assoc]
  rfl

omit [HasBiproduct fun k => ((singleFunctor B' 0).obj (b.obj (N k)))⟦j k⟧] in
/-- The derived mate is invertible at a sum of objects where it is invertible. -/
theorem isIso_derivedMate_app_biproduct
    (hθ : ∀ k, IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj (N k))⟦j k⟧))) :
    IsIso ((derivedMate adj adj' θ).app (⨁ fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧)) := by
  have : (kInjectiveDerived G).Additive := adj.mapDerivedCategory.right_adjoint_additive
  have : (kInjectiveDerived G').Additive := adj'.mapDerivedCategory.right_adjoint_additive
  let f := fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧
  let H₁ := kInjectiveDerived G ⋙ a.mapDerivedCategory
  let H₂ := b.mapDerivedCategory ⋙ kInjectiveDerived G'
  have := preservesBiproduct_of_preservesProduct H₁ (f := f)
  have := preservesBiproduct_of_preservesProduct H₂ (f := f)
  let μ : H₁ ⟶ H₂ := derivedMate adj adj' θ
  have : ∀ k, IsIso (μ.app (f k)) := hθ
  have h : μ.app (⨁ f) = (H₁.mapBiproduct f).hom ≫ biproduct.map (fun k => μ.app (f k)) ≫
      (H₂.mapBiproduct f).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    refine biproduct.hom_ext _ _ fun k => ?_
    simp only [Category.assoc, Functor.mapBiproduct_hom]
    erw [biproduct.lift_π, biproduct.map_π, biproduct.lift_π_assoc]
    exact (μ.naturality (biproduct.π f k)).symm
  change IsIso (μ.app (⨁ f))
  rw [h]
  have hi : IsIso (biproduct.map fun k => μ.app (f k)) :=
    (biproduct.mapIso fun k => asIso (μ.app (f k))).isIso_hom
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' hi (Iso.isIso_inv _))

/-- **The right derived functor of the sum of the image parts** is the image of that of the sum of
the parts. -/
def mapDerivedPartsIso
    (hθ : ∀ k, IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj (N k))⟦j k⟧))) :
    (kInjectiveDerived G').obj (⨁ fun k => ((singleFunctor B' 0).obj (b.obj (N k)))⟦j k⟧) ≅
      a.mapDerivedCategory.obj
        ((kInjectiveDerived G).obj (⨁ fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧)) :=
  haveI := isIso_derivedMate_app_biproduct adj adj' θ N j hθ
  ((kInjectiveDerived G').mapIso (mapShiftedPartsIso b N j)).symm ≪≫
    (asIso ((derivedMate adj adj' θ).app _)).symm

/-- The cohomology of the right derived functor of the sum of the image parts is the image of
that of the sum of the parts. -/
def homologyMapDerivedPartsIso
    (hθ : ∀ k, IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj (N k))⟦j k⟧)))
    (q : ℤ) :
    (homologyFunctor A' q).obj ((kInjectiveDerived G').obj
        (⨁ fun k => ((singleFunctor B' 0).obj (b.obj (N k)))⟦j k⟧)) ≅
      a.obj ((homologyFunctor A q).obj ((kInjectiveDerived G).obj
        (⨁ fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧))) :=
  (homologyFunctor A' q).mapIso (mapDerivedPartsIso adj adj' θ N j hθ) ≪≫
    (a.mapDerivedHomologyIso q).app _

/-- The bound below passes to the image parts. -/
theorem isGE_kInjectiveDerived_parts
    (hθ : ∀ k, IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj (N k))⟦j k⟧))) (n : ℤ)
    [((kInjectiveDerived G).obj (⨁ fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧)).IsGE n] :
    ((kInjectiveDerived G').obj
      (⨁ fun k => ((singleFunctor B' 0).obj (b.obj (N k)))⟦j k⟧)).IsGE n :=
  (isGE_iff _ n).2 fun i hi =>
    (a.map_isZero (isZero_of_isGE _ n i hi)).of_iso (homologyMapDerivedPartsIso adj adj' θ N j hθ i)

/-- The bound above passes to the image parts. -/
theorem isLE_kInjectiveDerived_parts
    (hθ : ∀ k, IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj (N k))⟦j k⟧))) (n : ℤ)
    [((kInjectiveDerived G).obj (⨁ fun k => ((singleFunctor B 0).obj (N k))⟦j k⟧)).IsLE n] :
    ((kInjectiveDerived G').obj
      (⨁ fun k => ((singleFunctor B' 0).obj (b.obj (N k)))⟦j k⟧)).IsLE n :=
  (isLE_iff _ n).2 fun i hi =>
    (a.map_isZero (isZero_of_isLE _ n i hi)).of_iso (homologyMapDerivedPartsIso adj adj' θ N j hθ i)

variable {N} [HasExt.{e} B] [HasExt.{e'} B'] {bN : Bicone N} {V : A}
  (z : ∀ n, Abelian.Ext (F.obj V) bN.pt n)

/-- **Images of universal families are universal.** If the adjunct of the components of `z` is
invertible on cohomology in degree zero and the derived mate is invertible at the shifted parts,
the same holds of `θ · b z`. -/
theorem isIso_homology_homEquiv_productFamily
    (hθ : ∀ k, IsIso ((derivedMate adj adj' θ).app (((singleFunctor B 0).obj (N k))⟦j k⟧)))
    (hz : IsIso ((homologyFunctor A 0).map (adj.mapDerivedCategory.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app V ≫
        biproduct.lift (fun k => familyPart bN j z k))))) :
    IsIso ((homologyFunctor A' 0).map (adj'.mapDerivedCategory.homEquiv _ _
      ((F'.mapDerivedCategorySingleFunctor 0).hom.app (a.obj V) ≫
        biproduct.lift (fun k =>
          familyPart (b.mapBicone bN) j (gradedPre (θ.app V) (gradedMap b z)) k)))) := by
  have := isIso_derivedMate_app_biproduct adj adj' θ N j hθ
  let ψ := (F.mapDerivedCategorySingleFunctor 0).hom.app V ≫
    biproduct.lift (fun k => familyPart bN j z k)
  have : IsIso ((homologyFunctor A 0).map (adj.mapDerivedCategory.homEquiv _ _ ψ)) := hz
  have key : (F'.mapDerivedCategorySingleFunctor 0).hom.app (a.obj V) ≫
        biproduct.lift (fun k =>
          familyPart (b.mapBicone bN) j (gradedPre (θ.app V) (gradedMap b z)) k) =
      F'.mapDerivedCategory.map ((a.mapDerivedCategorySingleFunctor 0).inv.app V) ≫
        ((derivedSquare θ).app _ ≫ b.mapDerivedCategory.map ψ) ≫
          (mapShiftedPartsIso b N j).hom := by
    refine biproduct.hom_ext _ _ fun k => ?_
    have hs := derivedSquare_app_single θ V
    simp only [ψ, Category.assoc, biproduct.lift_π, familyPart_gradedPre_gradedMap,
      ShiftedHom.map]
    simp only [Functor.map_comp, Category.assoc]
    erw [mapShiftedPartsIso_hom_π, ← b.mapDerivedCategory.map_comp_assoc (biproduct.lift _),
      biproduct.lift_π]
    rw [← cancel_epi (F'.mapDerivedCategory.map ((a.mapDerivedCategorySingleFunctor 0).hom.app V)),
      ← F'.mapDerivedCategory.map_comp_assoc, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, ← reassoc_of% hs,
      Iso.hom_inv_id_app_assoc]
  have := isIso_homologyFunctor_map_homEquiv_derivedSquare_comp adj adj' θ ψ 0
  erw [key, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [Functor.map_comp]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)

end Mate

end LanglandsSatake

end
