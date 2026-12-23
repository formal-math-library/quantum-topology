/-
The cone over the zeros has no endomorphisms of negative degree.
-/
import Canon.Lemmas.FurtherNotions.VanishingExt.CoverCone
import Canon.Lemmas.FurtherNotions.VanishingExt.Monodromy

/-!
# Morphisms of negative degree and the variation

The difference of the monodromy and the identity gives a map, the variation, from the cone of the
constants in the nearby cycles of a function `f` back to the nearby cycles.  It is invertible on
stalks off the zeros of `f`.  So, over the zeros, the cone has no endomorphisms of negative degree
if the nearby cycles have none and have no morphisms of degree at most zero to the constants.

## Main definitions

* `FurtherNotions.VanishingExt.variation k f`: the variation.

## Main results

* `FurtherNotions.VanishingExt.hasNoHomBelow_coverCone`: endomorphisms of the cone, over the zeros.
* `FurtherNotions.VanishingExt.hasNoHomBelow_zeroCone`: the same for a function on a metrizable
  manifold.
-/

universe w w' u

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Pullback of constants as singular cochains -/

section Constants

open CategoryTheory Limits TopologicalSpace Opposite FurtherTheory.LagrangianFloer
  FarTopology.CochainSheaf

variable (k : Type) [CommRing k] {X Y : TopCat.{0}} (g : Y ⟶ X)

/-- Constants as cochains and pullback, on sheaves. -/
theorem unitSheafMap_comp_constantSheafHom :
    unitSheafMap k g ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).map (constantSheafHom k Y) =
      constantSheafHom k X ≫ cochainSheafMap k g 0 := by
  refine ObjectProperty.hom_ext _ (sheafify_hom_ext (Opens.grothendieckTopology X) _ _
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).obj (cochainSheaf k Y 0)).property ?_)
  have h (Z : TopCat.{0}) (W : Opens Z) (c : k) : (constantSheafHom k Z).hom.app (op W)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology Z)
        ((Functor.const _).obj (ModuleCat.of k k))).app (op W) c) =
          toSection k W (constantCochain k Z (op W) c) :=
    (ConcreteCategory.congr_hom (congrArg (fun a => a.app (op W))
      (CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology Z)
        (constantPresheafHom k Z))) c).symm
  refine NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun (c : k) => ?_))
  refine (congrArg ((constantSheafHom k Y).hom.app (op ((Opens.map g).obj V.unop)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_sheafifyLift
      (Opens.grothendieckTopology X) (constantPresheafMap k g ≫ Functor.whiskerLeft (Opens.map g).op
        (toSheafify _ (constantPresheaf k Y)))
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).obj
            (unitSheaf k Y)).property) V) c)).trans
            ((h Y _ c).trans ?_)
  exact ((congrArg ((cochainSheafMap k g 0).hom.app V) (h X V.unop c)).trans
    (cochainSheafMap_toSection (m := g) V.unop _)).symm

/-- **Constants as cochains and pullback.** -/
theorem augmentation_comp_cochainPullback :
    augmentation k X ≫ cochainPullback k g = constantsToCochains k g := by
  have h (Z : TopCat.{0}) : (augmentation k Z).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (unitSheaf k Z)).hom ≫
        constantSheafHom k Z := HomologicalComplex.mkHomFromSingle_f _ _
  refine HomologicalComplex.from_single_hom_ext ?_
  have h' : (constantsToCochains k g).f 0 =
      ((HomologicalComplex.single _ (.up ℤ) 0).map (unitSheafMap k g)).f 0 ≫
        ((HomologicalComplex.singleMapHomologicalComplex (TopCat.Sheaf.pushforward (ModuleCat.{0} k)
          g) (.up ℤ) 0).inv.app _).f 0 ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).map
            ((augmentation k Y).f 0) := Category.assoc _ _ _
  rw [h', HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self, h Y]
  simp only [Category.assoc]
  exact (congrArg (· ≫ (cochainPullback k g).f 0) (h X)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (unitSheafMap_comp_constantSheafHom k g).symm))

end Constants

/-! ### Morphisms to a direct image -/

section DirectImage

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal FurtherTheory.LagrangianFloer

variable {k : Type} [CommRing k] {X Y : TopCat.{0}}
variable [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} k)]

/-- **Morphisms from an object with stalks off the image vanish.** -/
theorem hom_directImage_eq_zero {g : Y ⟶ X} {D : Set X} (hg : ∀ y, g y ∉ D) (I : SheafComplex k Y)
    [I.IsKInjective] {M : SheafDerived k X} (hM : HasStalksIn D M)
    (φ : M ⟶ DerivedCategory.Q.obj ((directImageFunctor k g).obj I)) : φ = 0 := by
  let K := DerivedCategory.Q.objPreimage M
  let e : DerivedCategory.Q.obj K ≅ M := DerivedCategory.Q.objObjPreimageIso M
  have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
    g).isKInjective_mapHomologicalComplex_obj I
  rw [← cancel_epi e.hom, comp_zero]
  obtain ⟨ψ, hψ⟩ := DerivedCategory.Q_map_surjective_of_isKInjective K
    ((directImageFunctor k g).obj I) (e.hom ≫ φ)
  -- the inverse image of `K` is acyclic
  have hK : IsZero (DerivedCategory.Q.obj ((inverseImageFunctor k g).obj K)) :=
    ((isZero_iff_derivedStalk _).2 fun y => hM.derivedPullback g y (hg y)).of_iso
      (((TopCat.Sheaf.pullback (ModuleCat.{0} k) g).mapDerivedCategoryFactors.app K).symm ≪≫
        (derivedPullback k g).mapIso e)
  have h := CochainComplex.IsKInjective.homotopyZero
    (((imageAdjunction k g).homEquiv K I).symm ψ)
      ((DerivedCategory.isZero_Q_obj_iff_exactAt _).1 hK)
  rw [← hψ, ← ((imageAdjunction k g).homEquiv K I).apply_symm_apply ψ, Adjunction.homEquiv_unit]
  refine (DerivedCategory.Q.map_comp _ _).trans ((congrArg (_ ≫ ·)
    (DerivedCategory.Q_map_eq_of_homotopy _ ((TopCat.Sheaf.pushforward (ModuleCat.{0} k)
      g).mapHomotopy h))).trans ?_)
  rw [Functor.map_zero, Functor.map_zero, comp_zero]

end DirectImage

/-! ### Triangles with a map back -/

section Triangle

open CategoryTheory Limits Pretriangulated TopologicalSpace TopCat.Sheaf.Microlocal
  FurtherNotions.PerverseDescent

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- No morphisms from low to high degrees. -/
theorem hasNoHomBelow_of_isLE_of_isGE (M Y : SheafDerived R X) [M.IsLE 0] [Y.IsGE 0] :
    HasNoHomBelow 0 M Y := fun m hm φ => by
  have := DerivedCategory.TStructure.t.isGE_shift Y 0 m (-m)
  exact DerivedCategory.TStructure.t.zero φ 0 (-m)

variable {A G Φ : SheafDerived R X} {a : A ⟶ G} {b : G ⟶ Φ} {δ : Φ ⟶ A⟦(1 : ℤ)⟧}
  (hT : Triangle.mk a b δ ∈ distTriang _) (D : Closeds X) (v : Φ ⟶ G)
  (hv : ∀ x ∉ D, IsIso ((derivedStalk R x).map v))
  (hG : ∀ M : SheafDerived R X, HasStalksIn (D : Set X) M → ∀ φ : M ⟶ G, φ = 0)
include hT hv hG

/-- **Morphisms of negative degree to the closed cut of the third term.** -/
theorem hasNoHomBelow_derivedClosedCut {M : SheafDerived R X} (hM : HasStalksIn (D : Set X) M)
    (h₁ : HasNoHomBelow 0 M ((derivedClosedCut R D).obj G)) (h₂ : HasNoHomBelow 1 M A) :
    HasNoHomBelow 0 M ((derivedClosedCut R D).obj Φ) := by
  have hMG (i : ℤ) : HasNoHomBelow i M G := fun m _ φ => by
    refine (shiftFunctor _ (-m)).map_injective ?_
    rw [← cancel_mono ((shiftFunctorCompIsoId _ m (-m) (add_neg_cancel m)).hom.app G),
      Functor.map_zero, zero_comp]
    exact hG _ (hM.shift _) _
  have hMΦ : HasNoHomBelow 0 M Φ := HasNoHomBelow.obj₃ hT (hMG 0) h₂
  -- the fibre of `v` has its stalks in `D`
  obtain ⟨Z, f, g, hT'⟩ := distinguished_cocone_triangle₁ v
  have hZ : HasStalksIn (D : Set X) Z := fun x hx =>
    (Triangle.isZero₁_iff_isIso₂ _ ((derivedStalk R x).map_distinguished _ hT')).2 (hv x hx)
  let e := @asIso _ _ _ _ _ (isIso_derivedClosedCutMap D hZ)
  exact HasNoHomBelow.obj₂ ((derivedClosedCut R D).map_distinguished _ hT')
    ((HasNoHomBelow.obj₁ hT' hMΦ (hMG _)).of_iso_target e) h₁

/-- **The closed cut of the third term has no endomorphisms of negative degree**, over an open
subset. -/
theorem hasNoHomBelow_derivedCut_derivedClosedCut (W : Opens X) [A.IsLE 0] [A.IsGE 0] [G.IsGE 0]
    (h₁ : HasNoHomBelow 0 ((derivedCut R W).obj ((derivedClosedCut R D).obj G))
      ((derivedClosedCut R D).obj G))
    (h₂ : HasNoHomBelow 1 ((derivedCut R W).obj ((derivedClosedCut R D).obj G)) A) :
    HasNoHomBelow 0 ((derivedCut R W).obj ((derivedClosedCut R D).obj Φ))
      ((derivedClosedCut R D).obj Φ) := by
  let N := (derivedCut R W).obj ((derivedClosedCut R D).obj A)
  have := isLE_derivedClosedCut D A 0
  have := isGE_derivedClosedCut D G 0
  have : N.IsLE 0 := isLE_derivedCut W _ 0
  have hT' := (derivedCut R W).map_distinguished _ ((derivedClosedCut R D).map_distinguished _ hT)
  have hD : HasStalksIn (D : Set X) ((derivedCut R W).obj ((derivedClosedCut R D).obj Φ)) :=
    (hasStalksIn_inter_derivedCut (hasStalksIn_derivedClosedCut D Φ) W).mono fun _ h => h.1
  exact hasNoHomBelow_derivedClosedCut hT D v hv hG hD
    (HasNoHomBelow.source₃ hT' h₁ ((hasNoHomBelow_of_isLE_of_isGE N _).mono (by lia)))
    (HasNoHomBelow.source₃ hT' h₂ (hasNoHomBelow_of_isLE_of_isGE N A))

end Triangle

/-! ### The variation of the cone of cochains -/

section Variation

open CategoryTheory Limits Pretriangulated TopologicalSpace TopCat.Sheaf.Microlocal
  FurtherTheory.LagrangianFloer FarTopology.CochainSheaf FurtherNotions.PerverseDescent
open DerivedCategory (Q)

variable (k : Type) [CommRing k] {U : TopCat.{0}} (f : U → ℂ)

/-- The cone of the cochains of the base in those of the cover by logarithms. -/
abbrev cochainCone : SheafComplex k U :=
  CochainComplex.mappingCone (monodromyComplex k f).f

/-- The variation. -/
def variation : cochainCone k f ⟶ coverCochains k f :=
  CochainComplex.mappingCone.descShortComplex (monodromyComplex k f)

variable {k f}
variable [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} k)] [T2Space (expCover f)]
  (hX : ∀ V : Opens (expCover f), ParacompactSpace V) (hf : Continuous f)
include hX

include hf in
/-- **The variation is invertible on stalks off the zeros.** -/
theorem isIso_stalk_variation {u : U} (hu : f u ≠ 0) :
    IsIso ((derivedStalk k u).map (Q.map (variation k f))) := by
  have h := CochainComplex.mappingCone.quasiIso_descShortComplex
    (shortExact_stalk_monodromyComplex (k := k) hX hf hu)
  have h' : QuasiIso (((moduleStalk k u).mapHomologicalComplex (.up ℤ)).map
      (CochainComplex.mappingCone.descShortComplex (monodromyComplex k f))) := by
    let e := CochainComplex.mappingCone.mapHomologicalComplexIso (monodromyComplex k f).f
      (moduleStalk k u)
    have he : QuasiIso e.hom := inferInstance
    rw [← CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex]
    exact quasiIso_comp (hφ := he) (hφ' := h)
  exact (NatIso.isIso_map_iff (moduleStalk k u).mapDerivedCategoryFactors (variation k f)).2
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 h')

/-- The cochains of the cover receive no morphisms from objects with stalks in the zeros. -/
theorem hom_coverCochains_eq_zero {M : SheafDerived k U}
    (hM : HasStalksIn (f ⁻¹' {0}) M) (φ : M ⟶ Q.obj (coverCochains k f)) : φ = 0 := by
  have : (cochainComplex k (expCover f)).IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => isZero_cochainComplex_X k _ hi
  have := quasiIso_directImage_toResolution (expProjection f) 0
    (isFlasque_cochainComplex_X (k := k) hX)
  have : CochainComplex.IsKInjective ((resolution k _).obj (cochainComplex k (expCover f))) :=
    (resolution_spec k _).2.2.1
  rw [← cancel_mono (Q.map ((directImageFunctor k (expProjection f)).map ((toResolution k _).app
    (cochainComplex k (expCover f))))), zero_comp]
  exact hom_directImage_eq_zero (g := expProjection f)
    (fun (y : expCover f) hy => Complex.exp_ne_zero _ (y.2.trans hy)) _ hM _

variable [T2Space U] (hU : ∀ V : Opens U, ParacompactSpace V)
  (hc : ∀ (x : U) (V : Opens U), x ∈ V → ∃ W : Opens U, W ≤ V ∧ x ∈ W ∧ ContractibleSpace W)
include hU hc

/-- **The cone of cochains over the zeros has no endomorphisms of negative degree**, if the
cochains of the cover have none and have no morphisms of degree at most zero to the constants. -/
theorem hasNoHomBelow_cochainCone (W : Opens U)
    (h₁ : HasNoHomBelow 0 ((derivedCut k W).obj ((derivedClosedCut k (zeroSet hf)).obj
      (Q.obj (coverCochains k f)))) ((derivedClosedCut k (zeroSet hf)).obj
        (Q.obj (coverCochains k f))))
    (h₂ : HasNoHomBelow 1 ((derivedCut k W).obj ((derivedClosedCut k (zeroSet hf)).obj
      (Q.obj (coverCochains k f)))) (Q.obj (cochainComplex k U))) :
    HasNoHomBelow 0 ((derivedCut k W).obj ((derivedClosedCut k (zeroSet hf)).obj
      (Q.obj (cochainCone k f)))) ((derivedClosedCut k (zeroSet hf)).obj
        (Q.obj (cochainCone k f))) := by
  have h (Z : TopCat.{0}) : (cochainComplex k Z).IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => isZero_cochainComplex_X k _ hi
  have := quasiIso_augmentation (k := k) hU hc
  have : (Q.obj (cochainComplex k U)).IsLE 0 :=
    DerivedCategory.TStructure.t.isLE_of_iso (asIso (Q.map (augmentation k U))) 0
  have : (coverCochains k f).IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) (expProjection f)).map_isZero
      (isZero_cochainComplex_X k _ hi)
  exact hasNoHomBelow_derivedCut_derivedClosedCut (A := Q.obj (cochainComplex k U))
    (G := Q.obj (coverCochains k f))
    (DerivedCategory.mappingCone_triangle_distinguished (monodromyComplex k f).f) (zeroSet hf)
    (Q.map (variation k f)) (fun x hx => isIso_stalk_variation hX hf hx)
    (fun M hM φ => hom_coverCochains_eq_zero hX hM φ) W h₁ h₂

end Variation

/-! ### The cone of the constants in the nearby cycles -/

section Cone

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal FurtherTheory.LagrangianFloer
  FarTopology.CochainSheaf FurtherNotions.PerverseDescent
open DerivedCategory (Q)

variable {k : Type} [CommRing k] {U : TopCat.{0}} {f : U → ℂ}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

section Resolution

variable {L : SheafComplex k U} (R : CycleResolution k f L)

/-- The derived direct image by a resolution. -/
def coverImageIso : Q.obj R.T ≅ Q.obj ((coverDirectImage k f).obj L) :=
  have := quasiIso_toDirect R
  asIso (Q.map R.toDirect) ≪≫ (asIso (Q.map (coverDirectImageMap R))).symm

/-- A map of cones given by quasi-isomorphisms is invertible in the derived category. -/
def coneIso {K L K' L' : SheafComplex k U} {φ : K ⟶ L} {φ' : K' ⟶ L'} (a : K ⟶ K') (b : L ⟶ L')
    (h : φ ≫ b = a ≫ φ') (ha : QuasiIso a) (hb : QuasiIso b) :
    Q.obj (CochainComplex.mappingCone φ) ≅ Q.obj (CochainComplex.mappingCone φ') :=
  have := CochainComplex.mappingCone.quasiIso_map a b h
  asIso (Q.map (CochainComplex.mappingCone.map φ φ' a b h))

/-- The cone by a resolution. -/
def coverConeIso : Q.obj (CochainComplex.mappingCone R.β) ≅
    Q.obj (CochainComplex.mappingCone ((toCoverDirectImage k f).app L)) :=
  coneIso (𝟙 _) R.toDirect (Category.id_comp _).symm inferInstance R.quasiIso_γ ≪≫
    (coneIso R.ε (coverDirectImageMap R) R.toCoverDirectImage_comp R.quasiIso_ε
      inferInstance).symm

end Resolution

variable [HasDerivedCategory.{w'} (ModuleCat.{0} k)]
  [T2Space (expCover f)] (hX : ∀ V : Opens (expCover f), ParacompactSpace V)
  (hc : ∀ (y : expCover f) (V : Opens (expCover f)), y ∈ V →
    ∃ W : Opens (expCover f), W ≤ V ∧ y ∈ W ∧ ContractibleSpace W)
  [T2Space U] (hU : ∀ V : Opens U, ParacompactSpace V)
  (hcU : ∀ (x : U) (V : Opens U), x ∈ V → ∃ W : Opens U, W ≤ V ∧ x ∈ W ∧ ContractibleSpace W)
include hX hc hU hcU

/-- **The cone over the zeros has no endomorphisms of negative degree**, if the derived direct image
has none and has no morphisms of degree at most zero to the constants. -/
theorem hasNoHomBelow_coverCone (hf : Continuous f) (W : Opens U)
    (h₁ : HasNoHomBelow 0 ((derivedCut k W).obj ((derivedClosedCut k (zeroSet hf)).obj
      (Q.obj (coverImage k f)))) ((derivedClosedCut k (zeroSet hf)).obj (Q.obj (coverImage k f))))
    (h₂ : HasNoHomBelow 1 ((derivedCut k W).obj ((derivedClosedCut k (zeroSet hf)).obj
      (Q.obj (coverImage k f)))) (Q.obj (unitComplex k U))) :
    HasNoHomBelow 0 ((derivedCut k W).obj ((derivedClosedCut k (zeroSet hf)).obj
        (Q.obj (coverCone k f))))
      ((derivedClosedCut k (zeroSet hf)).obj (Q.obj (coverCone k f))) := by
  let R := constantCycles k f hX hc
  let F := derivedClosedCut k (zeroSet hf)
  have := quasiIso_augmentation (k := k) hU hcU
  let a : Q.obj (unitComplex k U) ≅ Q.obj (cochainComplex k U) := asIso (Q.map (augmentation k U))
  let e : Q.obj (coverCochains k f) ≅ Q.obj (coverImage k f) := coverImageIso R
  let e' : Q.obj (cochainCone k f) ≅ Q.obj (coverCone k f) :=
    (coneIso (augmentation k U) (𝟙 _) ((Category.comp_id _).trans
      (augmentation_comp_cochainPullback k (expProjection f)).symm) this inferInstance).symm ≪≫
        coverConeIso R
  exact ((hasNoHomBelow_cochainCone hX hf hU hcU W
    ((h₁.of_iso_source ((derivedCut k W).mapIso (F.mapIso e.symm))).of_iso_target
      (F.mapIso e.symm))
    ((h₂.of_iso_source ((derivedCut k W).mapIso (F.mapIso e.symm))).of_iso_target a)).of_iso_source
      ((derivedCut k W).mapIso (F.mapIso e'))).of_iso_target (F.mapIso e')

end Cone

/-! ### Functions on manifolds -/

section Manifold

open CategoryTheory TopologicalSpace Topology TopCat.Sheaf.Microlocal FurtherTheory.LagrangianFloer
  FarTopology.CochainSheaf FurtherNotions.PerverseDescent
open DerivedCategory (Q)

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k] {U : TopCat.{0}} {f : U → ℂ} [MetrizableSpace U]
  (hf : Continuous f) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U E, x ∈ e.source) {W : Opens U}
include hU

/-- **Endomorphisms of negative degree of the cone over the zeros.** -/
theorem hasNoHomBelow_zeroCone
    (h₁ : HasNoHomBelow 0 ((derivedCut k W).obj ((derivedClosedCut k (zeroSet hf)).obj
      (Q.obj (coverImage k f)))) ((derivedClosedCut k (zeroSet hf)).obj (Q.obj (coverImage k f))))
    (h₂ : HasNoHomBelow 1 ((derivedCut k W).obj ((derivedClosedCut k (zeroSet hf)).obj
      (Q.obj (coverImage k f)))) (Q.obj (unitComplex k U))) :
    HasNoHomBelow 0 ((derivedCut k W).obj (zeroCone k hf)) (zeroCone k hf) := by
  have : MetrizableSpace (expCover f) := IsEmbedding.subtypeVal.metrizableSpace (Y := U × ℂ)
  exact hasNoHomBelow_coverCone paracompactSpace_opens
    (exists_contractible_opens_le (exists_chart_expCover hf hU)) paracompactSpace_opens
      (exists_contractible_opens_le hU) hf W h₁ h₂

end Manifold

end FurtherNotions.VanishingExt

end
