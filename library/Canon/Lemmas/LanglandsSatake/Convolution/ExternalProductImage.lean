import Canon.Lemmas.LanglandsSatake.Convolution.ComparisonNaturality
import Canon.Lemmas.LanglandsSatake.Convolution.ImageCohomology
import Canon.Lemmas.LanglandsSatake.Convolution.ThreefoldUniversal
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalComparison

/-!
# The direct image of a product with a fixed factor

For a smooth map `g : X ⟶ Y` of smooth schemes and quasicoherent D-modules `C` on `Z` and `K` on `X`
the direct image of `C ⊠ K` along `1 × g` is in the degrees of that of `K` along `g`.  In the lowest
degree it is `C ⊠ g_* K`, naturally in `C` and `K`: both have the universal classes that are graded
by codimension.

## Main results

* `LanglandsSatake.exists_comparisons_right`: the comparisons `(1 × g)^* (C ⊠ N) ⟶ C ⊠ g^* N`,
  natural in both factors.
* `LanglandsSatake.hasModuleImage_id_map`: the direct image of a product is a module.
* `LanglandsSatake.nonempty_externalProduct_lowest_image_iso`: its lowest cohomology.
* `LanglandsSatake.nonempty_externalProduct_imageCohomology_iso`: the direct image, if a module.
-/

noncomputable section

universe e u

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedGeometry DerivedCategory
  ClassicalLanglands

namespace LanglandsSatake

section Comparison

attribute [local instance] smooth_prod

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]

/-- The comparison `(1 × g)^* (C ⊠ N) ⟶ C ⊠ g^* N` is natural in `C`. -/
theorem IsPairingPullback.natural_fixed {g : X ⟶ Y}
    {C C' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (c : C ⟶ C')
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {θ : (modulePullback (prod.map (𝟙 Z) g)).obj (((externalProduct Z Y).obj C).obj N) ⟶
      ((externalProduct Z X).obj C).obj ((modulePullback g).obj N)}
    (hθ : IsPairingPullback (a := 𝟙 Z) (b := g) (prod.map (𝟙 Z) g) (externalPairing Z Y C N)
      (externalPairing Z X C (transferPullback g N)) (fun _ => AddMonoidHom.id _)
      (fun _ => transferUnitOn g N le_rfl) θ)
    {θ' : (modulePullback (prod.map (𝟙 Z) g)).obj (((externalProduct Z Y).obj C').obj N) ⟶
      ((externalProduct Z X).obj C').obj ((modulePullback g).obj N)}
    (hθ' : IsPairingPullback (a := 𝟙 Z) (b := g) (prod.map (𝟙 Z) g) (externalPairing Z Y C' N)
      (externalPairing Z X C' (transferPullback g N)) (fun _ => AddMonoidHom.id _)
      (fun _ => transferUnitOn g N le_rfl) θ') :
    (modulePullback (prod.map (𝟙 Z) g)).map (((externalProduct Z Y).map c).app N) ≫ θ' =
      θ ≫ ((externalProduct Z X).map c).app _ := by
  refine IsPairingPullback.eq (a := 𝟙 Z) (b := g)
    (u := fun O => (c.val.app (op O)).hom.toAddMonoidHom)
    (v := fun _ => transferUnitOn g N le_rfl)
    (φ' := externalPairing Z X C' (transferPullback g N))
    (by simp) (by simp) (isGeneratedBy_externalPairing Z Y C N) ?_ ?_
  · intro W U V m n hW hW'
    refine (congrArg (θ'.val.app (op W)) ((map_transferUnitOn _ _ hW _).trans
      (congrArg (transferUnitOn _ _ hW) ?_))).trans (hθ' W U V _ n hW hW')
    have h := externalProduct_map_externalPairing c (𝟙 N) U V m n
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  · have h := hθ.comp_externalProduct_map
      (u' := fun O => (c.val.app (op O)).hom.toAddMonoidHom)
      (v' := fun _ => transferUnitOn g N le_rfl)
      c (𝟙 _) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h

variable (Z) in
/-- **The comparisons `(1 × g)^* (C ⊠ N) ⟶ C ⊠ g^* N`**, natural in both factors. -/
theorem exists_comparisons_right (g : X ⟶ Y) [Smooth g.left] :
    ∃ θ : ∀ C, (externalProduct Z Y).obj C ⋙ modulePullback (prod.map (𝟙 Z) g) ⟶
        modulePullback g ⋙ (externalProduct Z X).obj C,
      (∀ C N, IsPairingPullback (a := 𝟙 Z) (b := g) (prod.map (𝟙 Z) g)
        (externalPairing Z Y C N) (externalPairing Z X C (transferPullback g N))
        (fun _ => AddMonoidHom.id _) (fun _ => transferUnitOn g N le_rfl) ((θ C).app N)) ∧
      ∀ {C C'} (c : C ⟶ C') N, (modulePullback (prod.map (𝟙 Z) g)).map
        (((externalProduct Z Y).map c).app N) ≫ (θ C').app N =
          (θ C).app N ≫ ((externalProduct Z X).map c).app _ := by
  choose θ hθ using fun C => exists_comparison_right (Z := Z) g C
  exact ⟨θ, hθ, fun c N => (hθ _ N).natural_fixed c (hθ _ N)⟩

end Comparison

section Families

variable {A₁ A₂ A₃ A₄ A₅ : Type*} [Category* A₁] [Category* A₂] [Category* A₃] [Category* A₄]
  [Category* A₅] [Abelian A₃] [Abelian A₅] [HasExt.{e} A₃] [HasExt.{e} A₅] [EnoughInjectives A₃]
  {E : A₁ ⥤ A₂ ⥤ A₄} {E' : A₁ ⥤ A₃ ⥤ A₅} {p : A₄ ⥤ A₅} {q : A₂ ⥤ A₃}
  [∀ C, (E'.obj C).Additive] [∀ C, PreservesFiniteLimits (E'.obj C)]
  [∀ C, PreservesFiniteColimits (E'.obj C)] (θ : ∀ C, E.obj C ⋙ p ⟶ q ⋙ E'.obj C)
  (hθ : ∀ {C C'} (c : C ⟶ C') V,
    p.map ((E.map c).app V) ≫ (θ C').app V = (θ C).app V ≫ (E'.map c).app (q.obj V))

include hθ in
/-- The images of natural families along natural squares are natural. -/
theorem gradedPre_gradedMap_naturality {C C' : A₁} (c : C ⟶ C') {V V' : A₂} (v : V ⟶ V')
    {F F' : A₃} (f : F ⟶ F') {ψ : ∀ n, Abelian.Ext (q.obj V) F n}
    {ψ' : ∀ n, Abelian.Ext (q.obj V') F' n}
    (h : gradedPre (q.map v) ψ' = gradedPost ψ f) :
    gradedPre (p.map ((E.map c).app V ≫ (E.obj C').map v))
        (gradedPre ((θ C').app V') (gradedMap (E'.obj C') ψ')) =
      gradedPost (gradedPre ((θ C).app V) (gradedMap (E'.obj C) ψ))
        ((E'.map c).app F ≫ (E'.obj C').map f) := by
  have h₁ : p.map ((E.obj C').map v) ≫ (θ C').app V' =
      (θ C').app V ≫ (E'.obj C').map (q.map v) := (θ C').naturality v
  rw [p.map_comp, gradedPre_gradedPre, Category.assoc, h₁, ← Category.assoc, hθ,
    ← gradedPre_gradedPre, ← gradedPre_gradedPre, ← gradedMap_gradedPre, h, gradedMap_gradedPost,
    ← gradedPost_gradedPost, gradedPre_gradedPost, gradedPre_gradedPost, gradedMap_naturality,
    gradedPre_gradedPost]

include hθ in
/-- The images of natural families along natural squares are natural, for functors of the two
factors. -/
theorem gradedPre_gradedMap_functor_naturality {J : Type*} [Category* J] (L : J ⥤ A₁) (V : J ⥤ A₂)
    (F : J ⥤ A₃) (ψ : ∀ j n, Abelian.Ext (q.obj (V.obj j)) (F.obj j) n)
    (hψ : ∀ {i j : J} (f : i ⟶ j),
      gradedPre (q.map (V.map f)) (ψ j) = gradedPost (ψ i) (F.map f)) {i j : J} (f : i ⟶ j) :
    gradedPre (p.map ((Functor.prod' L V ⋙ Functor.uncurry.obj E).map f))
        (gradedPre ((θ (L.obj j)).app (V.obj j)) (gradedMap (E'.obj (L.obj j)) (ψ j))) =
      gradedPost (gradedPre ((θ (L.obj i)).app (V.obj i)) (gradedMap (E'.obj (L.obj i)) (ψ i)))
        ((Functor.prod' L F ⋙ Functor.uncurry.obj E').map f) :=
  gradedPre_gradedMap_naturality θ hθ (L.map f) (V.map f) (F.map f) (hψ f)

end Families

attribute [local instance 10000] sheafToPresheaf_isRightAdjoint
  RelativeBimodule.instAdditiveSheafOfModulesOpensCarrierSheafHom
attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian smooth_prod
  smooth_prod_id_map preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

section Parts

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] [Smooth Z.hom] (g : X ⟶ Y)

/-- The parts of relative dimension of `1 × g` are not empty only where those of `g` are not. -/
theorem relativeDimensionPart_id_map_ne_bot {r : ℤ}
    (h : relativeDimensionPart (prod.map (𝟙 Z) g) r ≠ ⊥) : relativeDimensionPart g r ≠ ⊥ := fun e =>
  h ((relativeDimensionPart_prod_map_id_left g r).trans (by rw [e]; rfl))

/-- A product with a fixed factor keeps the projections onto the parts of relative dimension. -/
theorem map_clopenProjection_id_map [CharZero k]
    {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (r : ℤ) :
    ((externalProduct Z X).obj C).map ((clopenProjection (differentialOperatorSheaf X)
        (isClosed_relativeDimensionPart g r)).app K) =
      (clopenProjection (differentialOperatorSheaf (Z ⨯ X))
        (isClosed_relativeDimensionPart (prod.map (𝟙 Z) g) r)).app
          (((externalProduct Z X).obj C).obj K) := by
  refine (externalProduct_obj_map_clopenProjection C K _
    (isClosed_relativeDimensionPart g r)).trans ?_
  refine congrArg (fun t : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf (Z ⨯ X))) ⟶ 𝟭 _ =>
    t.app _) (clopenProjection_congr ?_ _ _)
  exact (relativeDimensionPart_prod_map_id_left g r).symm

end Parts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]
  (g : X ⟶ Y) [Smooth g.left]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]

section Degrees

variable {C : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hC : isQuasicoherentDModule Z C)
  (θ : (externalProduct Z Y).obj C ⋙ (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorOnSheaves ⟶
    (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct Z X).obj C)
  (hθ : ∀ N, IsPairingPullback (a := 𝟙 Z) (b := g) (prod.map (𝟙 Z) g)
    (externalPairing Z Y C N) (externalPairing Z X C (transferPullback g N))
    (fun _ => AddMonoidHom.id _) (fun _ => transferUnitOn g N le_rfl) (θ.app N))
  {K : SheafOfModules.{u} (differentialOperatorSheaf X)} (hK : isQuasicoherentDModule X K)

omit [IsAlgClosed k] in
include hC hθ hK in
/-- The comparison of the direct images is invertible at the parts of relative dimension. -/
private theorem isIso_derivedMate_parts (δ : ℕ) (r : PartIndex g) :
    haveI := fun T : Over (Spec (CommRingCat.of k)) =>
      isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf T)
    IsIso ((derivedMate (transferBimodule g).sheafTensorHomAdjunction
      (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorHomAdjunction θ).app
        (((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart g r.1)
          (differentialOperatorSheaf X)).obj K))⟦r.1 - (δ : ℤ)⟧)) :=
  haveI := fun T : Over (Spec (CommRingCat.of k)) =>
    isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf T)
  isIso_app_congr (isIso_derivedMate_id_map g hC θ hθ
    (isQuasicoherentDModule_extendFromOpen_of_isClosed (isClosed_relativeDimensionPart g r.1) hK) _)
    rfl rfl HEq.rfl rfl

variable [CompactSpace X.left]

include hC hθ hK in
/-- The lower bound of the direct image of a product along `1 × g`. -/
private theorem isGE_directImage_id_map (m : ℤ)
    [((directImage g).obj ((singleFunctor _ 0).obj K)).IsGE m] :
    ((directImage (prod.map (𝟙 Z) g)).obj ((singleFunctor _ 0).obj
      (((externalProduct Z X).obj C).obj K))).IsGE m :=
  isGE_directImage_of_square θ 0 (map_clopenProjection_id_map g)
    (fun r => isIso_app_congr (isIso_derivedMate_parts g hC θ hθ hK 0 r) rfl rfl HEq.rfl rfl)
    (fun _ => relativeDimensionPart_id_map_ne_bot g) m

include hC hθ hK in
/-- The upper bound of the direct image of a product along `1 × g`. -/
private theorem isLE_directImage_id_map (m : ℤ)
    [((directImage g).obj ((singleFunctor _ 0).obj K)).IsLE m] :
    ((directImage (prod.map (𝟙 Z) g)).obj ((singleFunctor _ 0).obj
      (((externalProduct Z X).obj C).obj K))).IsLE m :=
  isLE_directImage_of_square θ 0 (map_clopenProjection_id_map g)
    (fun r => isIso_app_congr (isIso_derivedMate_parts g hC θ hθ hK 0 r) rfl rfl HEq.rfl rfl)
    (fun _ => relativeDimensionPart_id_map_ne_bot g) m

/-- A product has a module as direct image along `1 × g` if the second factor has one along `g`. -/
theorem hasModuleImage_id_map (hC : isQuasicoherentDModule Z C)
    (hK : isQuasicoherentDModule X K) (h : HasModuleImage g K) :
    HasModuleImage (prod.map (𝟙 Z) g) (((externalProduct Z X).obj C).obj K) := by
  obtain ⟨θ, hθ, -⟩ := exists_comparisons_right Z g
  have := h.1
  have := h.2
  exact ⟨isGE_directImage_id_map g hC (θ C) (hθ C) hK 0,
    isLE_directImage_id_map g hC (θ C) (hθ C) hK 0⟩

end Degrees

variable [CompactSpace X.left] [CompactSpace (Z ⨯ X).left] {J : Type*} [Category* J]
  (L : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z))
  (F : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf X))
  (hL : ∀ j, isQuasicoherentDModule Z (L.obj j)) (hF : ∀ j, isQuasicoherentDModule X (F.obj j))

section Lowest

variable (δ : ℕ)
  (hge : ∀ j, ((directImage g).obj ((singleFunctor _ 0).obj (F.obj j))).IsGE (-(δ : ℤ)))
  (hle : ∀ j, ∃ b, ((directImage g).obj ((singleFunctor _ 0).obj (F.obj j))).IsLE b)
  (V : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y))
  (e : V ≅ F ⋙ singleFunctor _ 0 ⋙ directImage g ⋙ homologyFunctor _ (-(δ : ℤ)))
  (V' : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf (Z ⨯ Y)))
  (e' : V' ≅ (Functor.prod' L F ⋙ Functor.uncurry.obj (externalProduct Z X)) ⋙ singleFunctor _ 0 ⋙
    directImage (prod.map (𝟙 Z) g) ⋙ homologyFunctor _ (-(δ : ℤ)))

include hL hF hge hle e e' in
/-- **The lowest direct image of a product with a fixed factor** is the product with the lowest
direct image of the other factor, naturally. -/
theorem nonempty_externalProduct_lowest_image_iso :
    Nonempty (Functor.prod' L V ⋙ Functor.uncurry.obj (externalProduct Z Y) ≅ V') := by
  obtain ⟨θ, hθ, hnat⟩ := exists_comparisons_right Z g
  obtain ⟨ψ, hψ, hbij, hψnat⟩ := exists_natural_universal_codimensionClasses g δ F V hge hle e
  obtain ⟨φ, -, hφ, hφnat⟩ := exists_natural_universal_codimensionClasses (prod.map (𝟙 Z) g) δ
    (Functor.prod' L F ⋙ Functor.uncurry.obj (externalProduct Z X)) V'
    (fun j => have := hge j; isGE_directImage_id_map g (hL j) (θ _) (hθ _) (hF j) _)
    (fun j => by
      obtain ⟨b, _⟩ := hle j
      exact ⟨b, isLE_directImage_id_map g (hL j) (θ _) (hθ _) (hF j) _⟩) e'
  refine nonempty_iso_of_universal_families (F := modulePullback (prod.map (𝟙 Z) g))
    (N := Functor.prod' L F ⋙ Functor.uncurry.obj (externalProduct Z X))
    (fun j W => codimensionClasses (prod.map (𝟙 Z) g) δ W
      ((Functor.prod' L F ⋙ Functor.uncurry.obj (externalProduct Z X)).obj j))
    (fun j => gradedPre ((θ (L.obj j)).app (V.obj j))
      (gradedMap ((externalProduct Z X).obj (L.obj j)) (ψ j))) φ (fun j W => ?_) hφ
    (fun {i j} f => ?_) hφnat
  · have := hge j
    obtain ⟨b, _⟩ := hle j
    exact bijOn_gradedPre_codimensionClasses_of_square (θ (L.obj j)) δ
      (map_clopenProjection_id_map g)
      (fun r => isIso_app_congr (isIso_derivedMate_parts g (hL j) (θ _) (hθ _) (hF j) δ r)
        rfl rfl HEq.rfl rfl) (bd := b) (hψ j) (hbij j) W
  · exact gradedPre_gradedMap_functor_naturality (E := externalProduct Z Y)
      (E' := externalProduct Z X) (p := modulePullback (prod.map (𝟙 Z) g)) (q := modulePullback g)
      θ hnat L V F ψ hψnat f

end Lowest

include hL hF in
/-- **The direct image of a product with a fixed factor** is the product with the direct image of
the other factor, naturally, when that is a module. -/
theorem nonempty_externalProduct_imageCohomology_iso (h : ∀ j, HasModuleImage g (F.obj j)) :
    Nonempty (Functor.prod' L (F ⋙ imageCohomology g 0) ⋙
        Functor.uncurry.obj (externalProduct Z Y) ≅
      (Functor.prod' L F ⋙ Functor.uncurry.obj (externalProduct Z X)) ⋙
        imageCohomology (prod.map (𝟙 Z) g) 0) :=
  nonempty_externalProduct_lowest_image_iso g L F hL hF 0 (fun j => (h j).1)
    (fun j => ⟨0, (h j).2⟩) _ (Iso.refl _) _ (Iso.refl _)

end LanglandsSatake
