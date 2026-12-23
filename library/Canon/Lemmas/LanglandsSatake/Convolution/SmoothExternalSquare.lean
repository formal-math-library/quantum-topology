import Canon.Lemmas.LanglandsSatake.Convolution.ExternalSquare
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWhisker
import Canon.Lemmas.LanglandsSatake.Convolution.RelativeDimensionParts
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.Fibre.ExternalProjection
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.LanglandsSatake.Kunneth.ExternalDerivedMate

/-!
# The squares of the external system of smooth spaces

The product of two maps of smooth spaces is the product of the maps of schemes. So the squares of
the external system along `μ × 1` and `1 × μ` are the comparisons of external products with a fixed
factor: they keep the parts of relative dimension and, on quasi-compact separated spaces, their
derived mates are invertible at the shifts of quasi-coherent modules.

## Main definitions

* `LanglandsSatake.IsInvertibleMate`

## Main results

* `LanglandsSatake.isInvertibleMate_thetaLeft`, `LanglandsSatake.isInvertibleMate_thetaRight`
* `LanglandsSatake.nonempty_homology_parts_tmap_left`,
  `LanglandsSatake.nonempty_homology_parts_tmap_right`
-/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands

namespace LanglandsSatake

section Abstract

variable {V : Type*} [Category* V] {M : V → Type*} [∀ P, Category* (M P)] [∀ P, Abelian (M P)]
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M}
  (E : ExternalSystem Φ) {P U Q : V} (μ : P ⟶ U) {Z : M U} {K : M P}
  {x : ∀ n, Abelian.Ext ((Φ.pull μ).obj Z) K n} (hx : IsEven x) (C : M Q)

open PullbackSystem PullbackSystem.Classes

omit [∀ P, EnoughInjectives (M P)] in
include hx in
/-- The family of a product with an object on the right is even. -/
theorem isEven_thetaLeft_gradedMap :
    IsEven (gradedPre ((E.thetaLeft μ C).app Z) (gradedMap ((E.ext P Q).flip.obj C) x)) :=
  IsEven.gradedPre ((E.thetaLeft μ C).app Z) (IsEven.gradedMap ((E.ext P Q).flip.obj C) hx)

/-- The product of the map of a family with an object is the map of the family of the product. -/
theorem prodHom_classHom_id :
    E.prodHom (classHom μ x hx : (⟨U, Z⟩ : Φ.Classes) ⟶ ⟨P, K⟩) (𝟙 (⟨Q, C⟩ : Φ.Classes)) =
      classHom (E.tmap μ (𝟙 Q)) (gradedPre ((E.thetaLeft μ C).app Z)
        (gradedMap ((E.ext P Q).flip.obj C) x)) (isEven_thetaLeft_gradedMap E μ hx C) :=
  Hom.ext' rfl ((E.cls_prodHom_id_right μ hx C).trans (gradedPre_id _).symm)

end Abstract

-- the additivity of the right adjoints of inverse images under which composites of classes are
-- stated
attribute [local instance high] RelativeBimodule.instAdditiveSheafOfModulesOpensCarrierSheafHom

attribute [local instance] SheafOfModules.isGrothendieckAbelian smooth_prod sectionsAlgebra
  sectionsScalars
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] {P U Q W : SmoothSpace k}

/-- The product of two maps of smooth spaces is the product of the maps of schemes. -/
theorem smoothExternalSystem_tmap_map (f : P ⟶ U) (g : Q ⟶ W) :
    ((smoothExternalSystem k).tmap f g).map = prod.map f.map g.map :=
  (prod.map_map f.map (𝟙 Q.toOver) (𝟙 U.toOver) g.map).trans
    (by rw [Category.comp_id, Category.id_comp])

section Mate

variable [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]
  {P' U' : SmoothSpace k} (μ : P ⟶ U) (g : P' ⟶ U')
  {a : U.Modules ⥤ U'.Modules} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : P.Modules ⥤ P'.Modules} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ (smoothPullbackSystem k).pull g ⟶ (smoothPullbackSystem k).pull μ ⋙ b)

/-- The derived mate of a square of inverse images is invertible at the shift by `m` of a module. -/
def IsInvertibleMate (K : P.Modules) (m : ℤ) : Prop :=
  IsIso ((derivedMate (transferBimodule μ.map).sheafTensorHomAdjunction
    (transferBimodule g.map).sheafTensorHomAdjunction θ).app (((singleFunctor _ 0).obj K)⟦m⟧))

/-- An invertible mate is invertible. -/
theorem IsInvertibleMate.isIso {K : P.Modules} {m : ℤ} (h : IsInvertibleMate μ g θ K m) :
    IsIso ((derivedMate (transferBimodule μ.map).sheafTensorHomAdjunction
      (transferBimodule g.map).sheafTensorHomAdjunction θ).app (((singleFunctor _ 0).obj K)⟦m⟧)) :=
  isIso_app_congr h rfl rfl HEq.rfl rfl

open ClassicalLanglands.SixOperations in
/-- The derived mate of a box over smooth spaces is invertible. -/
theorem isInvertibleMate_box [QuasiCompact P.toOver.hom] [IsSeparated P.toOver.hom]
    [IsSeparated U.toOver.hom] [IsSeparated Q.toOver.hom] {p : P'.toOver ⟶ P.toOver}
    {q : P'.toOver ⟶ Q.toOver} (H : IsPullback p.left q.left P.toOver.hom Q.toOver.hom)
    {pY : U'.toOver ⟶ U.toOver} {qY : U'.toOver ⟶ Q.toOver}
    (HY : IsPullback pY.left qY.left U.toOver.hom Q.toOver.hom) (hp : g.map ≫ pY = p ≫ μ.map)
    (hq : g.map ≫ qY = q) {C : Q.Modules} (φY : ∀ N, DModulePairing pY qY N C (a.obj N))
    (φX : ∀ M, DModulePairing p q M C (b.obj M))
    (hnat : ∀ {M M' : P.Modules} (h : M ⟶ M') (V : P.toOver.left.Opens) (W : Q.toOver.left.Opens)
      (s : DSections M V) (t : DSections C W), (b.map h).val.app (op _) ((φX M).app V W s t) =
        (φX M').app V W (h.val.app (op V) s) t)
    (hθ : ∀ N, IsPairingPullback (a := μ.map) (b := 𝟙 Q.toOver) g.map (φY N)
      (φX (transferPullback μ.map N)) (fun _ => transferUnitOn μ.map N le_rfl)
      (fun _ => AddMonoidHom.id _) (θ.app N))
    (hqX : ∀ M, isQuasicoherentDModule P.toOver M → isQuasicoherentDModule P'.toOver (b.obj M))
    (hbX : ∀ M, isQuasicoherentDModule P.toOver M → ∀ V W, IsAffineOpen V → IsAffineOpen W →
      Function.Bijective (pairingTensor (φX M) V W))
    (hqY : ∀ N, isQuasicoherentDModule U.toOver N → isQuasicoherentDModule U'.toOver (a.obj N))
    (hbY : ∀ N, isQuasicoherentDModule U.toOver N → ∀ V W, IsAffineOpen V → IsAffineOpen W →
      Function.Bijective (pairingTensor (φY N) V W))
    {K : P.Modules} (hK : isQuasicoherentDModule P.toOver K) (m : ℤ) :
    IsInvertibleMate μ g θ K m := by
  unfold IsInvertibleMate
  exact isIso_app_congr (isIso_derivedMate_box (f := μ.map) (F := g.map) H HY hp hq φY φX hnat θ hθ
    (exists_fibreChart_of_smooth μ.map) hqX hbX hqY hbY hK m) rfl rfl HEq.rfl rfl

end Mate

variable (μ : P ⟶ U)

/-- The parts along `μ × 1` are the preimages of those along `μ`. -/
theorem relativeDimensionPart_tmap_left (r : ℤ) :
    relativeDimensionPart ((smoothExternalSystem k).tmap μ (𝟙 Q)).map r =
      (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver).left ⁻¹ᵁ relativeDimensionPart μ.map r :=
  (congrArg (fun F : P.toOver ⨯ Q.toOver ⟶ U.toOver ⨯ Q.toOver => relativeDimensionPart F r)
    (smoothExternalSystem_tmap_map μ (𝟙 Q))).trans (relativeDimensionPart_prod_map_id μ.map r)

/-- The parts along `1 × μ` are the preimages of those along `μ`. -/
theorem relativeDimensionPart_tmap_right (r : ℤ) :
    relativeDimensionPart ((smoothExternalSystem k).tmap (𝟙 Q) μ).map r =
      (prod.snd : Q.toOver ⨯ P.toOver ⟶ P.toOver).left ⁻¹ᵁ relativeDimensionPart μ.map r :=
  (congrArg (fun F : Q.toOver ⨯ P.toOver ⟶ Q.toOver ⨯ U.toOver => relativeDimensionPart F r)
    (smoothExternalSystem_tmap_map (𝟙 Q) μ)).trans (relativeDimensionPart_prod_map_id_left μ.map r)

/-- The parts along `μ × 1` are empty where those along `μ` are. -/
theorem relativeDimensionPart_tmap_ne_bot_left {r : ℤ}
    (h : relativeDimensionPart ((smoothExternalSystem k).tmap μ (𝟙 Q)).map r ≠ ⊥) :
    relativeDimensionPart μ.map r ≠ ⊥ := fun e =>
  h ((relativeDimensionPart_tmap_left μ r).trans (by rw [e]; rfl))

/-- The parts along `1 × μ` are empty where those along `μ` are. -/
theorem relativeDimensionPart_tmap_ne_bot_right {r : ℤ}
    (h : relativeDimensionPart ((smoothExternalSystem k).tmap (𝟙 Q) μ).map r ≠ ⊥) :
    relativeDimensionPart μ.map r ≠ ⊥ := fun e =>
  h ((relativeDimensionPart_tmap_right μ r).trans (by rw [e]; rfl))

/-- A product with a fixed factor on the right keeps the projections onto the parts. -/
theorem map_clopenProjection_tmap_left (K : P.Modules) (C : Q.Modules) (r : ℤ) :
    ((externalProduct P.toOver Q.toOver).flip.obj C).map
        ((clopenProjection (differentialOperatorSheaf P.toOver)
          (isClosed_relativeDimensionPart μ.map r)).app K) =
      (clopenProjection (differentialOperatorSheaf (P.toOver ⨯ Q.toOver))
        (isClosed_relativeDimensionPart ((smoothExternalSystem k).tmap μ (𝟙 Q)).map r)).app
          (((externalProduct P.toOver Q.toOver).obj K).obj C) := by
  refine (externalProduct_map_clopenProjection_app K C _
    (isClosed_relativeDimensionPart μ.map r)).trans ?_
  refine congrArg (fun t : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf
    (P.toOver ⨯ Q.toOver))) ⟶ 𝟭 _ => t.app _) (clopenProjection_congr ?_ _ _)
  exact (relativeDimensionPart_tmap_left μ r).symm

/-- A product with a fixed factor on the left keeps the projections onto the parts. -/
theorem map_clopenProjection_tmap_right (A : Q.Modules) (K : P.Modules) (r : ℤ) :
    ((externalProduct Q.toOver P.toOver).obj A).map
        ((clopenProjection (differentialOperatorSheaf P.toOver)
          (isClosed_relativeDimensionPart μ.map r)).app K) =
      (clopenProjection (differentialOperatorSheaf (Q.toOver ⨯ P.toOver))
        (isClosed_relativeDimensionPart ((smoothExternalSystem k).tmap (𝟙 Q) μ).map r)).app
          (((externalProduct Q.toOver P.toOver).obj A).obj K) := by
  refine (externalProduct_obj_map_clopenProjection A K _
    (isClosed_relativeDimensionPart μ.map r)).trans ?_
  refine congrArg (fun t : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf
    (Q.toOver ⨯ P.toOver))) ⟶ 𝟭 _ => t.app _) (clopenProjection_congr ?_ _ _)
  exact (relativeDimensionPart_tmap_right μ r).symm

/-- The square along `μ × 1` takes `1 ⊗ (m ⊠ n)` to `(1 ⊗ m) ⊠ n`. -/
theorem isPairingPullback_thetaLeft (A : U.Modules) (C : Q.Modules) :
    IsPairingPullback (a := μ.map) (b := 𝟙 Q.toOver)
      ((smoothExternalSystem k).tmap μ (𝟙 Q)).map (externalPairing U.toOver Q.toOver A C)
      (externalPairing P.toOver Q.toOver (transferPullback μ.map A) C)
      (fun _ => transferUnitOn μ.map A le_rfl) (fun _ => AddMonoidHom.id _)
      (((smoothExternalSystem k).thetaLeft μ C).app A) := by
  intro W V V' m n hW hW'
  have h := carries_externalPullbackHom_map μ.map (SmoothSpace.Hom.map (𝟙 Q))
    (SmoothSpace.tensorMap_fst μ (𝟙 Q)) (SmoothSpace.tensorMap_snd μ (𝟙 Q))
    (carries_id μ.map A m) (carries_idMap Q C n)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h.app hW hW'

/-- The square along `1 × μ` takes `1 ⊗ (m ⊠ n)` to `m ⊠ (1 ⊗ n)`. -/
theorem isPairingPullback_thetaRight (A : Q.Modules) (C : U.Modules) :
    IsPairingPullback (a := 𝟙 Q.toOver) (b := μ.map)
      ((smoothExternalSystem k).tmap (𝟙 Q) μ).map (externalPairing Q.toOver U.toOver A C)
      (externalPairing Q.toOver P.toOver A (transferPullback μ.map C))
      (fun _ => AddMonoidHom.id _) (fun _ => transferUnitOn μ.map C le_rfl)
      (((smoothExternalSystem k).thetaRight μ A).app C) := by
  intro W V V' m n hW hW'
  have h := carries_externalPullbackHom_map (SmoothSpace.Hom.map (𝟙 Q)) μ.map
    (SmoothSpace.tensorMap_fst (𝟙 Q) μ) (SmoothSpace.tensorMap_snd (𝟙 Q) μ)
    (carries_idMap Q A m) (carries_id μ.map C n)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.app hW hW'

variable [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]

section Transport

variable {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]
  (g : X ⟶ Y) [Smooth g.left] {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}

omit [Smooth g.left] [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint] in
/-- A comparison along a map equal to `g × 1` is one along `g × 1`. -/
theorem exists_comparison_of_eq_map_id {F : X ⨯ Z ⟶ Y ⨯ Z} (e : F = prod.map g (𝟙 Z))
    (θ : (externalProduct Y Z).flip.obj C ⋙ (transferBimodule F).sheafTensorOnSheaves ⟶
      (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct X Z).flip.obj C)
    (hθ : ∀ N, IsPairingPullback (a := g) (b := 𝟙 Z) F
      (externalPairing Y Z N C) (externalPairing X Z (transferPullback g N) C)
      (fun _ => transferUnitOn g N le_rfl) (fun _ => AddMonoidHom.id _) (θ.app N)) :
    ∃ θ' : (externalProduct Y Z).flip.obj C ⋙
        (transferBimodule (prod.map g (𝟙 Z))).sheafTensorOnSheaves ⟶
      (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct X Z).flip.obj C,
      ∀ N, IsPairingPullback (a := g) (b := 𝟙 Z) (prod.map g (𝟙 Z))
        (externalPairing Y Z N C) (externalPairing X Z (transferPullback g N) C)
        (fun _ => transferUnitOn g N le_rfl) (fun _ => AddMonoidHom.id _) (θ'.app N) := by
  subst e
  exact ⟨θ, hθ⟩

omit [Smooth g.left] [QuasiCompact X.hom] [IsSeparated X.hom] [IsSeparated Y.hom] [IsSeparated Z.hom]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint] in
/-- A comparison along a map equal to `1 × g` is one along `1 × g`. -/
theorem exists_comparison_of_eq_id_map {F : Z ⨯ X ⟶ Z ⨯ Y} (e : F = prod.map (𝟙 Z) g)
    (θ : (externalProduct Z Y).obj C ⋙ (transferBimodule F).sheafTensorOnSheaves ⟶
      (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct Z X).obj C)
    (hθ : ∀ N, IsPairingPullback (a := 𝟙 Z) (b := g) F
      (externalPairing Z Y C N) (externalPairing Z X C (transferPullback g N))
      (fun _ => AddMonoidHom.id _) (fun _ => transferUnitOn g N le_rfl) (θ.app N)) :
    ∃ θ' : (externalProduct Z Y).obj C ⋙
        (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorOnSheaves ⟶
      (transferBimodule g).sheafTensorOnSheaves ⋙ (externalProduct Z X).obj C,
      ∀ N, IsPairingPullback (a := 𝟙 Z) (b := g) (prod.map (𝟙 Z) g)
        (externalPairing Z Y C N) (externalPairing Z X C (transferPullback g N))
        (fun _ => AddMonoidHom.id _) (fun _ => transferUnitOn g N le_rfl) (θ'.app N) := by
  subst e
  exact ⟨θ, hθ⟩

end Transport

variable [QuasiCompact P.toOver.hom] [IsSeparated P.toOver.hom] [IsSeparated U.toOver.hom]
  [IsSeparated Q.toOver.hom]

/-- **The derived mate of the square along `μ × 1` is invertible.** -/
theorem isInvertibleMate_thetaLeft {C : Q.Modules} (hC : isQuasicoherentDModule Q.toOver C)
    {K : P.Modules} (hK : isQuasicoherentDModule P.toOver K) (m : ℤ) :
    IsInvertibleMate μ ((smoothExternalSystem k).tmap μ (𝟙 Q))
      ((smoothExternalSystem k).thetaLeft μ C) K m :=
  isInvertibleMate_box μ ((smoothExternalSystem k).tmap μ (𝟙 Q)) ((smoothExternalSystem k).thetaLeft μ C)
    (p := (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver))
    (q := (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver))
    (pY := (prod.fst : U.toOver ⨯ Q.toOver ⟶ U.toOver))
    (qY := (prod.snd : U.toOver ⨯ Q.toOver ⟶ Q.toOver))
    (isPullback_prod_left P.toOver Q.toOver) (isPullback_prod_left U.toOver Q.toOver)
    (SmoothSpace.tensorMap_fst μ (𝟙 Q)).symm
    ((SmoothSpace.tensorMap_snd μ (𝟙 Q)).symm.trans (Category.comp_id _))
    (fun N => externalPairing U.toOver Q.toOver N C)
    (fun M => externalPairing P.toOver Q.toOver M C)
    externalProduct_flip_map_externalPairing
    (fun N => isPairingPullback_thetaLeft μ N C)
    (fun _ hM => isQuasicoherentDModule_externalProduct P.toOver Q.toOver hM hC)
    (fun _ hM _ _ hV hV' => bijective_pairingTensor_externalPairing hM hC hV hV')
    (fun _ hN => isQuasicoherentDModule_externalProduct U.toOver Q.toOver hN hC)
    (fun _ hN _ _ hV hV' => bijective_pairingTensor_externalPairing hN hC hV hV') hK m

/-- **The derived mate of the square along `1 × μ` is invertible.** -/
theorem isInvertibleMate_thetaRight {A : Q.Modules} (hA : isQuasicoherentDModule Q.toOver A)
    {K : P.Modules} (hK : isQuasicoherentDModule P.toOver K) (m : ℤ) :
    IsInvertibleMate μ ((smoothExternalSystem k).tmap (𝟙 Q) μ)
      ((smoothExternalSystem k).thetaRight μ A) K m :=
  isInvertibleMate_box μ ((smoothExternalSystem k).tmap (𝟙 Q) μ) ((smoothExternalSystem k).thetaRight μ A)
    (p := (prod.snd : Q.toOver ⨯ P.toOver ⟶ P.toOver))
    (q := (prod.fst : Q.toOver ⨯ P.toOver ⟶ Q.toOver))
    (pY := (prod.snd : Q.toOver ⨯ U.toOver ⟶ U.toOver))
    (qY := (prod.fst : Q.toOver ⨯ U.toOver ⟶ Q.toOver))
    (isPullback_prod_left Q.toOver P.toOver).flip (isPullback_prod_left Q.toOver U.toOver).flip
    (SmoothSpace.tensorMap_snd (𝟙 Q) μ).symm
    ((SmoothSpace.tensorMap_fst (𝟙 Q) μ).symm.trans (Category.comp_id _))
    (fun N => LanglandsSatake.flipPairing (externalPairing Q.toOver U.toOver A N))
    (fun M => LanglandsSatake.flipPairing (externalPairing Q.toOver P.toOver A M))
    externalProduct_obj_map_flip_externalPairing
    (fun N => (isPairingPullback_thetaRight μ A N).flipPairing)
   
    (fun _ hM => isQuasicoherentDModule_externalProduct Q.toOver P.toOver hA hM)
    (fun _ hM _ _ hV hV' => bijective_pairingTensor_flip_externalPairing hM hA hV hV')
    (fun _ hN => isQuasicoherentDModule_externalProduct Q.toOver U.toOver hA hN)
    (fun _ hN _ _ hV hV' => bijective_pairingTensor_flip_externalPairing hN hA hV hV') hK m

/-- **The cohomology on the parts along `μ × 1`** is carried by the product with a fixed factor. -/
theorem nonempty_homology_parts_tmap_left {N : P.Modules} (hN : isQuasicoherentDModule P.toOver N)
    {C : Q.Modules} (hC : isQuasicoherentDModule Q.toOver C) (r j : ℤ) :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map μ.map (𝟙 Q.toOver))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct P.toOver Q.toOver).obj ((extendFromOpen
            (relativeDimensionPart μ.map r) (differentialOperatorSheaf P.toOver)).obj N)).obj C))) ≅
      ((externalProduct U.toOver Q.toOver).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule μ.map).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart μ.map r)
            (differentialOperatorSheaf P.toOver)).obj N))))).obj C) := by
  have e := smoothExternalSystem_tmap_map μ (𝟙 Q)
  rw [SmoothSpace.id_map] at e
  have : Smooth (prod.map μ.map (𝟙 Q.toOver)).left :=
    e ▸ ((smoothExternalSystem k).tmap μ (𝟙 Q)).smooth
  obtain ⟨θ, hθ⟩ := exists_comparison_of_eq_map_id μ.map e
    ((smoothExternalSystem k).thetaLeft μ C) fun M => isPairingPullback_thetaLeft μ M C
  exact nonempty_homology_parts_map_id_iso μ.map N C θ (fun r m =>
    isIso_app_congr (isIso_derivedMate_map_id μ.map hC θ hθ
      (isQuasicoherentDModule_extendFromOpen_of_isClosed
        (isClosed_relativeDimensionPart μ.map r) hN) m) rfl rfl HEq.rfl rfl) r j

/-- **The cohomology on the parts along `1 × μ`** is carried by the product with a fixed factor. -/
theorem nonempty_homology_parts_tmap_right {N : P.Modules} (hN : isQuasicoherentDModule P.toOver N)
    {A : Q.Modules} (hA : isQuasicoherentDModule Q.toOver A) (r j : ℤ) :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map (𝟙 Q.toOver) μ.map)).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct Q.toOver P.toOver).obj A).obj ((extendFromOpen
            (relativeDimensionPart μ.map r) (differentialOperatorSheaf P.toOver)).obj N)))) ≅
      ((externalProduct Q.toOver U.toOver).obj A).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule μ.map).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart μ.map r)
            (differentialOperatorSheaf P.toOver)).obj N))))) := by
  have e := smoothExternalSystem_tmap_map (𝟙 Q) μ
  rw [SmoothSpace.id_map] at e
  have : Smooth (prod.map (𝟙 Q.toOver) μ.map).left :=
    e ▸ ((smoothExternalSystem k).tmap (𝟙 Q) μ).smooth
  obtain ⟨θ, hθ⟩ := exists_comparison_of_eq_id_map μ.map e
    ((smoothExternalSystem k).thetaRight μ A) fun M => isPairingPullback_thetaRight μ A M
  exact nonempty_homology_parts_id_map_iso μ.map N A θ (fun r m =>
    isIso_app_congr (isIso_derivedMate_id_map μ.map hA θ hθ
      (isQuasicoherentDModule_extendFromOpen_of_isClosed
        (isClosed_relativeDimensionPart μ.map r) hN) m) rfl rfl HEq.rfl rfl) r j

end LanglandsSatake

end
