/-
Free retractions and connectedness passed along an induction of module 2-categories.
-/
import Canon.HigherFusion.FusionTwo.EndUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Adjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Biadjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategory

/-!
# Passing free retractions and connectedness along an induction

Let linear module 2-functors `U : B → A` and `I : A → B` come with module transformations that
make the identity of `B` a retract of `U` followed by `I`. A free retraction of `A` then induces
one of `B`. If moreover a transformation `ι` satisfies the triangle laws up to equivalences and
retracts, and the images of `U` carry equivalences to their translates, then the dual of `B`
is connected as soon as the translates detect the nonzero endofunctors of `A`.

## Main results

* `HigherFusion.Reduction.exists_freeRetraction_induced`: the free retraction, with adjoints and
  biadjunction passed along.
* `HigherFusion.Reduction.exists_hom_of_induced`: connectedness.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ u₄

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)]
  {U : ModuleTwoFunctor B A} {I : ModuleTwoFunctor A B}
  {ε' : ModuleTwoFunctor.id B ⟶ U.comp I} {ε : U.comp I ⟶ ModuleTwoFunctor.id B}

/-- The identity is the composite of `E(FG) → (EF)G` and its opposite. -/
def assocTransformationCounitIso {P : Type*} [Bicategory P] {Q : Type*} [Bicategory Q]
    {P' : Type*} [Bicategory P'] {Q' : Type*} [Bicategory Q'] {D : ModuleTwoCategory MC P}
    {D' : ModuleTwoCategory MC Q} {E' : ModuleTwoCategory MC P'} {R : ModuleTwoCategory MC Q'}
    (E : ModuleTwoFunctor D D') (F : ModuleTwoFunctor D' E') (G : ModuleTwoFunctor E' R) :
    𝟙 (E.comp (F.comp G)) ≅
      (assocTransformationInv E F G : E.comp (F.comp G) ⟶ (E.comp F).comp G) ≫
        assocTransformation E F G :=
  isoMk (assocTransCounit E.toPseudofunctor F.toPseudofunctor G.toPseudofunctor) fun c m => by
    rw [comp_comparison_hom, id_comparison]
    exact ChangeComparison.core_cancel (assocχIso E F G c m).symm (R.actIdIso c _) _
      (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
      (R.toActionData.mergeRight_id_left c _)
      (R.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id

/-- The image of module transformations under a module 2-functor, as a functor. -/
def postFunctor (F F' : ModuleTwoFunctor B A) (I : ModuleTwoFunctor A B) :
    (F ⟶ F') ⥤ (F.comp I ⟶ F'.comp I) where
  obj θ := postTransformation θ I
  map Γ := postModification Γ I
  map_id θ := postModification_id θ I
  map_comp Γ Δ := postModification_comp Γ Δ I

/-- **A free retraction passes along an induction**, with adjoints of its transformations and a
biadjunction of its module 2-functors when `ε'`, `ε` and `U`, `I` have these. -/
theorem exists_freeRetraction_induced (R : FreeRetraction k A)
    (hU : U.toPseudofunctor.IsLinear k) (hI : I.toPseudofunctor.IsLinear k)
    (r : Retract (𝟙 (ModuleTwoFunctor.id B)) (ε' ≫ ε)) :
    ∃ R' : FreeRetraction k B,
      (HasAdjoints R.sect → HasAdjoints ε' → HasAdjoints R'.sect) ∧
      (HasAdjoints R.retr → HasAdjoints ε → HasAdjoints R'.retr) ∧
      ∀ (u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ R.free.comp R.forget)
        (ι : ModuleTwoFunctor.id A ⟶ I.comp U),
        IsBiadjunction (F := R.free) (G := R.forget) u R.retr →
        IsBiadjunction (F := I) (G := U) ι ε →
        ∃ u', IsBiadjunction (F := R'.free) (G := R'.forget) u' R'.retr := by
  let Ur := U.comp R.forget
  let toId : U ⟶ U.comp (ModuleTwoFunctor.id A) := rightUnitTransformationInv U
  let ofId : U.comp (ModuleTwoFunctor.id A) ⟶ U := rightUnitTransformation U
  let aTo : (Ur.comp R.free) ⟶ U.comp (R.forget.comp R.free) :=
    assocTransformation U R.forget R.free
  let aFrom : U.comp (R.forget.comp R.free) ⟶ Ur.comp R.free :=
    assocTransformationInv U R.forget R.free
  let bTo : (Ur.comp R.free).comp I ⟶ Ur.comp (R.free.comp I) :=
    assocTransformation Ur R.free I
  let bFrom : Ur.comp (R.free.comp I) ⟶ (Ur.comp R.free).comp I :=
    assocTransformationInv Ur R.free I
  let J : U ⟶ Ur.comp R.free := toId ≫ preTransformation U R.sect ≫ aFrom
  let J' : Ur.comp R.free ⟶ U := aTo ≫ preTransformation U R.retr ≫ ofId
  let cancel : aFrom ≫ aTo ≅ 𝟙 _ := (assocTransformationCounitIso U R.forget R.free).symm
  let eJ : J ≫ J' ≅ toId ≫ preTransformation U (R.sect ≫ R.retr) ≫ ofId :=
    α_ _ _ _ ≪≫ whiskerLeftIso toId (α_ _ _ _ ≪≫ whiskerLeftIso (preTransformation U R.sect)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso cancel _ ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (preWhiskerCompIso U R.sect R.retr).symm ofId)
  let e₀ : 𝟙 U ≅ toId ≫ preTransformation U (𝟙 (ModuleTwoFunctor.id A)) ≫ ofId :=
    rightUnitCounitIso U ≪≫ whiskerLeftIso toId ((λ_ ofId).symm ≪≫
      whiskerRightIso (preWhiskerIdIso U (ModuleTwoFunctor.id A)).symm ofId)
  let rR : Retract (𝟙 (ModuleTwoFunctor.id A)) (R.sect ≫ R.retr) := ⟨R.incl, R.proj, R.incl_proj⟩
  let rJ : Retract (𝟙 U) (J ≫ J') :=
    (Retract.ofIso e₀).trans ((rR.map (preFunctor U _ _ ⋙ postcomp _ ofId ⋙ precomp _ toId)).trans
      (Retract.ofIso eJ.symm))
  let eI : 𝟙 (U.comp I) ≅ postTransformation (𝟙 U) I := (postWhiskerIdIso U I).symm
  let rI : Retract (𝟙 (U.comp I)) (postTransformation J I ≫ postTransformation J' I) :=
    (Retract.ofIso eI).trans
      ((rJ.map (postFunctor U U I)).trans (Retract.ofIso (postWhiskerCompIso J J' I)))
  let s := ε' ≫ postTransformation J I ≫ bTo
  let t := bFrom ≫ postTransformation J' I ≫ ε
  let es : s ≫ t ≅ ε' ≫ (postTransformation J I ≫ postTransformation J' I) ≫ ε :=
    α_ _ _ _ ≪≫ whiskerLeftIso ε' (α_ _ _ _ ≪≫ whiskerLeftIso (postTransformation J I)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso
        (assocTransformationUnitIso Ur R.free I).symm _ ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm)
  let rs : Retract (𝟙 (ModuleTwoFunctor.id B)) (s ≫ t) :=
    r.trans ((Retract.ofIso (whiskerLeftIso ε' (λ_ ε).symm)).trans
      ((rI.map (postcomp _ ε ⋙ precomp _ ε')).trans (Retract.ofIso es.symm)))
  let R' : FreeRetraction k B :=
    { forget := Ur
      free := R.free.comp I
      forget_isLinear := isLinear_comp k hU R.forget_isLinear
      free_isLinear := isLinear_comp k R.free_isLinear hI
      sect := s
      retr := t
      incl := rs.i
      proj := rs.r
      incl_proj := rs.retract }
  have hassoc {P P' : ModuleTwoFunctor B B} (θ : P ⟶ P')
      (h : ∀ n, IsEquivalence (θ.trans.app n)) : HasAdjoints θ :=
    (isEquivalence_of_app θ h).hasAdjoints
  refine ⟨R', fun hs he ↦ he.comp ((hasAdjoints_postTransformation ?_ I).comp
      (hassoc bTo fun _ ↦ isEquivalence_id _)),
    fun hr he ↦ (hassoc bFrom fun _ ↦ isEquivalence_id _).comp
      ((hasAdjoints_postTransformation ?_ I).comp he), fun u ι h h' ↦ ?_⟩
  · exact (isEquivalence_of_app toId fun _ ↦ isEquivalence_id _).hasAdjoints.comp
      ((hasAdjoints_preTransformation U hs).comp
        (isEquivalence_of_app aFrom fun _ ↦ isEquivalence_id _).hasAdjoints)
  · exact (isEquivalence_of_app aTo fun _ ↦ isEquivalence_id _).hasAdjoints.comp
      ((hasAdjoints_preTransformation U hr).comp
        (isEquivalence_of_app ofId fun _ ↦ isEquivalence_id _).hasAdjoints)
  let e (n : N) : (compCounit R.retr ε).trans.app n ≅ t.trans.app n :=
    compCounitApp R.retr ε n ≪≫ (λ_ _).symm ≪≫
      whiskerLeftIso _ (whiskerRightIso (I.map₂Iso ((λ_ _).symm ≪≫ whiskerLeftIso _ (ρ_ _).symm)) _)
  exact ⟨compUnit u ι,
    fun c ↦ IsEquivalence.of_iso (whiskerLeftIso _ (e _)) ((h.comp h').zig c),
    fun n ↦ IsEquivalence.of_iso (whiskerLeftIso _ (Ur.map₂Iso (e n))) ((h.comp h').zag n)⟩

section Connected

variable [LocallyLinear k M] [LocallyLinear k N] [A.IsLinear k] [B.IsLinear k]

omit [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] in
/-- A component of a zero 1-morphism of linear module endofunctors is zero. -/
theorem isZero_app_of_isZero {F G : LinearModuleEnd k B} {t : F ⟶ G} (h : IsZero t) (b : N) :
    IsZero (t.hom.trans.app b) := by
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact congrArg (fun Γ => Γ.hom.1.as.app b) h

omit [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] in
/-- A 1-morphism of linear module endofunctors with zero components is zero. -/
theorem isZero_of_app_isZero {F G : LinearModuleEnd k B} {t : F ⟶ G}
    (h : ∀ b, IsZero (t.hom.trans.app b)) : IsZero t := by
  rw [IsZero.iff_id_eq_zero]
  exact InducedBicategory.hom₂_ext (modification_ext fun b => (h b).eq_of_src _ _)

variable (k) in
include k in
/-- Composition with an equivalence detects zero 1-morphisms. -/
theorem isZero_of_isEquivalence_comp {a b c : M} {e : a ⟶ b} (he : IsEquivalence e) {x : b ⟶ c}
    (h : IsZero (e ≫ x)) : IsZero x := by
  obtain ⟨g, -, ⟨i⟩⟩ := he
  exact (isZero_comp_right k g h).of_iso
    ((λ_ x).symm ≪≫ whiskerRightIso i.symm x ≪≫ α_ _ _ _)

/-- **The dual is connected along an induction.** -/
theorem exists_hom_of_induced (hU : U.toPseudofunctor.IsLinear k)
    (hI : I.toPseudofunctor.IsLinear k) (r : Retract (𝟙 (ModuleTwoFunctor.id B)) (ε' ≫ ε))
    (ι : ModuleTwoFunctor.id A ⟶ I.comp U)
    (hιU : ∀ b, IsEquivalence (ι.trans.app (U.obj b) ≫ U.map (ε.trans.app b)))
    (hιI : ∀ m, IsEquivalence (I.map (ι.trans.app m) ≫ ε.trans.app (I.obj m)))
    (hιε : ∀ b, ∃ v : U.obj b ⟶ U.obj b, IsEquivalence v ∧
      Nonempty (Retract (v ≫ ι.trans.app (U.obj b)) (U.map (ε'.trans.app b))))
    {K : Type u₄} (φ : K → LinearModuleEnd k A) (q : ∀ g, U ⟶ U.comp (φ g).1)
    (hq : ∀ g b, IsEquivalence ((q g).trans.app b))
    (hφ : ∀ G₀ : LinearModuleEnd k A, ¬ IsZero (𝟙 G₀) →
      ∃ (g : K) (f : φ g ⟶ G₀), ¬ IsZero f)
    (G : LinearModuleEnd k B) (hG : ¬ IsZero (𝟙 G)) :
    ∃ t : LinearModuleEnd.unit k B ⟶ G, ¬ IsZero t := by
  have := hU.additive
  have := hI.additive
  have hGad := G.2.additive
  let G₀ : LinearModuleEnd k A :=
    ⟨I.comp (G.1.comp U), isLinear_comp k hI (isLinear_comp k G.2 hU)⟩
  let rb (b : N) : Retract (𝟙 b) (ε'.trans.app b ≫ ε.trans.app b) :=
    ⟨r.i.1.as.app b, r.r.1.as.app b, congrArg (fun Γ => Γ.1.as.app b) r.retract⟩
  -- `U` reflects zero objects
  have hU0 (b : N) (h : IsZero (𝟙 (U.obj b))) : IsZero (𝟙 b) :=
    isZero_of_retract (rb b) ((isZero_comp_right k (ε'.trans.app b)
      (isZero_comp_left k (((I.mapFunctor _ _).map_isZero h).of_iso (I.mapId _).symm)
        (ε.trans.app b))).of_iso (whiskerLeftIso _ (λ_ (ε.trans.app b)).symm))
  have hG₀ : ¬ IsZero (𝟙 G₀) := fun h => hG <| isZero_of_app_isZero fun b => by
    have h₁ : IsZero (𝟙 (G.1.obj (I.obj (U.obj b)))) := hU0 _ (isZero_app_of_isZero h (U.obj b))
    exact isZero_of_retract
      ((Retract.ofIso (G.1.mapId b).symm).trans ((rb b).map (G.1.mapFunctor b b)))
      (((isZero_comp_right k (G.1.map (ε'.trans.app b))
        (isZero_comp_left k h₁ (G.1.map (ε.trans.app b)))).of_iso
          (whiskerLeftIso _ (λ_ (G.1.map (ε.trans.app b))).symm)).of_iso (G.1.mapComp _ _))
  obtain ⟨g, f, hf⟩ := hφ G₀ hG₀
  let W := G.1.comp U
  let σ : U ⟶ W := q g ≫ preTransformation U f.hom ≫
    (assocTransformationInv U I W : U.comp (I.comp W) ⟶ (U.comp I).comp W) ≫
    postTransformation ε W ≫ (leftUnitTransformation W : (ModuleTwoFunctor.id B).comp W ⟶ W)
  let t : ModuleTwoFunctor.id B ⟶ G.1 := ε' ≫ postTransformation σ I ≫
    (assocTransformation G.1 U I : W.comp I ⟶ G.1.comp (U.comp I)) ≫
    preTransformation G.1 ε ≫
    (rightUnitTransformation G.1 : G.1.comp (ModuleTwoFunctor.id B) ⟶ G.1)
  refine ⟨InducedBicategory.mkHom t, fun ht => hf <| isZero_of_app_isZero fun m => ?_⟩
  -- every component of `σ` vanishes
  have hσ (b : N) : IsZero (σ.trans.app b) := by
    let e := ε.trans.app (G.1.obj b)
    let tail : I.map (σ.trans.app b) ≫ 𝟙 _ ≫ e ≫ 𝟙 _ ≅ I.map (σ.trans.app b) ≫ e :=
      whiskerLeftIso _ (λ_ _ ≪≫ ρ_ e)
    have h₁ : IsZero (ε'.trans.app b ≫ I.map (σ.trans.app b) ≫ e) :=
      (isZero_app_of_isZero ht b).of_iso (whiskerLeftIso _ tail.symm)
    have h₂ : IsZero (U.map (ε'.trans.app b) ≫ U.map (I.map (σ.trans.app b)) ≫ U.map e) :=
      (((U.mapFunctor _ _).map_isZero h₁).of_iso (U.mapComp _ _).symm).of_iso
        (whiskerLeftIso _ (U.mapComp _ _).symm)
    obtain ⟨v, hv, ⟨s⟩⟩ := hιε b
    have h₃ := isZero_of_isEquivalence_comp k hv ((isZero_of_retract (s.map (postcomp _
      (U.map (I.map (σ.trans.app b)) ≫ U.map e))) h₂).of_iso (α_ _ _ _).symm)
    let n : σ.trans.app b ≫ ι.trans.app (W.obj b) ≅
        ι.trans.app (U.obj b) ≫ U.map (I.map (σ.trans.app b)) :=
      ι.trans.naturality (σ.trans.app b)
    obtain ⟨z, ⟨η⟩, -⟩ := hιU (G.1.obj b)
    exact (isZero_comp_left k (h₃.of_iso
      ((α_ _ _ _).symm ≪≫ whiskerRightIso n _ ≪≫ α_ _ _ _)) z).of_iso
        ((ρ_ _).symm ≪≫ whiskerLeftIso _ η ≪≫ (α_ _ _ _).symm)
  -- so does every component of `f`
  let x := f.hom.trans.app (U.obj (I.obj m))
  let y := W.map (ε.trans.app (I.obj m))
  have h₁ : IsZero (x ≫ y) :=
    (isZero_of_isEquivalence_comp k (hq g (I.obj m)) (hσ (I.obj m))).of_iso
      (whiskerLeftIso x (λ_ _ ≪≫ ρ_ y).symm)
  let n : (φ g).1.map (ι.trans.app m) ≫ x ≅
      f.hom.trans.app m ≫ W.map (I.map (ι.trans.app m)) :=
    f.hom.trans.naturality (ι.trans.app m)
  have h₂ : IsZero (f.hom.trans.app m ≫ W.map (I.map (ι.trans.app m) ≫ ε.trans.app (I.obj m))) :=
    (isZero_comp_right k ((φ g).1.map (ι.trans.app m)) h₁).of_iso
      (whiskerLeftIso _ (W.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso n.symm y ≪≫
        α_ _ _ _)
  obtain ⟨z, ⟨η⟩, -⟩ := hιI m
  exact (isZero_comp_left k h₂ (W.map z)).of_iso ((ρ_ _).symm ≪≫ whiskerLeftIso _
    ((W.mapId (I.obj m)).symm ≪≫ W.map₂Iso η ≪≫ W.mapComp _ z) ≪≫ (α_ _ _ _).symm)

end Connected

end HigherFusion.Reduction

end
