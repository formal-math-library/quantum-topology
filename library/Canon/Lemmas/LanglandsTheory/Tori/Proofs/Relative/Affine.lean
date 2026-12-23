import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PointPushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.BundleComonad
import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.PerfectArtinInvariance
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.BaseChange
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Layout
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.Twist
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductPresentable

/-!
# Relative transforms over affine bases

Let the transform of a line bundle on `W × D` be an equivalence, `W` a perfect stack, and let `U`
be an affine prestack.  Arrows that are universal to the transform and couniversal stay so over
`U`, and those out of sheaves pulled back from `D` detect isomorphisms as `U × W ⟶ W` and
`U × D ⟶ D` are affine.  So the transform over `U` is an equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4; Ben-Zvi,
Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10 and 4.7.

## Main results

* `LanglandsTheory.hasPointwisePushforward_prodSnd`: pushforward along `W × E ⟶ E` is pointwise.
* `LanglandsTheory.isEquivalence_relativeKernel_affine`: the transform over an affine base.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W D U : Prestack k}

include hq in
/-- **Pushforward from a product with a perfect stack to the other factor is pointwise.** -/
theorem hasPointwisePushforward_prodSnd (hW : IsPerfectArtinStack W) (E : Prestack k) :
    HasPointwisePushforward (prod.snd W E) := by
  obtain ⟨G, adj, hG⟩ := exists_pushforward_toPoint hq W hW.2.1 hW.2.2
  exact hasPointwisePushforward_of_isSliceProduct hq (IsSliceProduct.of_isPullback_toPoint
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_points_prodSnd W E).flip W.property)
    (isPullback_dgPointsMap_of_points (t := prod.fst W E) (b := toPoint W) (s := toPoint E)
      (isPullback_points_prodFst W E) (toPoint_ext _ _))) adj hG

omit [Quasicategory (DGAlgebra k)] in
/-- The projection from a product with an affine prestack is affine. -/
theorem isAffineMorphism_dgPointsMap_prodSnd {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) (E : Prestack k) :
    IsAffineMorphism (dgPointsMap (prod.snd U E)) := by
  have := quasicategory_dgPoints (point k)
  have := quasicategory_dgPoints E
  exact (isAffineMorphism_dgPointsMap_of_isStronglyInitial (isEquivalence_toAnimated k)
    (isPerfectArtinStack_pointPrestack k).1.2.1 (toPoint U)
    (leftFibrations_dgPointsMap _ U.property)
    ⟨_, (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) U).isStronglyInitial_app
      hy⟩).of_isPullback
    (isPullback_dgPointsMap_of_points (t := prod.fst U E) (b := toPoint U) (s := toPoint E)
      (isPullback_points_prodFst U E) (toPoint_ext _ _))
    (leftFibrations_dgPointsMap _ E.property)

include hq in
/-- An arrow bijective on maps out of all sheaves pulled back along an affine left fibration is
invertible. -/
theorem isIso_of_bijective_sheafPullback {V : Prestack k} (j : U ⟶ V)
    (hj : SSet.leftFibrations (dgPointsMap j)) (ha : IsAffineMorphism (dgPointsMap j))
    {X Y : qcohHo.obj (op U)} (f : X ⟶ Y)
    (h : ∀ N, Function.Bijective fun g : (sheafPullback j).obj N ⟶ X => g ≫ f) : IsIso f := by
  have : Quasicategory (QCoh U : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq U)).property
  have : Quasicategory (QCoh V : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq V)).property
  obtain ⟨G, adj, -, hG⟩ := exists_adjunction_affine hq j hj ha
  let R : qcohHo.obj (op U) ⥤ qcohHo.obj (op V) := HoCat.functor G
  let E : sheafPullback j ⊣ R := adj.homotopyCategoryAdjunction
  exact @isIso_of_bijective_comp _ _ _ _ (sheafPullback j) R E hG.reflectsIsomorphisms_hoFunctor
    _ _ f h

include hq in
/-- A sheaf with the class of the pullback of a line bundle is a line bundle. -/
theorem isLineBundle_of_sheafClass_pullback {X Y : Prestack k} (f : X ⟶ Y)
    {K : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle Y K)
    {K' : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass K' = pullbackClass f (sheafClass K)) : IsLineBundle X K' := by
  have : Quasicategory (QCoh X : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq X)).property
  obtain ⟨e, he⟩ := exists_edge_of_sheafClass_eq hq (h.trans (pullbackClass_sheafClass f K))
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  exact (hK.pullback f).of_iso (@asIso _ _ _ _ _ this)

include hq in
/-- **Arrows of both kinds over an affine base**, out of the sheaves pulled back from `D`. -/
theorem exists_universal_arrow_affine (hW : IsPerfectArtinStack W)
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {T₀ : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
      (QCoh (prod W D) : SSet.{u + 1})}
    (hT₀ : (qcohMonoidal hq (prod W D)).IsTensorProduct T₀)
    {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle (prod W D) K)
    {T₁ : (QCoh (prod W (prod U D)) : SSet.{u + 1}) ⊗
        (QCoh (prod W (prod U D)) : SSet.{u + 1}) ⟶ (QCoh (prod W (prod U D)) : SSet.{u + 1})}
    (hT₁ : (qcohMonoidal hq (prod W (prod U D))).IsTensorProduct T₁)
    {K₁ : (QCoh (prod W (prod U D)) : SSet.{u + 1}) _⦋0⦌}
    (hK₁ : sheafClass K₁ = pullbackClass (prod.map (𝟙 W) (prod.snd U D)) (sheafClass K))
    {R₀ : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D)}
    (A₀ : sheafPullback (prod.snd W D) ⊣ R₀)
    [((sheafPullback (prod.fst W D) ⋙ twist T₀ K) ⋙ R₀).IsEquivalence]
    {R : qcohHo.obj (op (prod W (prod U D))) ⥤ qcohHo.obj (op (prod U D))}
    (A : sheafPullback (prod.snd W (prod U D)) ⊣ R) (M : qcohHo.obj (op W)) :
    let Z := ((sheafPullback (prod.fst W D) ⋙ twist T₀ K) ⋙ R₀).obj M
    ∃ θ : (sheafPullback (prod.snd W (prod U D))).obj ((sheafPullback (prod.snd U D)).obj Z) ⟶
        (sheafPullback (middleMap W U D) ⋙ twist T₁ K₁).obj
          ((sheafPullback (prod.snd U W)).obj M),
      (sheafPullback (middleMap W U D) ⋙ twist T₁ K₁).IsUniversalArrowTo θ ∧
        IsIso (A.homEquiv _ _ θ) := by
  intro Z
  have := isEquivalence_twist hq hT₀ hK
  have := isEquivalence_twist hq hT₁ (isLineBundle_of_sheafClass_pullback hq _ hK hK₁)
  let ρ := prod.map (𝟙 W) (prod.snd U D)
  have wq : middleMap W U D ≫ prod.snd U W = ρ ≫ prod.fst W D := by
    rw [prod.lift_snd, prod.map_fst, Category.comp_id]
  have sq : CategoryTheory.IsPullback (dgPointsMap (middleMap W U D)) (dgPointsMap ρ)
      (dgPointsMap (prod.snd U W)) (dgPointsMap (prod.fst W D)) :=
    (isPullback_dgPoints_of_bases (isPullback_points_prodFst W D)
      (isPullback_points_middleMap W U D) wq.symm (prod.map_snd _ _)).flip
  have wp : ρ ≫ prod.snd W D = prod.snd W (prod U D) ≫ prod.snd U D := prod.map_snd _ _
  have sp : CategoryTheory.IsPullback (dgPointsMap ρ) (dgPointsMap (prod.snd W (prod U D)))
      (dgPointsMap (prod.snd W D)) (dgPointsMap (prod.snd U D)) :=
    isPullback_dgPoints_of_bases (isPullback_points_prodSnd W D)
      (isPullback_points_prodSnd W (prod U D)) wp
      ((prod.map_fst _ _).trans (Category.comp_id _))
  obtain ⟨-, -, -, hσ, -⟩ := exists_affinePushforward _ (leftFibrations_dgPointsMap_prodSnd U W)
    (isAffineMorphism_dgPointsMap_prodSnd hy W)
    (underlyingQCat (qcohMonoidal hq W)).property
    (underlyingQCat (qcohMonoidal hq (prod U W))).property
  obtain ⟨c⟩ := nonempty_twist_comp_sheafPullback_iso hq ρ hT₀ hT₁ hK₁
  let θ₀ := (A₀.homEquiv Z ((sheafPullback (prod.fst W D) ⋙ twist T₀ K).obj M)).symm (𝟙 Z)
  have hθ₀ : IsIso (A₀.homEquiv _ _ θ₀) := by
    rw [Equiv.apply_symm_apply]
    exact inferInstanceAs (IsIso (𝟙 Z))
  have hu : (sheafPullback (prod.fst W D) ⋙ twist T₀ K).IsUniversalArrowTo θ₀ :=
    (universal_iff_isIso_of_isEquivalence A₀ θ₀).2 hθ₀
  refine ⟨(eqToIso (sheafPullback_square wp)).inv.app Z ≫
    (sheafPullback ρ).map θ₀ ≫
      (squareIso (sheafPullback_square wq).symm c).hom.app _, ?_,
    isIso_homEquiv_push (hasPointwisePushforward_prodSnd hq hW D)
      (leftFibrations_dgPointsMap_prodSnd U D) sp wp A₀ A θ₀ hθ₀ _⟩
  refine (Functor.IsUniversalArrowTo.precomp_iff _ _).2 ?_
  exact isUniversalArrowTo_push_comp_equivalence (sheafPullback_square wq).symm c
    (fun X N η hη => isUniversalArrowTo_push_of_pointwise hσ
      (leftFibrations_dgPointsMap _ (leftFibrations_points_prodFst W D)) sq wq hη) θ₀ hu

variable (hW : IsPerfectArtinStack W) {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌}
  (hK : IsLineBundle (prod W D) K)
  {S₀ : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
  (adj₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S₀)
  {T₀ : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
    (QCoh (prod W D) : SSet.{u + 1})}
  (hT₀ : (qcohMonoidal hq (prod W D)).IsTensorProduct T₀)
  (hΦ : InfinityCat.IsEquivalence (X := (QCoh W : SSet.{u + 1})) (Y := (QCoh D : SSet.{u + 1}))
    (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T₀) ≫ S₀.hom))

omit [Quasicategory (DGAlgebra k)] in
/-- The functor of a kernel on homotopy categories, in parts. -/
theorem hoFunctor_map_kernel {A B X : Prestack k} (f : A ⟶ X)
    (T : (QCoh A : SSet.{u + 1}) ⊗ (QCoh A : SSet.{u + 1}) ⟶ (QCoh A : SSet.{u + 1}))
    (L : (QCoh A : SSet.{u + 1}) _⦋0⦌)
    (S : (QCoh A : SSet.{u + 1}) ⟶ (QCoh B : SSet.{u + 1})) :
    (hoFunctor.map (underlyingPullback f ≫ (lift (𝟙 _) (SSet.const L) ≫ T) ≫ S)).toFunctor =
      (sheafPullback f ⋙ twist T L) ⋙ (hoFunctor.map S).toFunctor := by
  rw [hoFunctor.map_comp, hoFunctor.map_comp]
  rfl

include hW hK hT₀ adj₀ hΦ in
/-- **The transform over an affine base is an equivalence.** -/
theorem isEquivalence_relativeKernel_affine {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y)
    {S : underlyingQCat (qcohMonoidal hq (prod W (prod U D))) ⟶
      underlyingQCat (qcohMonoidal hq (prod U D))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod U D))
      (D := qcohMonoidal hq (prod W (prod U D)))
      (isSymMonFunctor_pullback hq (prod.snd W (prod U D)))) S)
    (hS : SSet.PreservesSmallColimits.{u} S.hom)
    {T₁ : (QCoh (prod W (prod U D)) : SSet.{u + 1}) ⊗
        (QCoh (prod W (prod U D)) : SSet.{u + 1}) ⟶ (QCoh (prod W (prod U D)) : SSet.{u + 1})}
    (hT₁ : (qcohMonoidal hq (prod W (prod U D))).IsTensorProduct T₁)
    {K₁ : (QCoh (prod W (prod U D)) : SSet.{u + 1}) _⦋0⦌}
    (hK₁ : sheafClass K₁ = pullbackClass (prod.map (𝟙 W) (prod.snd U D)) (sheafClass K)) :
    ((sheafPullback (middleMap W U D) ⋙ twist T₁ K₁) ⋙ HoCat.functor S).IsEquivalence := by
  have hQ : ∀ X : Prestack k, Quasicategory (QCoh X : SSet.{u + 1}) :=
    fun X => (underlyingQCat (qcohMonoidal hq X)).property
  have := hQ W
  have := hQ D
  have := hQ (prod U W)
  have := hQ (prod U D)
  have := hQ (prod W D)
  have := hQ (prod W (prod U D))
  have hL : IsLineBundle (prod W (prod U D)) K₁ :=
    isLineBundle_of_sheafClass_pullback hq _ hK hK₁
  have := isEquivalence_twist hq hT₀ hK
  have := isEquivalence_twist hq hT₁ hL
  -- the absolute correspondence
  let p := sheafPullback (prod.snd W D)
  let R₀ : qcohHo.obj (op (prod W D)) ⥤ qcohHo.obj (op D) := HoCat.functor S₀
  let R : qcohHo.obj (op (prod W (prod U D))) ⥤ qcohHo.obj (op (prod U D)) := HoCat.functor S
  let A₀ : p ⊣ R₀ := adj₀.homotopyCategoryAdjunction
  let A : sheafPullback (prod.snd W (prod U D)) ⊣ R :=
    adj.homotopyCategoryAdjunction
  have hΦ₀ : ((sheafPullback (prod.fst W D) ⋙ twist T₀ K) ⋙ R₀).IsEquivalence := by
    have h := isEquivalence_hoFunctor_map hΦ
    rw [hoFunctor_map_kernel] at h
    exact h
  choose θ hθ hθ' using exists_universal_arrow_affine hq hW hy hT₀ hK hT₁ hK₁ A₀ A
  -- left adjointness
  have hU : IsPerfectArtinStack U := isPerfectArtinStack_of_isStronglyInitial hy
  have hUW := (isPerfectArtinStack_prod hU hW).2.1.isPresentable
  have hD : InfinityCat.IsPresentable.{u} (QCoh D : SSet.{u + 1}) :=
    hΦ.isPresentable_iff.1 hW.2.1.isPresentable
  obtain ⟨hUD₀, hUD⟩ := exists_isPresentable_qcoh_prod hU hD
  obtain ⟨-, K', -, hK'⟩ := isLineBundle_iff_sheafClass.1 hL
  obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 hK'
  let F₁ : underlyingQCat (qcohMonoidal hq (prod U W)) ⟶
      underlyingQCat (qcohMonoidal hq (prod U D)) :=
    ObjectProperty.homMk (underlyingPullback (middleMap W U D) ≫
      (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S.hom)
  have hF₁ : SSet.PreservesSmallColimits.{u} F₁.hom :=
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field _)
      (PresentableObj.preservesSmallColimits_comp
        (LanglandsSpectral.RankOne.isEquivalence_tensor_const
          (C := qcohMonoidal hq (prod W (prod U D))) hT₁ e).preservesSmallColimits hS)
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (prod U W))).obj := hQ _
  have : Quasicategory (underlyingQCat (qcohMonoidal hq (prod U D))).obj := hQ _
  obtain ⟨G, ⟨adj₁⟩⟩ := exists_adjunction_of_overObjects F₁ (exists_isStronglyFinal_overObjects
    hUW (hasSmallFillers_of_locallySmall hUD.2.1) F₁.hom
    ((preservesSmallColimits_iff _).1 hF₁))
  have : ((sheafPullback (middleMap W U D) ⋙ twist T₁ K₁) ⋙ R).IsLeftAdjoint := by
    have h : (hoFunctor.map F₁.hom).toFunctor.IsLeftAdjoint :=
      ⟨_, ⟨adj₁.homotopyCategoryAdjunction⟩⟩
    rw [show F₁.hom = underlyingPullback (middleMap W U D) ≫
      (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S.hom from rfl, hoFunctor_map_kernel] at h
    exact h
  change ((sheafPullback (middleMap W U D) ⋙ twist T₁ K₁) ⋙ R).IsEquivalence
  refine isEquivalence_of_detecting_arrows A θ hθ hθ'
    (fun f hf => isIso_of_bijective_sheafPullback hq (prod.snd U W)
      (leftFibrations_dgPointsMap_prodSnd U W) (isAffineMorphism_dgPointsMap_prodSnd hy W) f hf)
    fun f hf => isIso_of_bijective_sheafPullback hq (prod.snd U D)
      (leftFibrations_dgPointsMap_prodSnd U D) (isAffineMorphism_dgPointsMap_prodSnd hy D) f
      fun Z => ?_
  let F := (sheafPullback (prod.fst W D) ⋙ twist T₀ K) ⋙ R₀
  exact bijective_comp_of_iso ((sheafPullback (prod.snd U D)).mapIso (F.objObjPreimageIso Z)) f
    (hf (F.objPreimage Z))

end LanglandsTheory
