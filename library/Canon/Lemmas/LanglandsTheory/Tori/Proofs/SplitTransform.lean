import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.PicardPowers
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.KernelTransfer
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RankInputs
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RankOneKernel
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.EveryBase
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.SplitTransformStep
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.TransformCoefficient
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.PointUnit

/-!
# The transform of a split torus

For a split torus of rank `r` some line bundle on the product of the local systems on a curve with
the de Rham prestack of the `r`-th power of the Picard stack is trivial at the trivial bundles and
makes `M ↦ p_*(q^* M ⊗ P)` an equivalence from sheaves on the local systems to crystals on the
power of the Picard stack.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4; Laumon,
*Transformation de Fourier généralisée*, Theorem 3.2.1.

## Main results

* `LanglandsTheory.exists_kernel_splitModel`: the induction on the rank;
* `LanglandsTheory.exists_kernel_isEquivalence_splitTorus`: the transform.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat ClassicalLanglands
open LanglandsStatement LanglandsStatement.RankOne LanglandsSpectral
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u}

variable [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [Quasicategory (DGAlgebra k)] [IsAlgClosed k] in
/-- Isomorphic groups have local systems with the same sheaves. -/
theorem exists_isEquivalence_underlyingPullback_localSystems
    (X : Over (Spec (CommRingCat.of k))) {H H' : Type u} [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] {BG Y : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} {θ : classifyingPoints k H' ⟶ Y.obj}
    (hη : IsClassifyingStack k H η) (hθ : IsClassifyingStack k H' θ) (e : H ≃ₐc[k] H') :
    ∃ π : localSystems X BG ⟶ localSystems X Y,
      InfinityCat.IsEquivalence (underlyingPullback π) := by
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (hθ.2.2 BG.obj BG.property hη.2.1) BG.property (classifyingPointsMap (e : H →ₐc[k] H') ≫ η)
  obtain ⟨g, h₁, h₂⟩ := exists_inverse_of_isInducedClassifyingMap
    (f := (ObjectProperty.homMk f₀ : Y ⟶ BG)) hη hθ (π := (e : H →ₐc[k] H')) e.bijective hf
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact ⟨localSystemsMap X g,
    isEquivalence_underlyingPullback_of_isEquivalence _ (isEquivalence_localSystemsMap X h₂ h₁)⟩

omit [IsAlgClosed k] in
/-- The relative transform of a kernel whose transforms are equivalences is one. -/
theorem isEquivalence_relativeKernel_of_forall (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {W D : Prestack k} (hW : IsPerfectArtinStack W) (w : point k ⟶ W)
    {K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle (prod W D) K)
    (hΦ : ∀ {G : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
      (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
        (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) G)
      {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
        (QCoh (prod W D) : SSet.{u + 1})}
      (_ : (qcohMonoidal hq (prod W D)).IsTensorProduct T),
      InfinityCat.IsEquivalence (X := (QCoh W : SSet.{u + 1})) (Y := (QCoh D : SSet.{u + 1}))
        (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ G.hom))
    (T : Prestack k) {S : underlyingQCat (qcohMonoidal hq (prod W (prod T D))) ⟶
      underlyingQCat (qcohMonoidal hq (prod T D))}
    (adj : InfinityCat.Adjunction (underlyingFunctor
      (C := qcohMonoidal hq (prod T D)) (D := qcohMonoidal hq (prod W (prod T D)))
      (isSymMonFunctor_pullback hq (prod.snd W (prod T D)))) S)
    {T₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⊗
        (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⟶
      (QCoh (prod W (prod T D)) : SSet.{u + 1})}
    (hT₁ : (qcohMonoidal hq (prod W (prod T D))).IsTensorProduct T₁)
    (K₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) _⦋0⦌)
    (hK₁ : sheafClass K₁ = pullbackClass (prod.map (𝟙 W) (prod.snd T D)) (sheafClass K)) :
    InfinityCat.IsEquivalence (X := (QCoh (prod T W) : SSet.{u + 1}))
      (Y := (QCoh (prod T D) : SSet.{u + 1}))
      (underlyingPullback (middleMap W T D) ≫ (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S.hom) := by
  obtain ⟨S₀, adj₀, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  obtain ⟨T₀, hT₀⟩ := FoundationalLemmas.exists_isTensorProduct (qcohMonoidal hq (prod W D))
  exact isEquivalence_relativeKernel hq hW w hK adj₀ hT₀ (hΦ adj₀ hT₀) T hT₁ hK₁ adj

omit [IsSmoothProjectiveCurve X.hom] in
/-- A model of each rank: some classifying stack of a split torus of rank `s` has a kernel on its
local systems times the power of the Picard stack that is trivial at the given points and gives an
equivalence. -/
theorem exists_kernel_splitModel (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (hW₁ : IsPerfectArtinStack (localSystems X Z))
    {P₁ : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hP₁ : IsLineBundle _ P₁) {q₁ : point k ⟶ (picardPrestack X).deRham}
    (hq₁ : pullbackClass (prod.lift (𝟙 _) (toPoint (localSystems X Z) ≫ q₁)) (sheafClass P₁) = 1)
    (hΦ₁ : ∀ {G : underlyingQCat (qcohMonoidal hq (prod (localSystems X Z)
          (picardPrestack X).deRham)) ⟶ underlyingQCat (qcohMonoidal hq (picardPrestack X).deRham)}
        (_ : InfinityCat.Adjunction (underlyingFunctor
          (C := qcohMonoidal hq (picardPrestack X).deRham)
          (D := qcohMonoidal hq (prod (localSystems X Z) (picardPrestack X).deRham))
          (isSymMonFunctor_pullback hq (prod.snd _ _))) G)
        {T : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) ⊗
            (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) ⟶
          (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1})}
        (_ : (qcohMonoidal hq (prod (localSystems X Z)
          (picardPrestack X).deRham)).IsTensorProduct T),
        InfinityCat.IsEquivalence (underlyingPullback (prod.fst _ _) ≫
          (lift (𝟙 _) (SSet.const P₁) ≫ T) ≫ G.hom))
    (s : ℕ) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : M ≃+ (Fin s → ℤ)) (Y : Prestack k)
    (θ : classifyingPoints k (AddMonoidAlgebra k M) ⟶ Y.obj),
    IsClassifyingStack k (AddMonoidAlgebra k M) θ ∧ IsPerfectArtinStack (localSystems X Y) ∧
    ∃ P : (QCoh (prod (localSystems X Y) (picardPower X s).deRham) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle _ P ∧
      pullbackClass (prod.lift (𝟙 _) (toPoint (localSystems X Y) ≫ picardPowerPoint q₁ s))
        (sheafClass P) = 1 ∧
      ∀ {S : underlyingQCat (qcohMonoidal hq (prod (localSystems X Y)
            (picardPower X s).deRham)) ⟶
          underlyingQCat (qcohMonoidal hq (picardPower X s).deRham)}
        (_ : InfinityCat.Adjunction (underlyingFunctor
          (C := qcohMonoidal hq (picardPower X s).deRham)
          (D := qcohMonoidal hq (prod (localSystems X Y) (picardPower X s).deRham))
          (isSymMonFunctor_pullback hq (prod.snd _ _))) S)
        {T : (QCoh (prod (localSystems X Y) (picardPower X s).deRham) : SSet.{u + 1}) ⊗
            (QCoh (prod (localSystems X Y) (picardPower X s).deRham) : SSet.{u + 1}) ⟶
          (QCoh (prod (localSystems X Y) (picardPower X s).deRham) : SSet.{u + 1})}
        (_ : (qcohMonoidal hq (prod (localSystems X Y)
          (picardPower X s).deRham)).IsTensorProduct T),
        InfinityCat.IsEquivalence (underlyingPullback (prod.fst _ _) ≫
          (lift (𝟙 _) (SSet.const P) ≫ T) ≫ S.hom) := by
  induction s with
  | zero =>
    obtain ⟨θ, hθ⟩ := exists_isClassifyingStack_point (k := k)
      (H := AddMonoidAlgebra k (Fin 0 → ℤ)) fun R => ⟨fun p p' => Units.ext
        (WithConv.ofConv_injective (AddMonoidAlgebra.algHom_ext (fun n => by
          rw [show n = 0 from Subsingleton.elim _ _, ← AddMonoidAlgebra.one_def, map_one,
            map_one]) (Subsingleton.elim _ _)))⟩
    have : IsIso (toPoint (localSystems X (point k))) :=
      toPoint_ext (localSystemsPointIso X).hom (toPoint _) ▸ (localSystemsPointIso X).isIso_hom
    have := isIso_toPoint_picardPower_zero X
    obtain ⟨P, hP, hPq, hΦ⟩ := exists_kernel_of_isIso_toPoint hq
      (localSystems X (point k)) (picardPower X 0).deRham
    exact ⟨_, inferInstance, AddEquiv.refl _, _, θ, hθ, isPerfectArtinStack_of_iso
      (localSystemsPointIso X).symm (isPerfectArtinStack_pointPrestack k), P, hP, hPq, hΦ⟩
  | succ s ih =>
    obtain ⟨M, _, eM, Y, θ, hθ, hW₂, P₂, hP₂, hq₂, hΦ₂⟩ := ih
    obtain ⟨eG⟩ := exists_affineGroupFunctor_prod_iso k ℤ M
    obtain ⟨θ', hθ'⟩ := exists_isClassifyingStack_prod hζ hθ eG
    obtain ⟨-, w₁, -⟩ := exists_trivialLocalSystem X ζ
    obtain ⟨-, w₂, -⟩ := exists_trivialLocalSystem X θ
    have := isIso_deRhamProdComparison (picardPrestack X) (picardPower X s)
    obtain ⟨P, hP, -, hPq, hΦ⟩ := exists_kernel_productStep hq hW₁ hW₂ hP₁ hP₂ hq₁ hq₂
      (isEquivalence_relativeKernel_of_forall hq hW₁ w₁ hP₁ hΦ₁ (localSystems X Y))
      (isEquivalence_relativeKernel_of_forall hq hW₂ w₂ hP₂ hΦ₂ (picardPrestack X).deRham)
      (localSystemsProdIso X Z Y).hom
      (deRhamProdComparison (picardPrestack X) (picardPower X s))
      (q' := picardPowerPoint q₁ (s + 1))
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))
    exact ⟨ℤ × M, inferInstance,
      (AddEquiv.prodCongr (AddEquiv.refl ℤ) eM).trans
        (Fin.consLinearEquiv ℤ fun _ : Fin (s + 1) => ℤ).toAddEquiv,
      _, θ', hθ', isPerfectArtinStack_of_iso (localSystemsProdIso X Z Y).symm
        (isPerfectArtinStack_prod hW₁ hW₂), P, hP, hPq, hΦ⟩

/-- **The transform of a split torus is an equivalence.** -/
theorem exists_kernel_isEquivalence_splitTorus (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L)
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    {G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory} (hG : ∀ z, classAt G z = 1)
    (r : ℕ) {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) :
    let W := localSystems X BG
    let D := (picardPower X r).deRham
    IsPerfectArtinStack W ∧
    ∃ P : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌, IsLineBundle (prod W D) P ∧
      pullbackClass (prod.lift (𝟙 W) (toPoint W ≫
        picardPowerPoint (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap G) r))
          (sheafClass P) = 1 ∧
      ∀ {S : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
        (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
          (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S)
        {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
          (QCoh (prod W D) : SSet.{u + 1})}
        (_ : (qcohMonoidal hq (prod W D)).IsTensorProduct T),
        InfinityCat.IsEquivalence (X := (QCoh W : SSet.{u + 1})) (Y := (QCoh D : SSet.{u + 1}))
          (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const P) ≫ T) ≫ S.hom) := by
  intro W D
  let q₁ := BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap G
  obtain ⟨hW₁, -, P₁, hP₁, hΦ₁⟩ := exists_kernel_isEquivalence_rankOne hq hζ hL ha hm
  have hq₁ := pullbackClass_unitPoint_eq_one hm hG hP₁
  -- to the given classifying stack
  obtain ⟨M, _, eM, Y, θ, hθ, hY, P, hP, hPq, hΦ⟩ :=
    exists_kernel_splitModel hq hζ hW₁ hP₁.1 hq₁ hΦ₁ r
  have hW : IsPerfectArtinStack W := isPerfectArtinStack_localSystems_splitTorus X hη e
  refine ⟨hW, ?_⟩
  let e' : H ≃ₐc[k] AddMonoidAlgebra k M :=
    e.trans (BialgEquiv.ofBijective (AddMonoidAlgebra.mapDomainBialgHom k eM.symm.toAddMonoidHom)
      ⟨AddMonoidAlgebra.mapDomain_injective eM.symm.injective,
        fun y => ⟨AddMonoidAlgebra.mapDomain eM y, by
          induction y using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add _ _ h h' => rw [AddMonoidAlgebra.mapDomain_add, map_add, h, h']
          | single c b => simp⟩⟩)
  obtain ⟨π, hπ⟩ := exists_isEquivalence_underlyingPullback_localSystems X hη hθ e'
  let P' := (underlyingPullback (prod.map π (𝟙 D))).app (op ⦋0⦌) P
  have hP' : sheafClass P' = pullbackClass (prod.map π (𝟙 D)) (sheafClass P) :=
    (pullbackClass_sheafClass _ _).symm
  refine ⟨P', hP.pullback _, ?_, fun {S'} adj' {T'} hT' => ?_⟩
  · rw [hP', pullbackClass_pullbackClass, prod.lift_map, Category.id_comp, Category.comp_id]
    exact ProductKernel.pullbackClass_lift_const hPq _ _ rfl
  · obtain ⟨S, adjS, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hY D
    obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq (prod (localSystems X Y) D))
    exact (Tori.isEquivalence_kernel_pullback_iff hq π hπ (𝟙 D)
      (isEquivalence_underlyingPullback_of_isIso hq (𝟙 D)) adjS hT hP hW hY adj' hT' P' hP').2
      (hΦ adjS hT)

end LanglandsTheory

end
