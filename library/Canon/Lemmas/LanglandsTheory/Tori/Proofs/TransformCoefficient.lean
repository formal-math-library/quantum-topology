import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.ConstantFunctionsOfKernel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TopAssembly
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TransformSheaves
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedKernel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.WeightShape
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.DegreeAtlas
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.Proofs.AtlasClasses
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeWeight
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareWeights

/-!
# The transform in rank one read at the trivial line bundle

A Poincaré bundle is trivial on the local systems times the trivial line bundle, so by base change
the transform in rank one followed by pullback to that point of `Pic_dR` is global sections on the
stack of local systems.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, Section 1.4.

## Main results

* `LanglandsTheory.pullbackClass_unitPoint_eq_one`: Poincaré bundles are trivial at trivial bundles.
* `LanglandsTheory.areNaturallyEquivalent_kernel_pullback_point`: base change for a kernel.
* `LanglandsTheory.areNaturallyEquivalent_fourierTransform_pullback_point`: the transform there.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
open LanglandsStatement LanglandsStatement.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.Prestack (sheafClass pullbackClass SheafClasses)
open AlgebraicGeometry.Scheme.LineClass (along)

noncomputable section

namespace LanglandsTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- The trivial bundle gives a family over `Spec k` with trivial classes that is trivialised along
every point. -/
theorem exists_trivialFamily :
    ∃ G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory, (∀ z, classAt G z = 1) ∧
      ∀ (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) z,
        LanglandsSpectral.RK1.IsTrivialised
          ((LanglandsSpectral.RK1.evaluationAt x).obj (G.obj z)) := by
  let O : (X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.LineBundle :=
    ⟨SheafOfModules.unit _, Scheme.Modules.isInvertible_unit _⟩
  refine ⟨LanglandsSpectral.RK1.familyAtlas O, fun z => ?_, fun x z =>
    LanglandsSpectral.RK1.isTrivialised_familyAtlas x (Scheme.Modules.pullbackUnitIso _) z⟩
  have : pointClass ((LanglandsSpectral.RK1.familyAtlas O).obj z) = 1 :=
    Scheme.LineClass.mk_eq_one_iff.2
      ⟨(LanglandsSpectral.RK1.familyAtlas_bundle O z).some ≪≫
        Scheme.Modules.pullbackUnitIso _⟩
  rw [classAt, this, Scheme.LineClass.along_one]

/-- **Poincaré bundles are trivial at a trivial line bundle**: on the product of the local systems
with the point of `Pic_dR` of a family over `Spec k` with trivial classes every Poincaré bundle has
the class of the unit. -/
theorem pullbackClass_unitPoint_eq_one
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    {G : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory} (hG : ∀ z, classAt G z = 1) :
    ∀ {Z : Prestack k} {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
      {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
      {P : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
        SSet.{u + 1}) _⦋0⦌}, HasPoincareLaws L a m P →
      pullbackClass (Prestack.prod.lift (𝟙 (localSystems X Z))
        (Prestack.toPoint (localSystems X Z) ≫ BasePoint.baseSection k ≫
          ClassicalPrestack.deRhamMap G)) (sheafClass P) = 1 := by
  obtain ⟨x₀⟩ := LanglandsSpectral.RK1.nonempty_rationalPoint X
  let V := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X := x₀
  obtain ⟨G₀, hG₀, htr⟩ := exists_trivialFamily (X := X)
  let B : (schemePrestack V).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
    ClassicalPrestack.prodLift G G
  have h₁ : B.comp (picardSquareFst X) = G := ClassicalPrestack.prodLift_comp_fiberProductFst _ _
  have h₂ : B.comp (picardSquareSnd X) = G := ClassicalPrestack.prodLift_comp_fiberProductSnd _ _
  have hc : ∀ z, classAt (B.comp m) z = classAt G z := fun z => by
    rw [classAt_comp, classAt_tensor hm, Scheme.LineClass.along_mul, ← classAt_comp,
      ← classAt_comp, h₁, h₂, hG, one_mul]
  intro Z L a P hP
  let S := localSystems X Z
  have : IsReduced V.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of k)))
  have : CompactSpace V.left := inferInstanceAs (CompactSpace (Spec (CommRingCat.of k)))
  have : IsSeparated V.hom := inferInstanceAs (IsSeparated (𝟙 (Spec (CommRingCat.of k))))
  have key : ∀ G' : (schemePrestack V).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      (∀ z, classAt G' z = 1) →
      pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap G')) (sheafClass P) =
        pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap G₀))
          (sheafClass P) :=
    fun G' h => LanglandsSpectral.RK1.pullbackClass_eq_of_classAt_eq (G := G') (G' := G₀)
      (x := x) (fun z _ => (h z).trans (hG₀ z).symm)
      (htr x) (S := S) (sheafClass P)
  replace key := (key (B.comp m) fun z => (hc z).trans (hG z)).trans (key G hG).symm
  let s : S ⟶ (schemePrestack V).deRham := Prestack.toPoint S ≫ BasePoint.baseSection k
  let c := fun F : (schemePrestack V).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory =>
    pullbackClass (Prestack.prod.lift (𝟙 S) (s ≫ ClassicalPrestack.deRhamMap F)) (sheafClass P)
  have hl : ∀ F, Prestack.prod.lift (𝟙 S) s ≫
      Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap F) =
        Prestack.prod.lift (𝟙 S) (s ≫ (ClassicalPrestack.deRhamMap F :
          (schemePrestack V).deRham ⟶ (picardPrestack X).deRham)) := fun F => by
    rw [Prestack.prod.lift_map, Category.comp_id]
  have hmG : c (B.comp m) = c G := by
    have := congrArg (pullbackClass (Prestack.prod.lift (𝟙 S) s)) key
    rwa [Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_pullbackClass, hl, hl] at this
  have hF : ∀ F : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      familyClass (Prestack.isSymmetricMonoidal_qcoh S) (𝟙 S) P
          ((s ≫ ClassicalPrestack.deRhamMap B) ≫ ClassicalPrestack.deRhamMap F) =
        c (B.comp F) := fun F =>
    (Prestack.pullbackClass_sheafClass _ _).symm.trans (congrArg
      (fun t => pullbackClass (Prestack.prod.lift (𝟙 S) t) (sheafClass P))
      ((Category.assoc _ _ _).trans
        (congrArg (s ≫ ·) (ClassicalPrestack.deRhamMap_comp B F).symm)))
  have hmul := (hF m).symm.trans ((hP.toSkeleton_familyValue_mul
    (Prestack.isSymmetricMonoidal_qcoh S) (𝟙 S) (s ≫ ClassicalPrestack.deRhamMap B)).trans
      (congrArg₂ (· * ·) (hF (picardSquareFst X)) (hF (picardSquareSnd X))))
  rw [h₁, h₂, hmG] at hmul
  have hu : IsUnit (c G) := (LanglandsSpectral.RK1.isUnit_sheafClass hP.1).map _
  have : c G = 1 := hu.mul_left_cancel (hmul.symm.trans (mul_one _).symm)
  exact (congrArg (fun t => pullbackClass (Prestack.prod.lift (𝟙 S) t) (sheafClass P))
    (Category.assoc _ _ _)).symm.trans this

omit [IsAlgClosed k] in
/-- **A transform with kernel trivial along a point is global sections there**: pullback to a
perfect stack times `D`, product with the kernel and pushforward to `D`, followed by pullback along
`q`, is the right adjoint of pullback from the point. -/
theorem areNaturallyEquivalent_kernel_pullback_point [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W D : Prestack k}
    (hW : Prestack.IsPerfectArtinStack W) (q : Prestack.point k ⟶ D)
    {G : underlyingQCat (Prestack.qcohMonoidal hq (Prestack.prod W D)) ⟶
      underlyingQCat (Prestack.qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := Prestack.qcohMonoidal hq D)
      (D := Prestack.qcohMonoidal hq (Prestack.prod W D))
      (Prestack.isSymMonFunctor_pullback hq (Prestack.prod.snd W D))) G)
    {T : (Prestack.QCoh (Prestack.prod W D) : SSet.{u + 1}) ⊗
        (Prestack.QCoh (Prestack.prod W D) : SSet.{u + 1}) ⟶
      (Prestack.QCoh (Prestack.prod W D) : SSet.{u + 1})}
    (hT : (Prestack.qcohMonoidal hq (Prestack.prod W D)).IsTensorProduct T)
    {K : (Prestack.QCoh (Prestack.prod W D) : SSet.{u + 1}) _⦋0⦌}
    (hK : pullbackClass (Prestack.prod.lift (𝟙 W) (Prestack.toPoint W ≫ q)) (sheafClass K) = 1)
    {S : underlyingQCat (Prestack.qcohMonoidal hq W) ⟶
      underlyingQCat (Prestack.qcohMonoidal hq (Prestack.point k))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor
      (C := Prestack.qcohMonoidal hq (Prestack.point k)) (D := Prestack.qcohMonoidal hq W)
      (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint W))) S) :
    AreNaturallyEquivalent (Prestack.underlyingPullback (Prestack.prod.fst W D) ≫
      (lift (𝟙 _) (SSet.const K) ≫ T) ≫ G.hom ≫ Prestack.underlyingPullback q) S.hom := by
  have hQ : ∀ U : Prestack k, Quasicategory (Prestack.QCoh U : SSet.{u + 1}) :=
    fun U => (underlyingQCat (Prestack.qcohMonoidal hq U)).property
  have := hQ W
  have := hQ (Prestack.point k)
  have := hQ (Prestack.prod W D)
  let E := Prestack.prod W (Prestack.point k)
  have := hQ E
  let M : E ⟶ Prestack.prod W D := Prestack.prod.map (𝟙 W) q
  let p : E ⟶ W := Prestack.prod.fst W (Prestack.point k)
  have hM : M = p ≫ Prestack.prod.lift (𝟙 W) (Prestack.toPoint W ≫ q) := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Prestack.prod.map_fst, Category.assoc, Prestack.prod.lift_fst]
    · rw [Prestack.prod.map_snd, Category.assoc, Prestack.prod.lift_snd, ← Category.assoc,
        Prestack.toPoint_ext (p ≫ Prestack.toPoint W) (Prestack.prod.snd W (Prestack.point k))]
  obtain ⟨G', adj', -⟩ :=
    Prestack.exists_cocontinuous_pushforward_prodSnd hq hW (Prestack.point k)
  have h₁ := Prestack.areNaturallyEquivalent_pullback_prodSnd hq hW q adj adj'
  obtain ⟨TE, hTE⟩ := Operators.exists_tensorProduct (Prestack.qcohMonoidal hq E)
  have hK' : sheafClass ((Prestack.underlyingPullback M).app (op ⦋0⦌) K) = 1 := by
    rw [← Prestack.pullbackClass_sheafClass, hM, ← Prestack.pullbackClass_pullbackClass, hK,
      map_one]
  have h₂ : AreNaturallyEquivalent
      ((lift (𝟙 _) (SSet.const K) ≫ T) ≫ Prestack.underlyingPullback M)
      (Prestack.underlyingPullback M) := by
    have := (LanglandsSpectral.RK1.areNaturallyEquivalent_pullback_tensor_const hq M K hT
      hTE).symm.trans ((LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_eq_one hq hK'
        hTE).comp_left (Prestack.underlyingPullback M))
    rwa [Category.comp_id] at this
  have hfst : Prestack.underlyingPullback (Prestack.prod.fst W D) ≫
      Prestack.underlyingPullback M = Prestack.underlyingPullback p := by
    rw [← Prestack.underlyingPullback_comp, Prestack.prod.map_fst, Category.comp_id]
  have h₃ := ((h₁.comp_left (lift (𝟙 _) (SSet.const K) ≫ T)).trans
    (by simpa only [Category.assoc] using h₂.comp_right G'.hom)).comp_left
      (Prestack.underlyingPullback (Prestack.prod.fst W D))
  rw [← Category.assoc (Prestack.underlyingPullback (Prestack.prod.fst W D))
    (Prestack.underlyingPullback M), hfst] at h₃
  refine h₃.trans ?_
  let j : W ⟶ E := Prestack.prod.lift (𝟙 W) (Prestack.toPoint W)
  have hpj : p ≫ j = 𝟙 E := Prestack.prod.hom_ext
    (by rw [Category.assoc, Prestack.prod.lift_fst, Category.comp_id, Category.id_comp])
    (Prestack.toPoint_ext _ _)
  have : IsIso (Prestack.underlyingPullback p) := ⟨Prestack.underlyingPullback j,
    by rw [← Prestack.underlyingPullback_comp, Prestack.prod.lift_fst,
      Prestack.underlyingPullback_id],
    by rw [← Prestack.underlyingPullback_comp, hpj, Prestack.underlyingPullback_id]⟩
  obtain ⟨S', ⟨adjS'⟩, hS'⟩ := exists_rightAdjoint_square
    (underlyingFunctor (C := Prestack.qcohMonoidal hq (Prestack.point k))
      (D := Prestack.qcohMonoidal hq W)
      (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint W))) adj'
    (ΦC := 𝟙 _) (ΦD := ObjectProperty.homMk (Prestack.underlyingPullback p))
    (isEquivalence_of_isIso (𝟙 (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})))
    (isEquivalence_of_isIso (Prestack.underlyingPullback p)) (by
      change AreNaturallyEquivalent
        (Prestack.underlyingPullback (Prestack.toPoint W) ≫ Prestack.underlyingPullback p)
        (𝟙 _ ≫ Prestack.underlyingPullback (Prestack.prod.snd W (Prestack.point k)))
      rw [Category.id_comp, ← Prestack.underlyingPullback_comp,
        Prestack.toPoint_ext (p ≫ Prestack.toPoint W) (Prestack.prod.snd W (Prestack.point k))]
      exact areNaturallyEquivalent_refl _)
  have hS'' :
      AreNaturallyEquivalent (S'.hom ≫ 𝟙 _) (Prestack.underlyingPullback p ≫ G'.hom) := hS'
  rw [Category.comp_id] at hS''
  exact hS''.symm.trans (adjS'.areNaturallyEquivalent_right adjS (areNaturallyEquivalent_refl _))

/-- **The transform in rank one at the trivial line bundle is global sections**: followed by
pullback to a point of `Pic_dR` where the Poincaré bundles are trivial it is the right adjoint of
pullback from the point. -/
theorem areNaturallyEquivalent_fourierTransform_pullback_point [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z : Prestack k}
    (hLS : Prestack.IsPerfectArtinStack (localSystems X Z))
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    {G₀ : (schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory} (hG₀ : ∀ z, classAt G₀ z = 1)
    {F : Prestack.tensoredQCoh (localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F)
    (h : IsLinearFunctor (associativeMonoidal (Prestack.pointMonoidal k))
      (Prestack.tensoredQCohAlgebra (localSystems X Z))
      (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F)
    {S : underlyingQCat (Prestack.qcohMonoidal hq (localSystems X Z)) ⟶
      underlyingQCat (Prestack.qcohMonoidal hq (Prestack.point k))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor
      (C := Prestack.qcohMonoidal hq (Prestack.point k))
      (D := Prestack.qcohMonoidal hq (localSystems X Z))
      (Prestack.isSymMonFunctor_pullback hq (Prestack.toPoint (localSystems X Z)))) S) :
    AreNaturallyEquivalent
      (h.underlying ≫ Prestack.sheafFunctor (picardPrestack X).deRham ≫
        Prestack.underlyingPullback
          (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap G₀))
      (Prestack.sheafFunctor (localSystems X Z) ≫ S.hom) := by
  let q : Prestack.point k ⟶ (picardPrestack X).deRham :=
    BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap G₀
  have hq₀ := fun {L'} {a'} {P'} (h' : HasPoincareLaws L' a' m P') =>
    pullbackClass_unitPoint_eq_one hm hG₀ (Z := Z) h'
  obtain ⟨hD₀, hD⟩ := exists_isPresentable_qcoh_picardPrestack_deRham X
  let Y := Prestack.prod (localSystems X Z) (picardPrestack X).deRham
  obtain ⟨G, adj, hG⟩ := Prestack.exists_cocontinuous_pushforward_prodSnd hq hLS
    (picardPrestack X).deRham
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (Prestack.qcohMonoidal hq Y)
  obtain ⟨P, hP, he⟩ :=
    LanglandsSpectral.RK1.exists_sheaf_fourierTransform hq hLS hD hF h adj hG hT
  have := (underlyingQCat (Prestack.qcohMonoidal hq (Prestack.point k))).property
  have hk := (areNaturallyEquivalent_kernel_pullback_point hq hLS q adj hT (hq₀ hP)
    adjS).comp_left (Prestack.sheafFunctor (localSystems X Z))
  have he' := he.comp_right (Prestack.underlyingPullback q)
  simp only [Category.assoc] at he' hk
  exact he'.trans hk

end LanglandsTheory

end
