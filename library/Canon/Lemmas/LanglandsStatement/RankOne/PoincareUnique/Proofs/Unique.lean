import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ConstantMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.JacobianRestriction
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ModelDetects
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ModelUnique
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ProductMaps
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.ConstantFunctionsOfKernel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DerivedPointModel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ModelsAssembly

/-!
# Existence and uniqueness of the Poincaré bundle of the local systems of rank one

On the product of the stack of local systems of rank one on a curve with the de Rham prestack of its
Picard stack there is one line bundle, up to isomorphism, that is the universal line bundle along
the curve and multiplicative for the tensor product of line bundles.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `SatakeTheory.RankOne.LanglandsSpectral.RK1.exists_localSystems_product`: the stack of local systems
  is a product of a scheme, a derived point and the classifying stack.
* `SatakeTheory.RankOne.LanglandsSpectral.RK1.exists_hasPoincareLaws`: existence.
* `SatakeTheory.RankOne.LanglandsSpectral.RK1.nonempty_iso_of_hasPoincareLaws`: uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open AlgebraicGeometry hiding jacobianGrpObj Autoduality.curveMap
open DerivedGeometry hiding isEquivalence_toAnimated Prestack.prod.map_map
open DerivedGeometry.Prestack (QCoh IsLineBundle IsGeneratingLineBundle IsPerfectArtinStack
  underlyingPullback toPoint qcohMonoidal nonempty_iso_structureSheaf_point)
open SatakeTheory.RankOne.AlgebraicGeometry SatakeTheory.RankOne.DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open ClassicalLanglands ClassicalLanglands.Picard
open LanglandsStatement hiding BasePoint.baseSection
open LanglandsStatement.RankOne hiding smooth_laurentPolynomial IsMultiplicativeBundle degreePieceι
  schemePrestackMap sheafClasses_ext
open SatakeTheory.RankOne.LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne
open LanglandsSpectral.RankOne SatakeTheory.RankOne.LanglandsSpectral.RankOne
open AlgebraicSet (functionFieldAlgebra)
open CurveField (genus)
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open SatakeTheory.RankOne _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- A class of sheaves on `S × V'` that is trivial along `α` over a prestack equivalent to `S` is
trivial along `α`. -/
theorem eq_one_of_isEquivalenceOver {S S' V V' : Prestack k} {Ψ : S' ⟶ S}
    (hΨ : IsEquivalenceOver S'.obj.hom S.obj.hom Ψ.hom.left) {α : V ⟶ V'}
    {c : SheafClasses (Prestack.prod S V')} (h : pullbackClass (Prestack.prod.map Ψ α) c = 1) :
    pullbackClass (Prestack.prod.map (𝟙 S) α) c = 1 := by
  obtain ⟨-, g, hg, -, hg₂⟩ := hΨ
  let G : S ⟶ S' := ObjectProperty.homMk (Over.homMk g hg)
  have e := congrArg (pullbackClass (Prestack.prod.map G (𝟙 V))) h
  have e' : pullbackClass (Prestack.prod.map (G ≫ Ψ) (𝟙 V)) =
      pullbackClass (Prestack.prod.map (𝟙 S) (𝟙 V)) := pullbackClass_prodMap_eq hg₂
  rw [map_one, pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp,
    ← pullbackClass_map_left, e', pullbackClass_map_left] at e
  exact e

variable [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
-- the models are slow to unify
/-- **The stack of local systems of rank one is a product** `J × O × Z`.  Here `J` is the stack of
a scheme, with constant functions, `O` is a derived point and `Z` is the classifying stack.  The
universal line bundle is trivial over `O` at a point of the curve.  By the last clause line bundles
with the laws of the Poincaré bundle are isomorphic. -/
theorem exists_localSystems_product [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z : Prestack k}
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsGeneratingLineBundle Z L)
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    {P : (QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
      (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hP : HasPoincareLaws L f m P) :
    ∃ (p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (C : TwoChartCover X.hom)
      (A W : Over (Spec (CommRingCat.of k))) (r : (picardDegreeFunctor p 0).RepresentableBy A)
      (J O : Prestack k) (θ : (schemeOrdinaryPoints k).obj W ⟶ J.obj) (π : Prestack.point k ⟶ Z)
      (u₀ : Prestack.point k ⟶ J)
      (Ψ : Prestack.prod (Prestack.prod J O) Z ⟶ LanglandsStatement.localSystems X Z),
      letI := jacobianGrpObj C p r
      (IsAbelianVariety A ∧ ∃ n : ℕ, topologicalKrullDim A.left = n) ∧
      (AlgebraicGeometry.IsReduced W.left ∧ IsSeparated W.hom ∧ CompactSpace W.left ∧
        LocallyOfFiniteType W.hom) ∧
      (IsUniversalMapTo IsDerivedStack θ ∧ IsPerfectArtinStack J ∧
        (hoPullback (toPoint J)).Full ∧ (hoPullback (toPoint J)).Faithful) ∧
      Nonempty (RankOne.DerivedPoint hq O) ∧
      (∀ {Y : Prestack k}, InjectiveOnShift Y.obj 1 → ∀ (o : Prestack.point k ⟶ O) (b : O ⟶ Y),
        AreNaturallyEquivalentOver Y.obj.hom b.hom.left (toPoint O ≫ o ≫ b).hom.left) ∧
      IsEquivalenceOver (Prestack.prod (Prestack.prod J O) Z).obj.hom
        (LanglandsStatement.localSystems X Z).obj.hom Ψ.hom.left ∧
      pullbackClass (Prestack.prod.lift (Prestack.prod.lift (Prestack.prod.lift (toPoint O ≫ u₀)
        (𝟙 O)) (toPoint O ≫ π) ≫ Ψ) (toPoint O ≫ BasePoint.baseSection k ≫
          ClassicalPrestack.deRhamMap (schemePrestackMap p))) (sheafClass (universalBundle L)) = 1 ∧
      ∀ {P' : (QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
        (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}, HasPoincareLaws L f m P' →
          Nonempty (hoObj P ≅ hoObj P') := by
  obtain ⟨p⟩ := nonempty_rationalPoint X
  obtain ⟨e, hv, h⟩ := exists_localSystems_model hζ p
  obtain ⟨C, A, r, iA, iAc, iAs, D, iD, iDa, Pd, Fr, V, iV, P₁, ε, φ₀, E, e₀, Φ, S, P₀, m₀, c, σ,
    ⟨hPd, hlaw, hdim, hpoint, hπ, hflat, haff, hline, hcurve, φ, U₁, hφhom, hU₁, hφ⟩, he₀, hc,
      hcomm, hsm, hconn, hσ, hterm⟩ := exists_universalExtension_curve X p
  let _ := jacobianGrpObj C p r
  obtain ⟨hsep, hcs⟩ := isSeparated_and_compactSpace_of_isAffineHom_point V
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  obtain ⟨ψ, ρ, hρ, f₁, a, hψ, -, hρc, hf₁, ha, haw, hd⟩ :=
    exists_moduliModel hσ hterm hζ e hv (hθ _)
  obtain ⟨V', hV, x, o, hx, hxB, hO, hlO, hOd⟩ := exists_deformationModel k
  have := CurveBridge.isIntegral X.hom
  obtain ⟨b, hbk, hne, hbT⟩ := exists_derivedPointModels Z ζ hζ p e hv hV hx hxB o
  obtain ⟨c₀, hc₀⟩ := exists_generator_pointSelfIntersection hV hx hxB o
  obtain ⟨s₀, L₁, l₀, hL₁, hl₀⟩ := exists_rankOne_shift X Z ζ hζ
  have : Smooth ((Over.map D.hom).obj V).hom :=
    let := functionFieldAlgebra X.hom
    @SmoothOfRelativeDimension.smooth _ _ _ _ hsm
  obtain ⟨Ψ, hΨ, -, hU⟩ := h (isPostnikovLocal_of_isQuasiCompactScheme (isEquivalence_toAnimated k)
      (Prestack.isQuasiCompactScheme_of_schemeOnClassicalPoints (hθ _) (hcl _))) hlO a b haw hd hOd
    (fun T _ _ N _ _ _ _ _ _ n => injectiveOnShift_schemeStack_of_group (hθ _) n T N)
    fun T _ _ N _ _ _ _ _ _ n => positiveComponents_of_linearComponents hζ p e hv
      (F.obj _).property (Prestack.pointSelfIntersection hV o).property a b haw hd hOd hc₀ hbk
      (hne c₀ hc₀) s₀ hL₁ hl₀ T N n
  let W := (Over.map D.hom).obj V
  let J := F.obj W
  let O := Prestack.pointSelfIntersection hV o
  let uJ : J ⟶ LanglandsStatement.localSystems X Z :=
    ObjectProperty.homMk (a ≫ pathFibreProduct.fst _ e)
  let uO : O ⟶ LanglandsStatement.localSystems X Z :=
    ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e)
  let Pic := (picardPrestack X).deRham
  have hA : qcsSchemes k A := ⟨inferInstance, inferInstance⟩
  have hW : qcsSchemes k W := ⟨inferInstance, inferInstance⟩
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : Algebra.Smooth k (LaurentPolynomial k) := smooth_laurentPolynomial
  have : AlgebraicGeometry.IsReduced W.left := AlgebraicGeometry.isReduced_of_smooth W.hom
  obtain ⟨ψc, h₁, h₂, h₃, hker⟩ :=
    exists_lineClasses_isEquivalence_kernel hq F θ hθ hPd hlaw hdim P₁ ε φ₀ hpoint
  obtain ⟨hJ, -, -, hJc⟩ := exists_finite_charts_schemeStack (hθ W)
  -- functions on the universal extension are constant
  have hff : (hoPullback (toPoint J)).Full ∧ (hoPullback (toPoint J)).Faithful := by
    obtain ⟨L₀, hL₀⟩ := exists_isUniversal r
    let α : pointsDeRham A ⟶ Pic := (ClassicalPrestack.deRhamMap
      (degreeAtlas L₀ hL₀.hasFibreDegree) : pointsDeRham A ⟶ _) ≫
        ClassicalPrestack.deRhamMap (degreePieceι X 0)
    let T := (underlyingPullback (Prestack.prod.map uJ (𝟙 Pic))).app (op ⦋0⦌) P
    have hTc : sheafClass T = pullbackClass (Prestack.prod.map uJ (𝟙 Pic)) (sheafClass P) :=
      (pullbackClass_sheafClass _ _).symm
    have hPm : IsMultiplicativeBundle m P := hP.2.2
    have hTm : IsMultiplicativeBundle m T := hPm.pullback uJ
    have hTf : pullbackClass (Prestack.prod.map (𝟙 J)
        (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ Pic)) (sheafClass T) =
          pullbackClass (Prestack.prod.map uJ (𝟙 (schemeDeRham X)))
            (sheafClass (universalBundle L)) :=
      (congrArg _ hTc).trans ((pullbackClass_map_id uJ _ _).trans
        ((pullbackClass_map_left uJ _ _).symm.trans (congrArg _
          ((pullbackClass_sheafClass _ _).trans (sheafClass_eq_iff.2 hP.2.1)))))
    let K := (underlyingPullback (Prestack.prod.map (𝟙 J) α)).app (op ⦋0⦌) T
    have hKc : sheafClass K = pullbackClass (Prestack.prod.map (𝟙 J) α) (sheafClass T) :=
      (pullbackClass_sheafClass _ _).symm
    have hKl : IsLineBundle _ K := (hP.1.pullback _).pullback _
    have hmul : pullbackClass (Prestack.prod.map (𝟙 J) (pointsDeRhamMap μ[A])) (sheafClass K) =
        pullbackClass (Prestack.prod.map (𝟙 J) (pointsDeRhamMap (fst A A))) (sheafClass K) *
          pullbackClass (Prestack.prod.map (𝟙 J) (pointsDeRhamMap (snd A A))) (sheafClass K) := by
      rw [hKc]
      exact pullbackClass_degreeAtlas_mul C r hm hL₀ hTm
    obtain ⟨S₁, adjS, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hJ (pointsDeRham A)
    obtain ⟨T₁, hT₁⟩ :=
      Operators.exists_tensorProduct (qcohMonoidal hq (Prestack.prod J (pointsDeRham A)))
    have hK : ∀ {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X) [IsOpenImmersion j.left],
        Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ →
        pullbackClass (prodDeRhamMap J (j ≫ Autoduality.curveMap r)) (sheafClass K) =
          pullbackClass (Prestack.prod.map uJ
            (ClassicalPrestack.deRhamMap (schemePrestackMap j) : schemeDeRham U₀ ⟶ schemeDeRham X))
            (sheafClass (universalBundle L)) := by
      intro U₀ j _ hj
      have h1 := pullbackClass_universalBundle_rigidified hL.1 p e a
      rw [pointSection_eq_baseSection_comp] at h1
      obtain ⟨hq₀, hj₀⟩ := pullbackClass_of_restriction hTf
      refine ((congrArg _ hKc).trans (pullbackClass_id_map _ α _)).trans
        ((pullbackClass_punctured_eq p r hf hm hL₀ j hj _ T hTm ?_).trans (hj₀ _))
      rw [← Category.assoc (Prestack.toPoint _)]
      exact (hq₀ _).trans h1
    have hl := hker hA hW hKl
      (pullbackClass_reductionPair_eq_poincare C r hPd φ hU₁ hφ (point V) hline he₀ hc hζ hθ
        (a := uJ) hρc hψ hf₁ ha L hL K hKl hmul hK ψc h₁ h₂ h₃ hA hW) adjS hT₁
    have h₁ : (1 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) = η[A] := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have heq : ∀ g : A ⊗ A ⟶ A, lift η[A] η[A] ≫ g = η[A] →
        (BasePoint.baseSection k ≫ pointsDeRhamMap (lift η[A] η[A])) ≫ pointsDeRhamMap g =
          BasePoint.baseSection k ≫ pointsDeRhamMap η[A] := fun g hg => by
      refine (Category.assoc _ _ _).trans (congrArg (BasePoint.baseSection k ≫ ·) ?_)
      exact ((Scheme.schemePoints _ ⋙ functorDeRham k).map_comp _ g).symm.trans
        (congrArg (Scheme.schemePoints _ ⋙ functorDeRham k).map hg)
    exact full_and_faithful_of_kernel_pointsDeRham hq (J := A)
      ⟨inferInstance, inferInstance, inferInstance⟩ η[A] ⟨BasePoint.baseSection k, rfl⟩ adjS hT₁ hl
      (pullbackClass_slice_eq_one (isUnit_sheafClass hKl) hmul
        (heq _ (by rw [← h₁, ← Hom.mul_def, one_mul])) (heq _ (lift_fst _ _))
        (heq _ (lift_snd _ _)))
  obtain ⟨_, _⟩ := hff
  -- the derived point
  obtain ⟨Dp⟩ := RankOne.nonempty_derivedPoint_pointSelfIntersection hq hV o hx hxB
  obtain ⟨M, δ, i, cX, hcX, hcB⟩ := exists_class_universalBundle hbk hL.1 Dp (hbT L hL).1
  have hOp := pullbackClass_universalBundle_rigidified hL.1 p e b
  rw [pointSection_eq_baseSection_comp] at hOp
  obtain ⟨u₀⟩ : Nonempty (Prestack.point k ⟶ J) :=
    nonempty_point_schemeStack (toUnit _ ≫ η[W]) (θ.app W)
  have hJp := pullbackClass_universalBundle_rigidified hL.1 p e a
  rw [pointSection_eq_baseSection_comp] at hJp
  let π : Prestack.point k ⟶ Z := ObjectProperty.homMk e
  refine ⟨p, C, A, W, r, J, O, θ.app W, π, u₀, Ψ, ⟨inferInstance, _, hdim⟩,
    ⟨inferInstance, hsep, hcs, inferInstance⟩, ⟨hθ W, hJ, inferInstance, inferInstance⟩, ⟨Dp⟩,
    fun {Y} hY o' b' => areNaturallyEquivalentOver_const O.property Y.property hc₀ hOd hY o'.hom
      b'.hom, hΨ, pullbackClass_lift_models_eq_one (hU L hL.1) hJp hOp ?_ u₀, fun {P'} hP' => ?_⟩
  · rw [pullbackClass_sheafClass, sheafClass_eq_iff.2
      (nonempty_iso_structureSheaf_point _ (hL.1.pullback π)), sheafClass_structureSheaf]
  · -- the quotient
    obtain ⟨T, hT, hTm, hTf, hPT⟩ := exists_quotientBundle hP hP'
    obtain ⟨g, hg, hgc⟩ :=
      exists_isReduction_isConservative hθ (A := A) ⟨inferInstance, inferInstance, inferInstance⟩
    obtain ⟨hF, -, -, hFc⟩ := exists_finite_charts_schemeStack (hθ A)
    have hjac := fun {L₀ : (X ⊗ A).left.LineBundle} (hL₀ : IsUniversal r L₀) u =>
      pullbackClass_jacobian_eq_one hθ C r hPd φ hU₁ hφ ψc h₁ h₂ h₃ hA hW hf hm hT hTm hTf hL₀ u
    have hpiece := pullbackClass_quotient_degreePiece_eq_one hζ hL
      (isTrivialTorsorPoint_homMk hv : IsTrivialTorsorPoint k (AddMonoidAlgebra k ℤ) ζ π)
      hf hm hP hP' hT hTm hTf hPT Dp u₀ hJ hO uJ uO Ψ (hU L hL.1) C r hdim hOp i hcX hcB hgc
      (isPerfectArtinStack_prod_of_perfect (isPerfectArtinStack_prod_of_perfect hJ hO) hF)
      (exists_finite_charts_prod (exists_finite_charts_prod hJc
        (exists_finite_charts_pointSelfIntersection hV hx hxB o)) hFc)
      (fun L₀ hL₀ o' => (hjac hL₀ _).1 g hg) fun L₀ hL₀ σ' => by
        have h := (hjac hL₀ (Prestack.prod.lift (Prestack.prod.lift (𝟙 J)
          (toPoint J ≫ σ' ≫ Prestack.prod.snd J O)) (toPoint J ≫ π) ≫ Ψ)).2
            (σ' ≫ Prestack.prod.fst J O)
        rwa [← Category.assoc (σ' ≫ _), Prestack.prod.point_lift] at h
    have hT₁ : sheafClass T = 1 := sheafClasses_ext fun d =>
      (eq_one_of_isEquivalenceOver hΨ (pullbackClass_eq_one_of_swap (hpiece d))).trans
        (map_one _).symm
    rw [hT₁, mul_one] at hPT
    exact sheafClass_eq_iff.1 hPT

/-- **The Poincaré bundle of the local systems of rank one exists.** -/
theorem exists_hasPoincareLaws {Z : Prestack k}
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsGeneratingLineBundle Z L)
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) :
    ∃ P : (QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
      (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌, HasPoincareLaws L f m P := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨⟨F, Φ, K, -, hP, -⟩, -⟩ := (fourierTransform_rankOne_of_parts X
    fun Z ζ hζ p e hv _ hV _ hx hxB o => exists_derivedPointModels Z ζ hζ p e hv hV hx hxB
      o).2.2.2 Z ζ hζ L hL f hf m hm
  exact ⟨_, hP⟩

/-- **The Poincaré bundle of the local systems of rank one is unique** up to isomorphism. -/
theorem nonempty_iso_of_hasPoincareLaws {Z : Prestack k}
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsGeneratingLineBundle Z L)
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    {P P' : (QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
      (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hP : HasPoincareLaws L f m P) (hP' : HasPoincareLaws L f m P') :
    Nonempty (hoObj P ≅ hoObj P') := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := exists_localSystems_product X
    (isCoCartesianFamily_moduleFamilyProj k) hζ hL hf hm hP
  exact h hP'

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
