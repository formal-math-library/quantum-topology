import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ModelUnique

/-!
# Multiplicative line bundles over a derived point

A multiplicative line bundle on `O × Pic_dR`, for a derived point `O`, does not depend on `O` along
the abelian varieties that cover the parts of fixed degree of the Picard stack of a curve.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main results

* `LanglandsSpectral.RK1.exists_point_eq_pullbackClass_const`: on an abelian variety.
* `LanglandsSpectral.RK1.exists_point_eq_degreeAtlas`: on the atlases of the Picard stack.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat InfinityFoundations
open ClassicalLanglands ClassicalLanglands.Picard LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement LanglandsStatement.RankOne
  SatakeTheory.RankOne.LanglandsStatement.RankOne LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {J O : Prestack k} (D : DerivedPoint hq O)
  [(hoPullback (toPoint J)).Full] [(hoPullback (toPoint J)).Faithful] (u₀ : Prestack.point k ⟶ J)

include D u₀ in
/-- **Multiplicative line bundles are constant along a derived point.** -/
theorem exists_point_eq_pullbackClass_const
    (A : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A] {n : ℕ}
    (hdim : topologicalKrullDim A.left = n) :
    ∃ o : Prestack.point k ⟶ O, ∀ {c : SheafClasses (Prestack.prod O (pointsDeRham A))}, IsUnit c →
      pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap μ[A])) c =
        pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (fst A A))) c *
          pullbackClass (Prestack.prod.map (𝟙 _) (pointsDeRhamMap (snd A A))) c →
      c = pullbackClass (Prestack.prod.map (toPoint O ≫ o) (𝟙 _)) c := by
  obtain ⟨o, ho⟩ := exists_point_eq_pullbackClass (J := J) D u₀ A hdim
  refine ⟨o, fun {c} hc hμ => ?_⟩
  have h := congrArg (pullbackClass (Prestack.prod.map (Prestack.prod.lift (toPoint O ≫ u₀) (𝟙 O))
    (𝟙 (pointsDeRham A)))) (ho (hc.map (pullbackClass
      (Prestack.prod.map (Prestack.prod.snd J O) (𝟙 (pointsDeRham A))))) (by
        have e := congrArg (pullbackClass (Prestack.prod.map (Prestack.prod.snd J O) (𝟙 _))) hμ
        simpa only [map_mul, pullbackClass_pullbackClass, Prestack.prod.map_map, Category.id_comp,
          Category.comp_id] using e))
  have e₁ : Prestack.prod.lift (toPoint O ≫ u₀) (𝟙 O) ≫ Prestack.prod.snd J O = 𝟙 O :=
    Prestack.prod.lift_snd _ _
  have e₂ : Prestack.prod.lift (toPoint O ≫ u₀) (𝟙 O) ≫ Prestack.prod.fst J O ≫
      Prestack.prod.lift (𝟙 J) (toPoint J ≫ o) ≫ Prestack.prod.snd J O = toPoint O ≫ o := by
    rw [Prestack.prod.lift_snd, ← Category.assoc, Prestack.prod.lift_fst, ← Category.assoc,
      toPoint_ext (_ ≫ toPoint J) (toPoint O)]
  simpa only [pullbackClass_pullbackClass, Prestack.prod.map_map, Category.comp_id, e₁, e₂,
    Prestack.prod.map_id_id, DerivedPoint.pullbackClass_id_apply] using h

variable {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  (hf : HasPointValues f)
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  (hm : HasTensorValues m)

include D u₀ hf hm in
/-- **Multiplicative line bundles over a derived point are constant along the atlases** of all
degrees of the Picard stack. -/
theorem exists_point_eq_degreeAtlas {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
    (C : TwoChartCover X.hom) {A : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor p 0).RepresentableBy A) :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {n : ℕ}, topologicalKrullDim A.left = n →
    ∃ o : Prestack.point k ⟶ O, ∀ d : ℤ, ∃ (rd : (picardDegreeFunctor p d).RepresentableBy A)
      (Ld : (X ⊗ A).left.LineBundle) (hLd : IsUniversal rd Ld),
      ∀ {T : (QCoh (Prestack.prod O (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌},
      IsLineBundle _ T → IsMultiplicativeBundle m T →
      pullbackClass (Prestack.prod.lift (𝟙 O) (toPoint O ≫ (BasePoint.baseSection k ≫
        ClassicalPrestack.deRhamMap (schemePrestackMap p)) ≫ ClassicalPrestack.deRhamMap f))
          (sheafClass T) = 1 →
      let c := pullbackClass (Prestack.prod.map (𝟙 O)
        ((ClassicalPrestack.deRhamMap (degreeAtlas Ld hLd.hasFibreDegree) : pointsDeRham A ⟶ _) ≫
          ClassicalPrestack.deRhamMap (degreePieceι X d))) (sheafClass T)
      c = pullbackClass (Prestack.prod.map (toPoint O ≫ o) (𝟙 _)) c := by
  let := jacobianGrpObj C p r
  intro _ n hdim
  obtain ⟨L₀, hL₀⟩ := exists_isUniversal r
  obtain ⟨o, ho⟩ := exists_point_eq_pullbackClass_const D u₀ A hdim
  refine ⟨o, fun d => ?_⟩
  obtain ⟨rd, Ld, hLd, hd⟩ := hL₀.exists_atlasTranslation hf hm d
  refine ⟨rd, Ld, hLd, fun {T} hT hTm hT₁ => ?_⟩
  have e := hd O T hT hTm hT₁
  exact e.trans ((ho ((isUnit_sheafClass hT).map _)
    (pullbackClass_degreeAtlas_mul C r hm hL₀ hTm)).trans (congrArg _ e.symm))

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
