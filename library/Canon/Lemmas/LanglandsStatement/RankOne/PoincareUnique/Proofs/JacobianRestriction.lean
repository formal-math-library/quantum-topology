import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.FlatBundle
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.ProductMaps
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.PuncturedKernel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.AtlasMultiplicative
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PuncturedCurveClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.WeightDecomposition.Proofs.PointPullback

/-!
# Multiplicative bundles that are trivial along the curve, on the Jacobian

Let `A` be the Jacobian of a pointed curve and `W` a reduced scheme with a map to a prestack `S`.
A multiplicative line bundle on `S × Pic_dR` that is trivial along the curve is trivial on `W × A`,
after the connections along `A` are forgotten, and on `A_dR` over each point of `W`.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main results

* `LanglandsSpectral.RK1.pullbackClass_jacobian_eq_one`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry hiding jacobianGrpObj Autoduality.curveMap
open SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.Prestack
open DerivedGeometry.Prestack (QCoh IsLineBundle underlyingPullback toPoint)
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.Scheme.LineClass (along)
open scoped MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral.RankOne hiding IsReduction
open SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hθ : ∀ Y, SSet.IsUniversalMapTo IsDerivedStack (θ.app Y))
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {p : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} (C : TwoChartCover X.hom)
  {A : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor p 0).RepresentableBy A)

include hθ in
/-- **A multiplicative bundle that is trivial along the curve is trivial along the Jacobian**, over
a reduced scheme without the connections, and over each of its points with them. -/
theorem pullbackClass_jacobian_eq_one :
    letI := jacobianGrpObj C p r
    ∀ [IsAbelianVariety A] {D : Over (Spec (CommRingCat.of k))} {Pd : RigidifiedLineBundle η[A] D},
      IsDualAbelianVariety A D Pd →
    ∀ (φ : D ≅ A) {U : RigidifiedLineBundle p A}, (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U →
      (∀ (T : Over (Spec (CommRingCat.of k))) (y : T ⟶ D),
        Nonempty ((Scheme.Modules.pullback (X ◁ (y ≫ φ.hom)).left).obj U.bundle.1 ≅
          (Scheme.Modules.pullback (Autoduality.curveMap r ▷ T).left).obj
            ((Scheme.Modules.pullback (A ◁ y).left).obj Pd.bundle.1))) →
    ∀ ψ : ∀ Y : (qcsSchemes k).FullSubcategory,
        Y.obj.left.LineClass →* SheafClasses (F.obj Y.obj),
      (∀ Y, Function.Injective (ψ Y)) →
      (∀ (Y : (qcsSchemes k).FullSubcategory) (N : (QCoh (F.obj Y.obj) : SSet.{u + 1}) _⦋0⦌),
        IsLineBundle (F.obj Y.obj) N → ∃ b, ψ Y b = sheafClass N) →
      (∀ (Y Y' : (qcsSchemes k).FullSubcategory) (f : Y' ⟶ Y) (b : Y.obj.left.LineClass),
        ψ Y' (along f.hom b) = pullbackClass (F.map f.hom) (ψ Y b)) →
    ∀ {W : Over (Spec (CommRingCat.of k))} [AlgebraicGeometry.IsReduced W.left]
      [LocallyOfFiniteType W.hom], qcsSchemes k A → qcsSchemes k W →
    ∀ {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
      {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory},
      HasPointValues f → HasTensorValues m →
    ∀ {S : Prestack k}
      {T : (QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌},
      IsLineBundle _ T → IsMultiplicativeBundle m T →
      pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap f : schemeDeRham X ⟶ _))
        (sheafClass T) = 1 →
    ∀ {L₀ : (X ⊗ A).left.LineBundle} (hL₀ : IsUniversal r L₀) (u : F.obj W ⟶ S),
      letI α := (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
        pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0)
      (∀ g : F.obj A ⟶ schemeDeRham A, IsReduction θ g →
        pullbackClass (Prestack.prod.map u (g ≫ α)) (sheafClass T) = 1) ∧
      ∀ σ : Prestack.point k ⟶ F.obj W, pullbackClass
        (Prestack.prod.lift (toPoint (pointsDeRham A) ≫ σ ≫ u) α) (sheafClass T) = 1 := by
  let := jacobianGrpObj C p r
  intro _ D Pd hPd φ U hU hφ ψ hψi hψs hψn W _ _ hA hW f m hf hm S T hT hTm hTf L₀ hL₀ u
  let Pic := (picardPrestack X).deRham
  let J := F.obj W
  let B := pointsDeRham A
  let α : B ⟶ Pic := (ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) : B ⟶ _) ≫
    ClassicalPrestack.deRhamMap (degreePieceι X 0)
  let V := (underlyingPullback (Prestack.prod.map u (𝟙 Pic))).app (op ⦋0⦌) T
  let K := (underlyingPullback (Prestack.prod.map (𝟙 J) α)).app (op ⦋0⦌) V
  have hVm : IsMultiplicativeBundle m V := hTm.pullback u
  have hV : sheafClass V = pullbackClass (Prestack.prod.map u (𝟙 Pic)) (sheafClass T) :=
    (pullbackClass_sheafClass _ _).symm
  have hK : sheafClass K = pullbackClass (Prestack.prod.map (𝟙 J) α) (sheafClass V) :=
    (pullbackClass_sheafClass _ _).symm
  have hmul : pullbackClass (prodDeRhamMap J μ[A]) (sheafClass K) =
      pullbackClass (prodDeRhamMap J (fst A A)) (sheafClass K) *
        pullbackClass (prodDeRhamMap J (snd A A)) (sheafClass K) := by
    rw [hK]
    exact pullbackClass_degreeAtlas_mul C r hm hL₀ hVm
  have hcurve : ∀ {U₀ : Over (Spec (CommRingCat.of k))} (j : U₀ ⟶ X) [IsOpenImmersion j.left],
      Set.range j.left.base = {p.left.base (IsLocalRing.closedPoint k)}ᶜ →
      pullbackClass (prodDeRhamMap J (j ≫ Autoduality.curveMap r)) (sheafClass K) = 1 :=
    fun {U₀} j _ hj => by
    have hbase := pullbackClass_lift_eq_one hTf u (toPoint J ≫
      LanglandsStatement.BasePoint.baseSection k ≫
        ClassicalPrestack.deRhamMap (schemePrestackMap p))
    have h := pullbackClass_punctured_eq p r hf hm hL₀ j hj J V hVm
      ((congrArg _ hV).trans ((congrArg (fun w => pullbackClass (Prestack.prod.lift (𝟙 J) w) _)
        (Category.assoc _ _ _).symm).trans hbase))
    refine ((congrArg _ hK).trans (pullbackClass_id_map _ α _)).trans (h.trans ?_)
    exact (congrArg _ hV).trans ((pullbackClass_map_id u _ _).trans
      (pullbackClass_map_eq_one hTf u (pointsDeRhamMap j)))
  have hred : ∀ g : F.obj A ⟶ schemeDeRham A, IsReduction θ g →
      pullbackClass (Prestack.prod.map u (g ≫ α)) (sheafClass T) = 1 := fun g hg => by
    have h := pullbackClass_reduction_eq_one hθ C r hPd φ hU hφ ((hT.pullback _).pullback _)
      hmul hcurve ψ hψi hψs hψn hA hW g hg
    exact ((congrArg _ hK).trans ((pullbackClass_id_map g α _).trans ((congrArg _ hV).trans
      (pullbackClass_map_id u _ _)))).symm.trans h
  refine ⟨hred, fun σ => ?_⟩
  -- the bundle over a point
  let v := Prestack.prod.lift (toPoint B ≫ σ ≫ u) α
  let M : (QCoh (schemeDeRham A) : SSet.{u + 1}) _⦋0⦌ := (underlyingPullback v).app (op ⦋0⦌) T
  have hM : ∀ {Q : Prestack k} (b : Q ⟶ B), pullbackClass b (sheafClass M) =
      pullbackClass (Prestack.prod.lift (toPoint Q ≫ σ) (𝟙 Q))
        (pullbackClass (Prestack.prod.map u (b ≫ α)) (sheafClass T)) := fun b =>
    (congrArg _ (pullbackClass_sheafClass v T).symm).trans (pullbackClass_lift_point σ u b α _)
  refine (pullbackClass_sheafClass v T).trans (sheafClass_eq_one_of_punctured C r hθ
    (M := M) (fun g hg => ?_) fun j _ hj => ?_)
  · exact (hM g).trans ((congrArg _ (hred g hg)).trans (map_one _))
  · have h := ((congrArg _ hK).trans ((pullbackClass_id_map _ α _).trans ((congrArg _ hV).trans
      (pullbackClass_map_id u _ _)))).symm.trans (hcurve j hj)
    exact (hM _).trans ((congrArg _ h).trans (map_one _))

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
