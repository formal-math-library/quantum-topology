import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartAlongMap
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartRatio
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.ClassifiedRestrictions
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RestrictionHom
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLegs
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ChartInclusions
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.EtaleCoordinate

/-!
# Two coordinate charts through a point of the stack of local systems

On two coordinate charts of a curve and their intersection a bundle with connection has torsors
with derivations along the vector fields of the coordinates, maps of these scaling the derivations
by the ratios of the fields, and classifying maps through a given point, compatible with the
restrictions of the bundles.

## Main definitions

* `LanglandsSpectral.Internal.IsRestrictionDatum`: a map of torsors lies over the restriction.
* `LanglandsSpectral.Internal.CurveRowCharts`: these data.

## Main results

* `LanglandsSpectral.Internal.exists_curveRowCharts`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands.Picard DerivedGeometry InfinityCat DeRhamCrystal
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands hiding associatedBundle
open InfinityCat.mappingFibration LanglandsStatement
open LanglandsStatement.ProjectiveLine (baseDerivation)
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open ClassicalLanglands.LocalSystemPoint (restrict restrictObj restrictMap exists_chartConnection)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open HopfAlgebra (AffineTorsor)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

noncomputable section

namespace LanglandsSpectral.Internal

section Opens

variable {k : Type u} [Field k]

/-- An affine scheme over the field is separated. -/
theorem isSeparated_specHom (R : Type u) [CommRing R] [Algebra k R] :
    IsSeparated ((Spec (.of R)).asOver (Spec (.of k))).hom :=
  inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R))))

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom)

/-- The inclusion of the intersection of the charts. -/
abbrev chartInter : (Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)) ⟶ X :=
  chartInl C ≫ C.ι₀

instance isOpenImmersion_ι₀ : IsOpenImmersion C.ι₀.left :=
  C.isAffineOpen₀.isOpenImmersion_fromSpec

instance isOpenImmersion_ι₁ : IsOpenImmersion C.ι₁.left :=
  C.isAffineOpen₁.isOpenImmersion_fromSpec

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The intersection of the charts is affine. -/
theorem isAffineOpen_inter : IsAffineOpen (C.U₀ ⊓ C.U₁) :=
  C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t

/-- The inclusion of the intersection is that of the affine open. -/
theorem chartInter_left : (chartInter C).left = (isAffineOpen_inter C).fromSpec :=
  C.isAffineOpen₀.map_fromSpec (isAffineOpen_inter C) (homOfLE inf_le_left).op

instance isOpenImmersion_chartInter : IsOpenImmersion (chartInter C).left :=
  chartInter_left C ▸ (isAffineOpen_inter C).isOpenImmersion_fromSpec

omit [IsAlgClosed k] in
/-- An open of the curve is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_open {U : Over (Spec (CommRingCat.of k))} (i : U ⟶ X)
    [IsOpenImmersion i.left] : SmoothOfRelativeDimension 1 U.hom :=
  Over.w i ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (i.left ≫ X.hom))

instance smoothOfRelativeDimension_chart₀ :
    SmoothOfRelativeDimension 1 ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))).hom :=
  smoothOfRelativeDimension_open C.ι₀

instance smoothOfRelativeDimension_chart₁ :
    SmoothOfRelativeDimension 1 ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))).hom :=
  smoothOfRelativeDimension_open C.ι₁

instance smoothOfRelativeDimension_chartInter :
    SmoothOfRelativeDimension 1 ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))).hom :=
  smoothOfRelativeDimension_open (chartInter C)

instance isOpenImmersion_id_ι₀ : IsOpenImmersion (𝟙 _ ≫ C.ι₀).left :=
  (Category.id_comp C.ι₀).symm ▸ isOpenImmersion_ι₀ C

instance isOpenImmersion_id_ι₁ : IsOpenImmersion (𝟙 _ ≫ C.ι₁).left :=
  (Category.id_comp C.ι₁).symm ▸ isOpenImmersion_ι₁ C

instance isOpenImmersion_id_chartInter : IsOpenImmersion (𝟙 _ ≫ chartInter C).left :=
  (Category.id_comp (chartInter C)).symm ▸ isOpenImmersion_chartInter C

/-- The first open is the range of its chart. -/
theorem coe_U₀_eq_range : (C.U₀ : Set X.left) = Set.range (𝟙 _ ≫ C.ι₀).left := by
  rw [Category.id_comp]
  exact C.isAffineOpen₀.range_fromSpec.symm

/-- The second open is the range of its chart. -/
theorem coe_U₁_eq_range : (C.U₁ : Set X.left) = Set.range (𝟙 _ ≫ C.ι₁).left := by
  rw [Category.id_comp]
  exact C.isAffineOpen₁.range_fromSpec.symm

/-- The intersection of the opens is the range of its chart. -/
theorem coe_inter_eq_range :
    ((C.U₀ ⊓ C.U₁ : X.left.Opens) : Set X.left) = Set.range (𝟙 _ ≫ chartInter C).left := by
  rw [Category.id_comp, chartInter_left]
  exact (isAffineOpen_inter C).range_fromSpec.symm

end Opens

section Restriction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  {hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _)}
  {S : PointLift A BG ψ hρX}
  {U U' : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom]
  [IsSeparated U'.hom] [SmoothOfRelativeDimension 1 U'.hom]
  {i : U ⟶ X} [IsOpenImmersion i.left] {i' : U' ⟶ X} [IsOpenImmersion i'.left]
  {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ U} {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ U'}
  {γ : B →ₐ[k] B'} {D : Derivation k B B} {D' : Derivation k B' B'} {e : B'}
  {r : AffineRestriction (restrictObj i A).toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A}
  {r' : AffineRestriction (restrictObj i' A).toBunPoint.torsor
    (prodChart j' A.toBunPoint.algebra)}
  {δ' : Derivation k r'.torsor.A r'.torsor.A}
  {g : (nerve (LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U BG).points}
  {g' : (nerve (LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems U' BG).points}

/-- A map of the torsor on an open to that on one inside it lies over an inverse image functor
along which the classifying maps are compatible with restriction. -/
def IsRestrictionDatum (jU : U' ⟶ U) (h : jU ≫ i = i') (hg : IsPointFamily hρXc S i g)
    (hg' : IsPointFamily hρXc S i' g')
    (F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ)
      r.torsor r'.torsor) : Prop :=
  ∃ (L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
      LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))
    (θ : restrict U' U jU _ ≅ L)
    (hL : L.obj (restrictObj i A) = restrictObj i' A)
    (hr : L ⋙ bundleAlgebras U' H = bundleAlgebras U H),
    (∀ c, ∃ h, (bundleAlgebras U' H).map (θ.hom.app c) = eqToHom h) ∧
    algHomEquivSpec F.toAlgHom ≫ r.point = r'.point ≫
      (θ.hom.app (restrictObj i A) ≫ eqToHom hL).toBunHom.torsor.hom ≫
        (restrictMap jU (restrictObj i A)).hom ∧
    ∃ h' : (nerve (ObjectDeformation A.toBunPoint.algebra (bundleAlgebras U H)
          (restrictObj i A)) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (deformationsOver A.toBunPoint.algebra (localSystems U' BG)
          ((restrictPoints BG i').app _ S.point)).left,
      SSet.ι₀ ≫ h' = hg.classify ≫ (deformationsMap
        (mappingFibration.precomp (chartDeRhamMap jU) BG.obj)
          (S.restrictPoints_app_of_eq jU h)).left ∧
      SSet.ι₁ ≫ h' = nerveMap (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hr hL) ≫
        hg'.classify ∧
      h' ≫ (deformationsOver A.toBunPoint.algebra (localSystems U' BG)
          ((restrictPoints BG i').app _ S.point)).hom =
        fst _ _ ≫ nerveMap (ObjectDeformation.forget A.toBunPoint.algebra (bundleAlgebras U H)
          (restrictObj i A)) ≫ nerveMap (constModules A.toBunPoint.algebra)

/-- On an open inside another the torsor maps to that of the smaller, over the classifying maps
and their compatibility with restriction. -/
theorem exists_restriction_data (jU : U' ⟶ U) (h : jU ≫ i = i')
    (hg : IsPointFamily hρXc S i g) (hg' : IsPointFamily hρXc S i' g')
    (w : algHomEquivSpec γ ≫ j = j' ≫ jU) (he : ∀ a, D' (γ a) = e * γ (D a))
    (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
    (hA : (restrictObj i A).connection.HasDerivation r δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D') δ')
    (hA' : (restrictObj i' A).connection.HasDerivation r' δ') :
    ∃ F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) γ)
        r.torsor r'.torsor,
      algHomEquivSpec F.toAlgHom ≫ (chartAlongMap (restrictMap i A) r).point =
        (chartAlongMap (restrictMap i' A) r').point ∧
      F.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e) δ δ' ∧
      IsRestrictionDatum jU h hg hg' F := by
  obtain ⟨L, θ, hL, hr, hθ, htri, H⟩ := hg.exists_classify_restriction_of_eq jU h hg'
  obtain ⟨F, hF, hFr⟩ := exists_restrictionHom (r := r) (r' := r') w he hδ hA hδ' hA'
    (θ.hom.app (restrictObj i A) ≫ eqToHom hL) (map_app_eqToHom L hL hθ)
  exact ⟨F, point_chartAlongMap_of_comp (m := restrictMap i A) (m' := restrictMap i' A)
    ((Category.assoc _ _ _).trans htri) hF, hFr, L, θ, hL, hr, hθ, hF, H⟩

end Restriction

attribute [local instance] isSeparated_specHom

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {BG : Prestack k}
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}
  {ρX : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left}
  {hρX : ρX ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _)}
  (hρXc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρX =
    pullback.fst (schemeDeRham X).obj.hom (𝟙 _))
  (S : PointLift A BG ψ hρX) (C : TwoChartCover X.hom)
  [Algebra (Polynomial k) C.toTwoChartCurve.A₀]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra (Polynomial k) C.toTwoChartCurve.A₁]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra (Polynomial k) C.toTwoChartCurve.A]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A]

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The torsors with derivations and classifying maps of a bundle with connection on two charts
with coordinates and on their intersection, through a lift of its point, with the maps between
them. -/
structure CurveRowCharts where
  /-- The vector field on the first chart. -/
  D₀ : Derivation k C.toTwoChartCurve.A₀ C.toTwoChartCurve.A₀
  hD₀ : D₀ (algebraMap (Polynomial k) C.toTwoChartCurve.A₀ Polynomial.X) = 1
  /-- The vector field on the second chart. -/
  D₁ : Derivation k C.toTwoChartCurve.A₁ C.toTwoChartCurve.A₁
  hD₁ : D₁ (algebraMap (Polynomial k) C.toTwoChartCurve.A₁ Polynomial.X) = 1
  /-- The vector field on the intersection. -/
  D : Derivation k C.toTwoChartCurve.A C.toTwoChartCurve.A
  hD : D (algebraMap (Polynomial k) C.toTwoChartCurve.A Polynomial.X) = 1
  /-- The ratio on the first chart. -/
  e₀ : C.toTwoChartCurve.A
  he₀ : ∀ a, D (C.toTwoChartCurve.i₀ a) = e₀ * C.toTwoChartCurve.i₀ (D₀ a)
  /-- The ratio on the second chart. -/
  e₁ : C.toTwoChartCurve.A
  he₁ : ∀ a, D (C.toTwoChartCurve.i₁ a) = e₁ * C.toTwoChartCurve.i₁ (D₁ a)
  /-- The torsor on the first chart. -/
  r₀ : AffineRestriction (restrictObj C.ι₀ A).toBunPoint.torsor
    (prodChart (𝟙 ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)))) A.toBunPoint.algebra)
  /-- Its derivation. -/
  δ₀ : Derivation k r₀.torsor.A r₀.torsor.A
  hδ₀ : r₀.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D₀) δ₀
  hA₀ : (restrictObj C.ι₀ A).connection.HasDerivation r₀ δ₀
  /-- The torsor on the second chart. -/
  r₁ : AffineRestriction (restrictObj C.ι₁ A).toBunPoint.torsor
    (prodChart (𝟙 ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)))) A.toBunPoint.algebra)
  /-- Its derivation. -/
  δ₁ : Derivation k r₁.torsor.A r₁.torsor.A
  hδ₁ : r₁.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D₁) δ₁
  hA₁ : (restrictObj C.ι₁ A).connection.HasDerivation r₁ δ₁
  /-- The torsor on the intersection. -/
  r : AffineRestriction (restrictObj (chartInter C) A).toBunPoint.torsor
    (prodChart (𝟙 ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)))) A.toBunPoint.algebra)
  /-- Its derivation. -/
  δ : Derivation k r.torsor.A r.torsor.A
  hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ
  hA : (restrictObj (chartInter C) A).connection.HasDerivation r δ
  /-- The map to the torsor on the intersection from the first chart. -/
  F₀ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra)
    C.toTwoChartCurve.i₀) r₀.torsor r.torsor
  hF₀X : algHomEquivSpec F₀.toAlgHom ≫ (chartAlongMap (restrictMap C.ι₀ A) r₀).point =
    (chartAlongMap (restrictMap (chartInter C) A) r).point
  hF₀r : F₀.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e₀) δ₀ δ
  /-- The map to the torsor on the intersection from the second chart. -/
  F₁ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra)
    C.toTwoChartCurve.i₁) r₁.torsor r.torsor
  hF₁X : algHomEquivSpec F₁.toAlgHom ≫ (chartAlongMap (restrictMap C.ι₁ A) r₁).point =
    (chartAlongMap (restrictMap (chartInter C) A) r).point
  hF₁r : F₁.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e₁) δ₁ δ
  /-- The classifying map on the first chart. -/
  g₀ : (nerve (LocalSystemPoint ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)))
      ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) BG).points
  hg₀ : IsPointFamily hρXc S C.ι₀ g₀
  /-- The classifying map on the second chart. -/
  g₁ : (nerve (LocalSystemPoint ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)))
      ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) BG).points
  hg₁ : IsPointFamily hρXc S C.ι₁ g₁
  /-- The classifying map on the intersection. -/
  g : (nerve (LocalSystemPoint ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k)))
      ((Spec (.of H)).asOver (Spec (.of k)))) : SSet.{u + 1}) ⟶
    (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) BG).points
  hg : IsPointFamily hρXc S (chartInter C) g
  /-- The map lies over the restriction of the classifying maps. -/
  restriction₀ : IsRestrictionDatum (j := 𝟙 _) (j' := 𝟙 _) (i' := chartInter C) (chartInl C) rfl
    hg₀ hg F₀
  /-- The map lies over the restriction of the classifying maps. -/
  restriction₁ : IsRestrictionDatum (j := 𝟙 _) (j' := 𝟙 _) (i' := chartInter C) (chartInr C)
    C.isPullback_ι.w.symm hg₁ hg F₁

set_option maxHeartbeats 800000 in
/-- **The data exist**, through any given classifying maps. -/
theorem exists_curveRowCharts {g₀} (hg₀ : IsPointFamily hρXc S C.ι₀ g₀)
    {g₁} (hg₁ : IsPointFamily hρXc S C.ι₁ g₁) {g} (hg : IsPointFamily hρXc S (chartInter C) g) :
    ∃ P : CurveRowCharts hρXc S C, P.g₀ = g₀ ∧ P.g₁ = g₁ ∧ P.g = g := by
  obtain ⟨D₀, hD₀, -⟩ := DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate (k := k)
    (B := C.toTwoChartCurve.A₀)
  obtain ⟨D₁, hD₁, -⟩ := DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate (k := k)
    (B := C.toTwoChartCurve.A₁)
  obtain ⟨D, hD, -⟩ := DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate (k := k)
    (B := C.toTwoChartCurve.A)
  have he₀ := derivation_map_eq_mul hD₀ D C.toTwoChartCurve.i₀
  have he₁ := derivation_map_eq_mul hD₁ D C.toTwoChartCurve.i₁
  obtain ⟨r₀, δ₀, hδ₀, hA₀⟩ := exists_chartConnection (𝟙 _) D₀ (restrictObj C.ι₀ A)
  obtain ⟨r₁, δ₁, hδ₁, hA₁⟩ := exists_chartConnection (𝟙 _) D₁ (restrictObj C.ι₁ A)
  obtain ⟨r, δ, hδ, hA⟩ := exists_chartConnection (𝟙 _) D (restrictObj (chartInter C) A)
  obtain ⟨F₀, hF₀X, hF₀r, H₀⟩ := exists_restriction_data (chartInl C)
    (i' := chartInter C) rfl hg₀ hg (j := 𝟙 _) (j' := 𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) he₀ hδ₀ hA₀ hδ hA
  obtain ⟨F₁, hF₁X, hF₁r, H₁⟩ := exists_restriction_data (chartInr C)
    (i' := chartInter C) C.isPullback_ι.w.symm hg₁ hg (j := 𝟙 _) (j' := 𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) he₁ hδ₁ hA₁ hδ hA
  exact ⟨⟨D₀, hD₀, D₁, hD₁, D, hD, _, he₀, _, he₁, r₀, δ₀, hδ₀, hA₀, r₁, δ₁, hδ₁, hA₁, r, δ, hδ,
    hA, F₀, hF₀X, hF₀r, F₁, hF₁X, hF₁r, g₀, hg₀, g₁, hg₁, g, hg, H₀, H₁⟩, rfl, rfl, rfl⟩

namespace CurveRowCharts

variable {hρXc S C} (P : CurveRowCharts hρXc S C)

/-- The torsor of the first chart as one on the curve. -/
abbrev rX₀ : AffineRestriction A.toBunPoint.torsor (prodChart (𝟙 _ ≫ C.ι₀) A.toBunPoint.algebra) :=
  chartAlongMap (restrictMap C.ι₀ A) P.r₀

/-- The torsor of the second chart as one on the curve. -/
abbrev rX₁ : AffineRestriction A.toBunPoint.torsor (prodChart (𝟙 _ ≫ C.ι₁) A.toBunPoint.algebra) :=
  chartAlongMap (restrictMap C.ι₁ A) P.r₁

/-- The torsor of the intersection as one on the curve. -/
abbrev rX : AffineRestriction A.toBunPoint.torsor
    (prodChart (𝟙 _ ≫ chartInter C) A.toBunPoint.algebra) :=
  chartAlongMap (restrictMap (chartInter C) A) P.r

section Derivations

omit [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁]
  [IsScalarTower k (Polynomial k) C.toTwoChartCurve.A]
  [Algebra.Etale (Polynomial k) C.toTwoChartCurve.A]

/-- Its derivation is that of the connection on the curve. -/
theorem hasDerivation_rX₀ : A.connection.HasDerivation P.rX₀ P.δ₀ :=
  hasDerivation_restrictedChart A C.ι₀ P.hδ₀ P.hA₀

/-- Its derivation is that of the connection on the curve. -/
theorem hasDerivation_rX₁ : A.connection.HasDerivation P.rX₁ P.δ₁ :=
  hasDerivation_restrictedChart A C.ι₁ P.hδ₁ P.hA₁

/-- Its derivation is that of the connection on the curve. -/
theorem hasDerivation_rX : A.connection.HasDerivation P.rX P.δ :=
  hasDerivation_restrictedChart A (chartInter C) P.hδ P.hA

end Derivations

end CurveRowCharts

end LanglandsSpectral.Internal

end
