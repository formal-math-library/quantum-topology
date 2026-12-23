import Canon.Lemmas.LanglandsSpectral.ICN.RestrictionModel
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.FormRows
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.PointCharts

/-!
# The covariant derivative in rows over a chart

Over the inverse image in `X × Spec R` of a chart `Spec S ⟶ X` with a coordinate, the sections of
an associated bundle and the one-forms with values in it are, linearly over `R`, rows of the
algebra of the torsor.  For a connection with derivation `δ` the covariant derivative is `δ`
entrywise.  On a smaller chart rows restrict by the map of algebras, those of one-forms multiplied
by the ratio of the vector fields.

## Main definitions

* `LanglandsSpectral.chartRowsEquiv`: sections as rows.
* `LanglandsSpectral.chartFormsEquiv`: one-forms as rows.

## Main results

* `LanglandsSpectral.covariantDerivative_chartRowsEquiv`
* `LanglandsSpectral.map_chartRowsEquiv`, `LanglandsSpectral.map_chartFormsEquiv`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
  AlgebraicGeometry TrivSqZeroExt BeilinsonDrinfeldGrassmannian
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst MapOver pullSection)
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped TensorProduct

namespace LanglandsSpectral

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {S : Type u} [CommRing S] [Algebra k S] {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j.left]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (r : AffineRestriction P (prodChart j R)) {U : X.left.Opens}
  (hU : (U : Set X.left) = Set.range j.left) {V : FDComod.{u, u} k H} {n : ℕ}
  (b : Module.Basis (Fin n) k V)

variable (R) in
/-- The open of `X × Spec R` over an open of `X`. -/
abbrev openOver (U : X.left.Opens) : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left.Opens :=
  (fst X _).left ⁻¹ᵁ U

variable (P V) in
/-- The sections of the associated bundle, over the parameters. -/
abbrev chartSections (W : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left.Opens) :
    ModuleCat.{u} R :=
  ((ConnectionAlongFst.scalars (X := X) (S := (Spec (.of R)).asOver (Spec (.of k)))
    (A := CommRingCat.of R) (𝟙 _)).obj (P.associatedBundle V)).obj.obj (op W)

variable (P V) in
/-- The one-forms with values in the associated bundle, over the parameters. -/
abbrev chartForms (W : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left.Opens) :
    ModuleCat.{u} R :=
  (ConnectionAlongFst.oneForms P (A := CommRingCat.of R) (𝟙 _) V).obj.obj (op W)

omit [IsSeparated X.hom] [IsOpenImmersion j.left] in
include hU in
/-- The chart of the product lands over the chart. -/
theorem prodChart_mem (x : ((Spec (.of (R ⊗[k] S))).asOver (Spec (.of k))).left) :
    (prodChart j R).left x ∈ openOver R U :=
  (range_prodChart_eq j U hU).le ⟨x, rfl⟩

omit [IsOpenImmersion j.left] [IsSeparated X.hom] in
/-- A constant in the chart of the product. -/
theorem chartFunction_bundleConstant {W : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left.Opens}
    (hW : ∀ x, (prodChart j R).left x ∈ W) (a : R) :
    chartFunction (prodChart j R) hW (bundleConstant (A := CommRingCat.of R) (𝟙 _) W a) =
      algebraMap R (R ⊗[k] S) a := by
  have h := chartFunction_globalScalars (s := snd X ((Spec (.of R)).asOver (Spec (.of k))))
    (prodChart_snd j R) hW a
  rw [← Category.comp_id (snd X ((Spec (.of R)).asOver (Spec (.of k)))).left] at h
  exact h

/-- The rows of a section, linearly over the parameters. -/
def chartRowsMap : chartSections P V (openOver R U) →ₗ[R]
    r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i) where
  toFun s := bundleRows (isBaseChange_point r) (prodChart_mem hU) b
    (sectionValueMap P (A := CommRingCat.of R) (𝟙 _) V (openOver R U) s)
  map_add' s t := by rw [map_add, map_add]
  map_smul' a s := by
    refine (congrArg (bundleRows (isBaseChange_point r) (prodChart_mem hU) b)
      (sectionValueMap_smul (P := P) (A := CommRingCat.of R) (𝟙 _) V (W := openOver R U) a
        s)).trans ?_
    refine (bundleRows_smul (isBaseChange_point r) (prodChart_mem hU) b _ _).trans ?_
    rw [chartFunction_bundleConstant (prodChart_mem hU) a]
    rfl

omit [IsSeparated X.hom] in
/-- The rows of a section are all the rows, each once. -/
theorem bijective_chartRowsMap : Function.Bijective (chartRowsMap r hU b) :=
  (bijective_bundleRows (isBaseChange_point r) (prodChart_mem hU) b
    (isOpenImmersion_prodChart j) fun _ hx => (range_prodChart_eq j U hU).ge hx).comp
      (bijective_sectionValueMap (P := P) (A := CommRingCat.of R) (𝟙 _) V (openOver R U))

/-- **Rows as sections of the associated bundle over a chart.** -/
def chartRowsEquiv :
    (r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) ≃ₗ[R]
      chartSections P V (openOver R U) :=
  (LinearEquiv.ofBijective (chartRowsMap r hU b) (bijective_chartRowsMap r hU b)).symm

omit [IsSeparated X.hom] in
/-- The rows of the section of rows. -/
theorem bundleRows_chartRowsEquiv
    (v : r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) :
    bundleRows (isBaseChange_point r) (prodChart_mem hU) b (sectionValueMap P
      (A := CommRingCat.of R) (𝟙 _) V (openOver R U) (chartRowsEquiv r hU b v)) = v :=
  (LinearEquiv.ofBijective (chartRowsMap r hU b) (bijective_chartRowsMap r hU b)).apply_symm_apply v

section Forms

variable (D : Derivation k S S)

variable (P j) in
/-- An algebra of the inverse image of the torsor over the chart of the neighbourhood. -/
def neighbourhoodRestriction :
    AffineRestriction (P.pullback (firstFst X ▷ (Spec (.of R)).asOver (Spec (.of k))))
      (neighbourhoodChart j D) :=
  (SchemeTorsor.exists_affineRestriction _ _).some

/-- The map from the algebra of the torsor to that over the chart of the neighbourhood. -/
def neighbourhoodHom : AffineTorsor.Hom (inlAlgHom k (R ⊗[k] S) (R ⊗[k] S)) r.torsor
    (neighbourhoodRestriction j P D).torsor :=
  (exists_neighbourhoodHom r (neighbourhoodRestriction j P D)).choose

omit [Algebra.FinitePresentation k H] [IsOpenImmersion j.left] in
/-- It is the projection on points. -/
theorem neighbourhoodHom_point :
    algHomEquivSpec (neighbourhoodHom r D).toAlgHom ≫ r.point =
      (neighbourhoodRestriction j P D).point ≫ P.pullbackFst _ :=
  (exists_neighbourhoodHom r (neighbourhoodRestriction j P D)).choose_spec

omit [IsOpenImmersion j.left] in
include hU in
/-- The chart of the neighbourhood lands over the chart. -/
theorem neighbourhoodChart_mem
    (x : ((Spec (.of (DualNumber (R ⊗[k] S)))).asOver (Spec (.of k))).left) :
    (neighbourhoodChart j D).left x ∈
      (firstFst X ▷ (Spec (.of R)).asOver (Spec (.of k))).left ⁻¹ᵁ openOver R U :=
  left_mem_preimage_of_comp_eq (neighbourhoodChart_firstFst (R := R) j D) (prodChart_mem hU) x

variable (P) in
/-- The rows on the chart of the neighbourhood of a one-form. -/
abbrev chartFormRows : chartForms P V (openOver R U) →+
    (neighbourhoodRestriction j P D).torsor.rows
      fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i) :=
  formRows (Z := (Spec (.of R)).asOver (Spec (.of k))) (A := CommRingCat.of R) (𝟙 _)
    (isBaseChange_point (neighbourhoodRestriction j P D)) (neighbourhoodChart_mem hU D) b

variable [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S]
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)

include hU hD in
/-- The rows of one-forms are injective. -/
theorem chartFormRows_injective : Function.Injective (chartFormRows P (V := V) hU b D) := by
  obtain ⟨ho, hr⟩ := neighbourhoodChart_spec (R := R) D U hU hD
  exact formRows_injective _ _ b ho fun z hz => hr.ge hz

include hD in
/-- Rows are one-forms, linearly over the parameters. -/
private theorem exists_chartFormsEquiv :
    ∃ e : (r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) ≃ₗ[R]
        chartForms P V (openOver R U),
      ∀ v, chartFormRows P hU b D (e v) =
        (-inr 1 : DualNumber (R ⊗[k] S)) • (neighbourhoodHom r D).mapRows v := by
  have hN := neighbourhoodChart_spec (R := R) D U hU hD
  have hf := exists_diagonalHom (neighbourhoodHom_point r D)
  have he := exists_formsEquiv
    (Z := (Spec (.of R)).asOver (Spec (.of k))) (A := CommRingCat.of R) (sA := 𝟙 _) b
    (isBaseChange_point r) (isBaseChange_point (neighbourhoodRestriction j P D))
    (neighbourhoodChart_mem hU D) (prodChart_mem hU) (isOpenImmersion_prodChart j)
    (fun y hy => (range_prodChart_eq j U hU).ge hy) hN.1 (fun z hz => hN.2.ge hz)
    (neighbourhoodChart_firstFst j D).symm hf.choose_spec.1 hf.choose_spec.2
  exact ⟨{ he.choose with
    map_smul' := fun a v => (congrArg (fun c => he.choose (c • v))
      (chartFunction_bundleConstant (prodChart_mem hU) a).symm).trans (he.choose_spec.2 a v) },
    he.choose_spec.1⟩

/-- **Rows as one-forms with values in the associated bundle over a chart with a coordinate.** -/
def chartFormsEquiv :
    (r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) ≃ₗ[R]
      chartForms P V (openOver R U) :=
  (exists_chartFormsEquiv r hU b D hD).choose

/-- The rows on the neighbourhood of the form of rows. -/
theorem chartFormRows_chartFormsEquiv
    (v : r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) :
    chartFormRows P hU b D (chartFormsEquiv r hU b D hD v) =
      (-inr 1 : DualNumber (R ⊗[k] S)) • (neighbourhoodHom r D).mapRows v :=
  (exists_chartFormsEquiv r hU b D hD).choose_spec v

variable {C : P.ConnectionAlongFst} {δ : Derivation k r.torsor.A r.torsor.A}

/-- **The covariant derivative is the derivation of the connection entrywise.** -/
theorem covariantDerivative_chartRowsEquiv
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ) (hC : C.HasDerivation r δ)
    (v w : r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i))
    (hw : ∀ i, (w : Fin n → r.torsor.A) i = δ ((v : Fin n → r.torsor.A) i)) :
    ((C.covariantDerivative (A := CommRingCat.of R) (𝟙 _) V).hom.app (op (openOver R U))).hom
        (chartRowsEquiv r hU b v) =
      chartFormsEquiv r hU b D hD w := by
  refine chartFormRows_injective (P := P) hU b D hD ?_
  obtain ⟨f₂, hf₂, hf₂'⟩ := exists_transportHom hδ hC (neighbourhoodHom_point r D)
  refine ((formRows_covariantDerivative
    (Z := (Spec (.of R)).asOver (Spec (.of k))) (A := CommRingCat.of R) (sA := 𝟙 _)
    (isBaseChange_point (neighbourhoodRestriction j P D)) (neighbourhoodChart_mem hU D) b
    (isBaseChange_point r) C (prodChart_mem hU) (neighbourhoodHom_point r D) hf₂
    (chartRowsEquiv r hU b v)).trans ?_).trans (chartFormRows_chartFormsEquiv r hU b D hD w).symm
  rw [bundleRows_chartRowsEquiv r hU b v]
  exact mapRows_sub_eq (neighbourhoodHom r D) hf₂' hw

end Forms

section Restriction

variable {S' : Type u} [CommRing S'] [Algebra k S']
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j'.left]
  (r' : AffineRestriction P (prodChart j' R)) {U' : X.left.Opens}
  (hU' : (U' : Set X.left) = Set.range j'.left) (h : U' ≤ U) {φ : S →ₐ[k] S'}
  {F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) φ) r.torsor r'.torsor}
  (hF : algHomEquivSpec F.toAlgHom ≫ r.point = r'.point)

omit [IsSeparated X.hom] in
include hF in
/-- **On a smaller chart rows of sections restrict by the map of algebras.** -/
theorem map_chartRowsEquiv
    (v : r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) :
    (((ConnectionAlongFst.scalars (X := X) (A := CommRingCat.of R) (𝟙 _)).obj
      (P.associatedBundle V)).obj.map
        (homOfLE ((fst X _).left.preimage_mono h : openOver R U' ≤ openOver R U)).op).hom
        (chartRowsEquiv r hU b v) =
      chartRowsEquiv r' hU' b (F.mapRows v) :=
  (bijective_chartRowsMap r' hU' b).1
    ((((congrArg (bundleRows (isBaseChange_point r') (prodChart_mem hU') b)
      (sectionValueMap_map (P := P) (A := CommRingCat.of R) (𝟙 _) V (W := openOver R U)
        (W' := openOver R U') ((fst X _).left.preimage_mono h)
        (chartRowsEquiv r hU b v))).trans
      (bundleRows_map (isBaseChange_point r) (prodChart_mem hU) b (isBaseChange_point r')
        (prodChart_mem hU') F hF ((fst X _).left.preimage_mono h) _)).trans
        (congrArg F.mapRows (bundleRows_chartRowsEquiv r hU b v))).trans
      (bundleRows_chartRowsEquiv r' hU' b (F.mapRows v)).symm)

variable {D : Derivation k S S} {D' : Derivation k S' S'} {f : S'}
  (hf : ∀ a, D' (φ a) = f * φ (D a)) (w : algHomEquivSpec φ ≫ j = j')
  [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S]
  [Algebra (Polynomial k) S'] [IsScalarTower k (Polynomial k) S']
  [Algebra.FormallyEtale (Polynomial k) S']
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  (hD' : D' (algebraMap (Polynomial k) S' Polynomial.X) = 1)

omit [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  [Algebra (Polynomial k) S'] [IsScalarTower k (Polynomial k) S']
  [Algebra.FormallyEtale (Polynomial k) S'] in
include hf w in
/-- The charts of the neighbourhood map along a map of charts. -/
theorem algHomEquivSpec_mapAlgHom_neighbourhoodChart :
    algHomEquivSpec (DualNumber.mapAlgHom (Algebra.TensorProduct.map (AlgHom.id k R) φ)
      ((1 : R) ⊗ₜ[k] f)) ≫ neighbourhoodChart j D = neighbourhoodChart j' D' := by
  set ψ := Algebra.TensorProduct.map (AlgHom.id k R) φ with hψ
  have wψ : algHomEquivSpec ψ ≫ prodChart j R = prodChart j' R := by
    rw [hψ, algHomEquivSpec_map_prodChart (AlgHom.id k R) (g := φ) w, algHomEquivSpec_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  refine firstOver_whiskerRight_hom_ext ?_ ?_
  · rw [Category.assoc, neighbourhoodChart_firstFst, neighbourhoodChart_firstFst, ← wψ,
      ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun x => by ext <;> simp)
  · rw [Category.assoc, neighbourhoodChart_firstSnd, neighbourhoodChart_firstSnd, ← wψ,
      ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    refine congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun x => ?_)
    have hb : baseDerivation R D' (ψ x) = ((1 : R) ⊗ₜ[k] f) * ψ (baseDerivation R D x) :=
      ClassicalLanglands.LocalSystemPoint.baseDerivation_map_chart R hf x
    ext <;> simp [hb, mul_comm, -DualNumber.inr_eq_smul_eps]

include hF hf w in
/-- **On a smaller chart rows of one-forms restrict by the map of algebras times the ratio of the
vector fields.** -/
theorem map_chartFormsEquiv
    (v : r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) :
    ((ConnectionAlongFst.oneForms P (A := CommRingCat.of R) (𝟙 _) V).obj.map
        (homOfLE ((SemiCartesianMonoidalCategory.fst X _).left.preimage_mono h : openOver R U' ≤
          openOver R U)).op).hom
        (chartFormsEquiv r hU b D hD v) =
      chartFormsEquiv r' hU' b D' hD' (((1 : R) ⊗ₜ[k] f : R ⊗[k] S') • F.mapRows v) := by
  let r₁ := neighbourhoodRestriction j P D
  let r₁' := neighbourhoodRestriction j' P D'
  let ψ := Algebra.TensorProduct.map (AlgHom.id k R) φ
  let Φ := DualNumber.mapAlgHom ψ ((1 : R) ⊗ₜ[k] f)
  obtain ⟨F₁, hF₁⟩ := r₁.exists_hom_of_mapOver r₁' (MapOver.ofPullback _ _)
    (algHomEquivSpec_mapAlgHom_neighbourhoodChart hf w : algHomEquivSpec Φ ≫ _ = _)
  have hcomp : F₁.toAlgHom.comp (neighbourhoodHom r D).toAlgHom =
      (neighbourhoodHom r' D').toAlgHom.comp F.toAlgHom := by
    refine r.algHom_ext ?_ (AlgHom.ext fun x => ?_)
    · rw [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, neighbourhoodHom_point,
        reassoc_of% hF₁, hF, neighbourhoodHom_point]
      exact (Category.assoc _ _ _).symm
    · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AffineTorsor.Hom.map_algebraMap]
      exact (F₁.map_algebraMap _).trans
        (congrArg _ (show Φ (inl x) = inl (ψ x) from by ext <;> simp [Φ, ψ]))
  refine chartFormRows_injective (P := P) hU' b D' hD' ?_
  refine ((formRows_map
    (Z := (Spec (.of R)).asOver (Spec (.of k))) (A := CommRingCat.of R) (sA := 𝟙 _)
    (isBaseChange_point r₁)
    (neighbourhoodChart_mem hU D) b (isBaseChange_point r₁') (neighbourhoodChart_mem hU' D') F₁ hF₁
    ((SemiCartesianMonoidalCategory.fst X _).left.preimage_mono h) _).trans
      (congrArg F₁.mapRows (chartFormRows_chartFormsEquiv r hU b D hD v))).trans ?_
  refine Eq.trans ?_ (chartFormRows_chartFormsEquiv r' hU' b D' hD' _).symm
  exact mapRows_neg_inr_smul_of_comp (neighbourhoodHom r D)
    (show Φ (inr 1) = inr ((1 : R) ⊗ₜ[k] f) from by
      ext <;> simp [Φ, ψ, -DualNumber.inr_eq_smul_eps]) hcomp v

end Restriction

end LanglandsSpectral

end
