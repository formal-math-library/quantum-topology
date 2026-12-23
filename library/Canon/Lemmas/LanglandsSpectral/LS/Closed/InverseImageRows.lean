import Canon.Lemmas.LanglandsSpectral.LS.Closed.InverseImageForms
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowSections

/-!
# Rows of inverse images of one-forms along maps of parameters

On a chart with a coordinate one-forms are rows of the algebra of the torsor.  Along a map of the
parameters and a map of torsors over it the inverse image of the form of a row is the form of the
image of the row.

## Main definitions

* `LanglandsSpectral.formRow`: the row of a one-form.

## Main results

* `LanglandsSpectral.isPullbackForm_chartFormsEquiv`
* `LanglandsSpectral.IsPullbackForm.formRow_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry TrivSqZeroExt BeilinsonDrinfeldGrassmannian
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst MapOver pullSection)
open AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (neighbourhoodMap preimage_firstFst_le)
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace LanglandsSpectral

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {S : Type u} [CommRing S] [Algebra k S] {R R' : Type u} [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] (γ : R →ₐ[k] R')
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j.left]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  (r : AffineRestriction P (prodChart j R)) (r' : AffineRestriction P' (prodChart j R'))
  {D : Derivation k S S}

omit [Algebra.FinitePresentation k H] [IsOpenImmersion j.left]
    [SmoothOfRelativeDimension 1 X.hom] in
/-- The charts of the neighbourhood map along a map of parameters. -/
theorem algHomEquivSpec_neighbourhoodChart_parameters :
    algHomEquivSpec (DualNumber.mapAlgHom (Algebra.TensorProduct.map γ (AlgHom.id k S)) 1) ≫
        neighbourhoodChart (R := R) j D =
      neighbourhoodChart (R := R') j D ≫ firstOver X ◁ algHomEquivSpec γ := by
  let ψ := Algebra.TensorProduct.map γ (AlgHom.id k S)
  have wψ : algHomEquivSpec ψ ≫ prodChart j R = prodChart j R' ≫ X ◁ algHomEquivSpec γ :=
    algHomEquivSpec_map_prodChart γ (g := AlgHom.id k S)
      (by rw [algHomEquivSpec_id, Category.id_comp])
  refine firstOver_whiskerRight_hom_ext ?_ ?_
  · rw [Category.assoc, neighbourhoodChart_firstFst, Category.assoc, whisker_exchange,
      reassoc_of% neighbourhoodChart_firstFst, Category.assoc, ← wψ, ← algHomEquivSpec_comp_assoc,
      ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun x => by ext <;> simp [ψ])
  · rw [Category.assoc, neighbourhoodChart_firstSnd, Category.assoc, whisker_exchange,
      reassoc_of% neighbourhoodChart_firstSnd, Category.assoc, ← wψ, ← algHomEquivSpec_comp_assoc,
      ← algHomEquivSpec_comp_assoc]
    refine congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun x => ?_)
    have hb : baseDerivation R' D (ψ x) = ψ (baseDerivation R D x) :=
      (ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.baseDerivation_map D γ x).trans
        (one_mul _)
    ext <;> simp [ψ, hb, -DualNumber.inr_eq_smul_eps]

variable {γ} {m : MapOver (X ◁ algHomEquivSpec γ) P' P} {U : X.left.Opens}
  (hU : (U : Set X.left) = Set.range j.left) {V : FDComod.{u, u} k H} {n : ℕ}
  (b : Module.Basis (Fin n) k V) [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S]
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  {F : AffineTorsor.Hom (Algebra.TensorProduct.map γ (AlgHom.id k S)) r.torsor r'.torsor}
  (hF : algHomEquivSpec F.toAlgHom ≫ r.point = r'.point ≫ m.hom)

include hF in
omit [SmoothOfRelativeDimension 1 X.hom] in
/-- **The inverse image of the form of a row is the form of its image.** -/
theorem formValueMap_chartFormsEquiv_pullback (h : openOver R' U ≤
      (X ◁ algHomEquivSpec γ).left ⁻¹ᵁ openOver R U)
    (v : r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) :
    formValueMap P' (A := CommRingCat.of R') (𝟙 _) V (openOver R' U)
        (chartFormsEquiv r' hU b D hD (F.mapRows v)) =
      ((P'.pullback (firstFst X ▷ _)).associatedBundle V).presheaf.map
        (homOfLE (preimage_firstFst_le h)).op (pullSection (neighbourhoodMap _ m) V
          (formValueMap P (A := CommRingCat.of R) (𝟙 _) V (openOver R U)
            (chartFormsEquiv r hU b D hD v))) := by
  let r₁ := neighbourhoodRestriction j P D
  let r₁' := neighbourhoodRestriction j P' D
  let ψ := Algebra.TensorProduct.map γ (AlgHom.id k S)
  let Φ := DualNumber.mapAlgHom ψ (1 : R' ⊗[k] S)
  obtain ⟨F₁, hF₁⟩ := r₁.exists_hom r₁' (neighbourhoodMap _ m)
    (algHomEquivSpec_neighbourhoodChart_parameters γ)
  have hcomp : F₁.toAlgHom.comp (neighbourhoodHom r D).toAlgHom =
      (neighbourhoodHom r' D).toAlgHom.comp F.toAlgHom := by
    refine r.algHom_ext ?_ (AlgHom.ext fun x => ?_)
    · rw [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, neighbourhoodHom_point,
        reassoc_of% hF₁, hF, reassoc_of% (neighbourhoodHom_point r' D)]
      exact congrArg (r₁'.point ≫ ·) (ConnectionAlongFst.neighbourhoodMap_ofPullback m).symm
    · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AffineTorsor.Hom.map_algebraMap]
      exact (F₁.map_algebraMap _).trans
        (congrArg _ (show Φ (inl x) = inl (ψ x) from by ext <;> simp [Φ, ψ]))
  obtain ⟨ho, hr⟩ := neighbourhoodChart_spec (R := R') D U hU hD
  refine (bijective_bundleRows (isBaseChange_point r₁') (neighbourhoodChart_mem hU D) b ho
    fun z hz => hr.ge hz).1 ?_
  refine Eq.trans ?_ (bundleRows_pullSection (isBaseChange_point r₁) (neighbourhoodChart_mem hU D)
    b (isBaseChange_point r₁') (neighbourhoodMap _ m) F₁ hF₁ (neighbourhoodChart_mem hU D)
    (preimage_firstFst_le h) _).symm
  refine (chartFormRows_chartFormsEquiv r' hU b D hD (F.mapRows v)).trans ?_
  refine Eq.trans ?_ (congrArg F₁.mapRows (chartFormRows_chartFormsEquiv r hU b D hD v)).symm
  exact ((mapRows_neg_inr_smul_of_comp (neighbourhoodHom r D)
    (show Φ (inr 1) = inr 1 from by ext <;> simp [Φ, ψ, -DualNumber.inr_eq_smul_eps])
    hcomp v).trans (by rw [one_smul])).symm

include hF in
omit [SmoothOfRelativeDimension 1 X.hom] in
/-- **Inverse images in rows**, of the forms as sections over their opens. -/
theorem isPullbackForm_chartFormsEquiv (h : openOver R' U ≤
      (X ◁ algHomEquivSpec γ).left ⁻¹ᵁ openOver R U)
    (v : r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) :
    IsPullbackForm m h
      (((ConnectionAlongFst.formsIso P (A := CommRingCat.of R) (𝟙 _) V).inv.hom.app
        (op (openOver R U))).hom (chartFormsEquiv r hU b D hD v))
      (((ConnectionAlongFst.formsIso P' (A := CommRingCat.of R') (𝟙 _) V).inv.hom.app
        (op (openOver R' U))).hom (chartFormsEquiv r' hU b D hD (F.mapRows v))) :=
  formValueMap_chartFormsEquiv_pullback r r' hU b hD hF h v

/-- The row of a one-form, seen as a section over its open. -/
abbrev formRow (x : Γ(ConnectionAlongFst.formsModule P V, openOver R U)) :
    r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i) :=
  (chartFormsEquiv r hU b D hD).symm
    (((ConnectionAlongFst.formsIso P (A := CommRingCat.of R) (𝟙 _) V).hom.hom.app
      (op (openOver R U))).hom x)

omit [SmoothOfRelativeDimension 1 X.hom] in
include hF in
/-- The row of an inverse image is the image of the row. -/
theorem IsPullbackForm.formRow_eq (h : openOver R' U ≤
      (X ◁ algHomEquivSpec γ).left ⁻¹ᵁ openOver R U)
    {x : Γ(ConnectionAlongFst.formsModule P V, openOver R U)}
    {μ : Γ(ConnectionAlongFst.formsModule P' V, openOver R' U)} (hμ : IsPullbackForm m h x μ) :
    formRow r' hU b hD μ = F.mapRows (formRow r hU b hD x) := by
  let I := ConnectionAlongFst.formsIso P (A := CommRingCat.of R) (𝟙 _) V
  let I' := ConnectionAlongFst.formsIso P' (A := CommRingCat.of R') (𝟙 _) V
  let v := (chartFormsEquiv r hU b D hD).symm ((I.hom.hom.app (op (openOver R U))).hom x)
  have hI : ∀ z, (I.inv.hom.app (op (openOver R U))).hom
      ((I.hom.hom.app (op (openOver R U))).hom z) = z := fun z =>
    ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.hom.app (op (openOver R U))) I.hom_inv_id) z
  have hI' : ∀ z, (I'.hom.hom.app (op (openOver R' U))).hom
      ((I'.inv.hom.app (op (openOver R' U))).hom z) = z := fun z =>
    ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.hom.app (op (openOver R' U))) I'.inv_hom_id) z
  have hx : (I.inv.hom.app (op (openOver R U))).hom (chartFormsEquiv r hU b D hD v) = x :=
    (congrArg _ ((chartFormsEquiv r hU b D hD).apply_symm_apply _)).trans (hI x)
  have h' := isPullbackForm_chartFormsEquiv r r' hU b hD hF h v
  rw [hx] at h'
  refine (LinearEquiv.symm_apply_eq _).2 ((congrArg (I'.hom.hom.app (op (openOver R' U))).hom
    (IsPullbackForm.unique (m := m) (h := h) hμ h')).trans ?_)
  exact hI' _

end LanglandsSpectral

end
