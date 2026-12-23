import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowSections
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowsAlong
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AlongRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionPairing

/-!
# Rows of one-forms along a reduction

Let a torsor of `Spec H'` map to one of `Spec H` along a map of groups.  Over a chart the adjoint
sections of the first with the image of an adjoint section of the second along the differential
have the rows that correspond by the differential, and so do one-forms with values in the adjoint
bundles on a chart with a coordinate.

## Main results

* `LanglandsSpectral.apply_formOfRow_bundleRows`: rows of sections of the adjoint bundles.
* `LanglandsSpectral.exists_neighbourhoodHomAlong`: the map on the chart of the neighbourhood.
* `LanglandsSpectral.differentialRowsLinear_chartFormsEquiv_symm`: rows of one-forms.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
  AlgebraicGeometry TrivSqZeroExt BeilinsonDrinfeldGrassmannian
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst bundleMap)
open RightComodule (formOfRow formOfRow_apply comp_formOfRow)
open HopfAlgebra (AffineTorsor PointDerivation adjointComodule antipode)
open scoped TensorProduct

namespace LanglandsSpectral

attribute [local instance] AffineTorsor.rowsModule

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H']
  {π : H →ₐc[k] H'} {n n' : ℕ} (b : Module.Basis (Fin n) k (PointDerivation k H))
  (b' : Module.Basis (Fin n') k (PointDerivation k H'))

section Sections

variable {Y : Over (Spec (CommRingCat.of k))}
  {P' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} (w : TorsorMapAlong π P' P)
  {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B} {T' : AffineTorsor k H' B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
  {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} (hq : IsBaseChange T.torsor P j q)
  {q' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ P'.tot} (hq' : IsBaseChange T'.torsor P' j q')
  {f : HomAlong π (AlgHom.id k B) T T'} (hf : algHomEquivSpec f.toAlgHom ≫ q = q' ≫ w.hom)
  {U : Y.left.Opens} (hU : ∀ x, j.left x ∈ U)

include hf in
/-- **Adjoint sections corresponding by the differential have corresponding rows**: the form of
the rows of the section of the torsor goes to that of the section of the reduction after the map
of groups. -/
theorem apply_formOfRow_bundleRows (s : Γ(P.associatedBundle (adjointComodule k H), U))
    (s' : Γ(P'.associatedBundle (adjointComodule k H'), U))
    (hs : (w.bundleRestrict (adjointComodule k H)).app U s =
      (P'.bundleMap (adjointRestrict π)).app U s') (h : H) :
    f.toAlgHom (formOfRow b (bundleRows hq hU (V := adjointComodule k H) b s : Fin n → T.A) h) =
      formOfRow b' (bundleRows hq' hU (V := adjointComodule k H') b' s' : Fin n' → T'.A)
        ((π : H →ₐ[k] H') h) := by
  let t : totalSections Y.hom P.proj.left U →ₐ[k] totalSections Y.hom P'.proj.left U :=
    totalPullback Y.hom Y.hom P.proj.left P'.proj.left (𝟙 Y.left) (Category.id_comp _)
      w.hom.left w.left_proj U
  let F := funMap hq hU
  let F' := funMap hq' hU
  have ht : ∀ a, F' (t a) = f.toAlgHom (F a) := fun a => by
    refine (specPullback_overMap (A := T') (Z := P'.tot.left) (Z' := P.tot.left)
      (z := P'.proj.left ≫ Y.hom) (z' := P.proj.left ≫ Y.hom) a).trans ?_
    exact specPullback_comp (A := T) (B := T') f.toAlgHom (congrArg (fun g => g.left) hf) a
  let z : totalSections Y.hom P.proj.left U ⊗[k] PointDerivation k H :=
    (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj (adjointComodule k H)
      U from s).1
  let z' : totalSections Y.hom P'.proj.left U ⊗[k] PointDerivation k H' :=
    (show equivariantSections Y.hom P'.proj.left P'.schemeAct P'.schemeAct_proj
      (adjointComodule k H') U from s').1
  have hz : t.toLinearMap.rTensor (PointDerivation k H) z =
      (PointDerivation.map π).toLinearMap.lTensor _ z' :=
    congrArg Subtype.val hs
  let Φ : totalSections Y.hom P'.proj.left U ⊗[k] PointDerivation k H →ₗ[k] T'.A :=
    TensorProduct.lift (LinearMap.mk₂ k (fun a ξ => PointDerivation.toForm k H ξ h • F' a)
      (fun _ _ _ => by simp) (fun c a ξ => by rw [map_smul, smul_comm])
      (fun _ _ _ => by simp [add_smul]) (fun _ _ _ => by simp [mul_smul]))
  have hΦ : ∀ a ξ, Φ (a ⊗ₜ ξ) = PointDerivation.toForm k H ξ h • F' a := fun _ _ => rfl
  have hP : ∀ z : totalSections Y.hom P.proj.left U ⊗[k] PointDerivation k H,
      f.toAlgHom (formOfRow b (fun i => F (TensorProduct.equivFinsuppOfBasisRight b z i)) h) =
        Φ (t.toLinearMap.rTensor _ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp [formOfRow_apply]
    | add x y hx hy =>
      simp only [formOfRow_apply] at hx hy ⊢
      simp only [map_add, Finsupp.add_apply, smul_add, Finset.sum_add_distrib, map_add, hx, hy]
    | tmul a ξ =>
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, formOfRow_apply, map_sum]
      refine Eq.trans ?_ ((hΦ (t a) ξ).trans (congrArg (_ • ·) (ht a))).symm
      conv_rhs => rw [← b.sum_repr ξ, map_sum, LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
      simp [smul_smul, mul_comm]
  have hP' : ∀ z : totalSections Y.hom P'.proj.left U ⊗[k] PointDerivation k H',
      formOfRow b' (fun i => F' (TensorProduct.equivFinsuppOfBasisRight b' z i))
          ((π : H →ₐ[k] H') h) =
        Φ ((PointDerivation.map π).toLinearMap.lTensor _ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp [formOfRow_apply]
    | add x y hx hy =>
      simp only [formOfRow_apply] at hx hy ⊢
      simp only [map_add, Finsupp.add_apply, smul_add, Finset.sum_add_distrib, hx, hy]
    | tmul a ξ =>
      rw [LinearMap.lTensor_tmul, formOfRow_apply]
      refine Eq.trans ?_ (hΦ a (PointDerivation.map π ξ)).symm
      rw [PointDerivation.toForm_map]
      conv_rhs => rw [← b'.sum_repr ξ]
      simp only [map_sum, LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
      simp [smul_smul, mul_comm]
  exact (hP z).trans ((congrArg Φ hz).trans (hP' z').symm)

end Sections

omit [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H'] in
/-- The differential commutes with maps of torsors that commute with the maps along the map of
groups. -/
theorem HomAlong.differentialRows_mapRows [Algebra.FiniteType k H] [Algebra.FiniteType k H']
    {d : Fin n → Fin n → H} (hb : ∀ j, HopfAlgebra.adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    {d' : Fin n' → Fin n' → H'}
    (hb' : ∀ j, HopfAlgebra.adjointCoact k H' (b' j) = ∑ i, b' i ⊗ₜ d' i j)
    (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
    {B B₁ : Type u} [CommRing B] [Algebra k B] [CommRing B₁] [Algebra k B₁] {φ : B →ₐ[k] B₁}
    {T : AffineTorsor k H B} {T₁ : AffineTorsor k H B₁} {T' : AffineTorsor k H' B}
    {T₁' : AffineTorsor k H' B₁} (f : HomAlong π (AlgHom.id k B) T T')
    (f₁ : HomAlong π (AlgHom.id k B₁) T₁ T₁') (N : AffineTorsor.Hom φ T T₁)
    (N' : AffineTorsor.Hom φ T' T₁')
    (hN : f₁.toAlgHom.comp N.toAlgHom = N'.toAlgHom.comp f.toAlgHom)
    (v : T'.rows fun i l ↦ antipode k (d' l i)) :
    f₁.differentialRows hb hb' hd (N'.mapRows v) =
      N.mapRows (f.differentialRows hb hb' hd v) := by
  refine f₁.differentialRows_eq_of_apply hb hb' hd fun h => ?_
  show f₁.toAlgHom (formOfRow b (N.toAlgHom ∘ _) h) = formOfRow b' (N'.toAlgHom ∘ _) _
  rw [← LinearMap.congr_fun (comp_formOfRow b N.toAlgHom _) h,
    ← LinearMap.congr_fun (comp_formOfRow b' N'.toAlgHom _) ((π : H →ₐ[k] H') h)]
  exact (DFunLike.congr_fun hN _).trans
    (congrArg N'.toAlgHom (f.apply_formOfRow_differentialRows hb hb' hd v h))

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j.left]
  {P' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (w : TorsorMapAlong π P' P) (r : AffineRestriction P (prodChart j R))
  (r' : AffineRestriction P' (prodChart j R)) {f : HomAlong π (AlgHom.id k (R ⊗[k] S))
    r.torsor r'.torsor} (hf : algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ w.hom)
  {U : X.left.Opens} (hU : (U : Set X.left) = Set.range j.left) {D : Derivation k S S}
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)

omit [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S] [IsOpenImmersion j.left] in
/-- One-forms corresponding by the differential have corresponding values on the neighbourhood. -/
theorem bundleRestrict_formValueMap
    (W : (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left.Opens)
    (m : chartForms P (adjointComodule k H) W) (m' : chartForms P' (adjointComodule k H') W)
    (hm : (((ConnectionAlongFst.scalars (X := X) (A := CommRingCat.of R) (𝟙 _)).map
          (w.formsRestrict (adjointComodule k H))).hom.app (op W)).hom
        (((ConnectionAlongFst.formsIso P (A := CommRingCat.of R) (𝟙 _)
          (adjointComodule k H)).inv.hom.app (op W)).hom m) =
      (((ConnectionAlongFst.scalars (X := X) (A := CommRingCat.of R) (𝟙 _)).map
          (ConnectionAlongFst.formsMap P' (adjointRestrict π))).hom.app (op W)).hom
        (((ConnectionAlongFst.formsIso P' (A := CommRingCat.of R) (𝟙 _)
          (adjointComodule k H')).inv.hom.app (op W)).hom m')) :
    ((w.pullback (firstFst X ▷ _)).bundleRestrict (adjointComodule k H)).app _
        (formValueMap P (A := CommRingCat.of R) (𝟙 _) (adjointComodule k H) W m) =
      ((P'.pullback (firstFst X ▷ _)).bundleMap (adjointRestrict π)).app _
        (formValueMap P' (A := CommRingCat.of R) (𝟙 _) (adjointComodule k H') W m') :=
  (w.formValue_formsRestrict _ _).symm.trans
    ((congrArg (ConnectionAlongFst.formValue _) hm).trans
      (ConnectionAlongFst.formValue_formsMap P' _ _))

omit [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H']
  [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S] [IsOpenImmersion j.left] in
include hf in
/-- The map along the map of groups extends to the algebras on the chart of the neighbourhood. -/
theorem exists_neighbourhoodHomAlong (D : Derivation k S S) :
    ∃ f₁ : HomAlong π (AlgHom.id k (DualNumber (R ⊗[k] S)))
        (neighbourhoodRestriction j P D).torsor (neighbourhoodRestriction j P' D).torsor,
      algHomEquivSpec f₁.toAlgHom ≫ (neighbourhoodRestriction j P D).point =
          (neighbourhoodRestriction j P' D).point ≫ (w.pullback (firstFst X ▷ _)).hom ∧
        f₁.toAlgHom.comp (neighbourhoodHom r D).toAlgHom =
          (neighbourhoodHom r' D).toAlgHom.comp f.toAlgHom := by
  obtain ⟨f₁, hf₁⟩ := exists_homAlong_point (w.pullback (firstFst X ▷ _))
    (neighbourhoodRestriction j P D) (neighbourhoodRestriction j P' D)
  refine ⟨f₁, hf₁, r.algHom_ext ?_ (AlgHom.ext fun x => ?_)⟩
  · rw [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, neighbourhoodHom_point,
      reassoc_of% hf₁, hf, reassoc_of% neighbourhoodHom_point r' D]
    exact congrArg ((neighbourhoodRestriction j P' D).point ≫ ·)
      (w.pullback_hom_pullbackFst _).symm
  · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AffineTorsor.Hom.map_algebraMap,
      HomAlong.map_algebraMap, AlgHom.id_apply]

include hf in
/-- **One-forms corresponding by the differential have corresponding rows.**  If the restriction
of a one-form is the image by the differential of a one-form of the reduction, its row is the
image by the differential of the row of that one. -/
theorem differentialRowsLinear_chartFormsEquiv_symm
    (m : chartForms P (adjointComodule k H) (openOver R U))
    (m' : chartForms P' (adjointComodule k H') (openOver R U))
    (hm : (((ConnectionAlongFst.scalars (X := X) (A := CommRingCat.of R) (𝟙 _)).map
          (w.formsRestrict (adjointComodule k H))).hom.app (op (openOver R U))).hom
        (((ConnectionAlongFst.formsIso P (A := CommRingCat.of R) (𝟙 _)
          (adjointComodule k H)).inv.hom.app (op (openOver R U))).hom m) =
      (((ConnectionAlongFst.scalars (X := X) (A := CommRingCat.of R) (𝟙 _)).map
          (ConnectionAlongFst.formsMap P' (adjointRestrict π))).hom.app
            (op (openOver R U))).hom
        (((ConnectionAlongFst.formsIso P' (A := CommRingCat.of R) (𝟙 _)
          (adjointComodule k H')).inv.hom.app (op (openOver R U))).hom m')) :
    f.differentialRowsLinear (FDComod.coact_basis (adjointComodule k H) b)
        (FDComod.coact_basis (adjointComodule k H') b')
        (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
        ((chartFormsEquiv r' hU (V := adjointComodule k H') b' D hD).symm m') =
      (chartFormsEquiv r hU (V := adjointComodule k H) b D hD).symm m := by
  let hb := FDComod.coact_basis (adjointComodule k H) b
  let hb' := FDComod.coact_basis (adjointComodule k H') b'
  let hd := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  obtain ⟨v', rfl⟩ : ∃ v', chartFormsEquiv r' hU (V := adjointComodule k H') b' D hD v' = m' :=
    ⟨_, LinearEquiv.apply_symm_apply _ m'⟩
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.eq_symm_apply]
  refine chartFormRows_injective (P := P) hU (V := adjointComodule k H) b D hD
    ((chartFormRows_chartFormsEquiv r hU (V := adjointComodule k H) b D hD _).trans ?_)
  let r₁ := neighbourhoodRestriction j P D
  let r₁' := neighbourhoodRestriction j P' D
  let N := neighbourhoodHom r D
  let N' := neighbourhoodHom r' D
  let wN := w.pullback (firstFst X ▷ (Spec (.of R)).asOver (Spec (.of k)))
  obtain ⟨f₁, hf₁, hcomm⟩ := exists_neighbourhoodHomAlong w r r' hf D
  refine Eq.trans ?_ (f₁.differentialRows_eq_of_apply hb hb' hd
    (v := chartFormRows P' (V := adjointComodule k H') hU b' D
      (chartFormsEquiv r' hU (V := adjointComodule k H') b' D hD v'))
    fun h => apply_formOfRow_bundleRows b b' wN (isBaseChange_point r₁) (isBaseChange_point r₁')
      hf₁ (neighbourhoodChart_mem hU D) _ _ ?_ h)
  · exact ((congrArg (f₁.differentialRows hb hb' hd) (chartFormRows_chartFormsEquiv r' hU
      (V := adjointComodule k H') b' D hD v')).trans ((map_smul _ _ _).trans
        (congrArg _ (HomAlong.differentialRows_mapRows b b' hb hb' hd f f₁ N N' hcomm v')))).symm
  · exact bundleRestrict_formValueMap w (openOver R U) m _ hm

end LanglandsSpectral

end
