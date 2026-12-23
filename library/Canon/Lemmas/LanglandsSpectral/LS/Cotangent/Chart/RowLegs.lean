import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowSections
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.SplitRows

/-!
# Horizontal rows and rows modulo derivatives

On a chart with a coordinate the horizontal sections of an associated bundle are the rows killed
by the derivation of the connection, and the one-forms modulo derivatives are the rows modulo
derivatives.  On a smaller chart the rows restrict by the map of algebras, those of one-forms
multiplied by the ratio of the vector fields, and these descend to both.

## Main definitions

* `LanglandsSpectral.scaledRowsMap`: a multiple of the map of rows, over the parameters.
* `LanglandsSpectral.horizontalRowsMap`, `LanglandsSpectral.rowClassesMap`: restriction.
* `LanglandsSpectral.horizontalSections`, `LanglandsSpectral.formClasses`: the two descriptions.

## Main results

* `LanglandsSpectral.range_horizontalSections`, `LanglandsSpectral.ker_formClasses`
* `LanglandsSpectral.map_horizontalSections`, `LanglandsSpectral.formClasses_map`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
  AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst)
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace LanglandsSpectral

attribute [local instance] AffineTorsor.rowsModule

section Rows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R]
  [Algebra k R] {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {φ : S →ₐ[k] S'} {T : AffineTorsor k H (R ⊗[k] S)} {T' : AffineTorsor k H (R ⊗[k] S')}
  (F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) φ) T T') {n : ℕ}
  {c : Fin n → Fin n → H}

/-- A multiple of the map of rows of a restriction is linear over the parameters. -/
def scaledRowsMap (e : S') : T.rows c →ₗ[R] T'.rows c where
  toFun v := ((1 : R) ⊗ₜ[k] e) • F.mapRows v
  map_add' v w := by rw [map_add, smul_add]
  map_smul' a v := by
    show ((1 : R) ⊗ₜ[k] e) • F.mapRows (algebraMap R (R ⊗[k] S) a • v) =
      algebraMap R (R ⊗[k] S') a • ((1 : R) ⊗ₜ[k] e) • F.mapRows v
    rw [F.mapRows_smul, smul_comm, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl

/-- The scaled map of a row. -/
theorem scaledRowsMap_apply (e : S') (v : T.rows c) :
    scaledRowsMap F e v = ((1 : R) ⊗ₜ[k] e) • F.mapRows v :=
  rfl

/-- The map scaled by one is the map of rows. -/
theorem scaledRowsMap_one (v : T.rows c) : scaledRowsMap F 1 v = F.mapRows v := by
  rw [scaledRowsMap_apply, ← Algebra.TensorProduct.one_def, one_smul]

variable {D : Derivation k S S} {D' : Derivation k S' S'} {δ : Derivation k T.A T.A}
  {δ' : Derivation k T'.A T'.A} (hδ : T.IsConnectionOver (baseDerivation R D) δ)
  (hδ' : T'.IsConnectionOver (baseDerivation R D') δ') {f : S'}
  (hF : F.IsRestriction ((1 : R) ⊗ₜ[k] f) δ δ')

include hF in
/-- The derivative commutes with restriction up to the ratio. -/
theorem rowsDerivativeLinear_scaledRowsMap (v : T.rows c) :
    rowsDerivativeLinear hδ' (scaledRowsMap F 1 v) =
      scaledRowsMap F f (rowsDerivativeLinear hδ v) := by
  rw [scaledRowsMap_one]
  exact AffineTorsor.Hom.mapRows_rowsDerivative δ hδ.isEquivariant hδ'.isEquivariant hF v

variable (c) in
/-- **Horizontal rows restrict.** -/
def horizontalRowsMap : LinearMap.ker (rowsDerivativeLinear (m := c) hδ) →ₗ[R]
    LinearMap.ker (rowsDerivativeLinear (m := c) hδ') :=
  (scaledRowsMap F 1).restrict fun v hv => LinearMap.mem_ker.2 (by
    rw [rowsDerivativeLinear_scaledRowsMap F hδ hδ' hF, LinearMap.mem_ker.1 hv, map_zero])

/-- The restriction of a horizontal row is the map of rows. -/
theorem coe_horizontalRowsMap (v : LinearMap.ker (rowsDerivativeLinear (m := c) hδ)) :
    (horizontalRowsMap F c hδ hδ' hF v : T'.rows c) = F.mapRows (v : T.rows c) :=
  scaledRowsMap_one F _

variable (c) in
/-- **Rows modulo derivatives restrict.** -/
def rowClassesMap : (T.rows c ⧸ LinearMap.range (rowsDerivativeLinear (m := c) hδ)) →ₗ[R]
    T'.rows c ⧸ LinearMap.range (rowsDerivativeLinear (m := c) hδ') :=
  Submodule.mapQ _ _ (scaledRowsMap F f) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨scaledRowsMap F 1 v, rowsDerivativeLinear_scaledRowsMap F hδ hδ' hF v⟩)

/-- The restriction of the class of a row. -/
theorem rowClassesMap_mk (v : T.rows c) :
    rowClassesMap F c hδ hδ' hF (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (scaledRowsMap F f v) :=
  rfl

end Rows

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j.left]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (r : AffineRestriction P (prodChart j R)) {U : X.left.Opens}
  (hU : (U : Set X.left) = Set.range j.left) {V : FDComod.{u, u} k H} {n : ℕ}
  (b : Module.Basis (Fin n) k V) {D : Derivation k S S}
  (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ)
  {C : P.ConnectionAlongFst} (hC : C.HasDerivation r δ)

omit [IsSeparated X.hom] [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S] in
/-- **Horizontal rows as sections.** -/
def horizontalSections :
    LinearMap.ker (rowsDerivativeLinear
      (m := fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) hδ) →ₗ[R]
      chartSections P V (openOver R U) :=
  (chartRowsEquiv r hU b).toLinearMap ∘ₗ Submodule.subtype _

/-- **One-forms as rows modulo derivatives.** -/
def formClasses : chartForms P V (openOver R U) →ₗ[R]
    (r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) ⧸
      LinearMap.range (rowsDerivativeLinear hδ) :=
  Submodule.mkQ _ ∘ₗ (chartFormsEquiv r hU b D hD).symm.toLinearMap

omit [IsSeparated X.hom] [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S] in
/-- Distinct horizontal rows give distinct sections. -/
theorem horizontalSections_injective : Function.Injective (horizontalSections r hU b hδ) :=
  (chartRowsEquiv r hU b).injective.comp Subtype.val_injective

/-- Every class of rows comes from a one-form. -/
theorem formClasses_surjective : Function.Surjective (formClasses r hU b hD hδ) :=
  (Submodule.mkQ_surjective _).comp (chartFormsEquiv r hU b D hD).symm.surjective

include hC in
/-- The covariant derivative of the section of a row. -/
theorem covariantDerivative_chartRowsEquiv_apply
    (v : r.torsor.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) :
    ((C.covariantDerivative (A := CommRingCat.of R) (𝟙 _) V).hom.app (op (openOver R U))).hom
        (chartRowsEquiv r hU b v) =
      chartFormsEquiv r hU b D hD (rowsDerivativeLinear hδ v) :=
  covariantDerivative_chartRowsEquiv r hU b D hD hδ hC v _ fun _ => rfl

include hC hD in
/-- **The horizontal sections are those the covariant derivative kills.** -/
theorem range_horizontalSections :
    LinearMap.range (horizontalSections r hU b hδ) = LinearMap.ker
      ((C.covariantDerivative (A := CommRingCat.of R) (𝟙 _) V).hom.app
        (op (openOver R U))).hom := by
  ext s
  refine ⟨?_, fun hs => ?_⟩
  · rintro ⟨v, rfl⟩
    refine LinearMap.mem_ker.2 ((covariantDerivative_chartRowsEquiv_apply r hU b hD hδ hC
      v.1).trans ?_)
    exact (congrArg _ (LinearMap.mem_ker.1 v.2)).trans (map_zero _)
  · obtain ⟨v, rfl⟩ := (chartRowsEquiv r hU b).surjective s
    refine ⟨⟨v, LinearMap.mem_ker.2 ?_⟩, rfl⟩
    refine (chartFormsEquiv r hU b D hD).injective ?_
    exact ((covariantDerivative_chartRowsEquiv_apply r hU b hD hδ hC v).symm.trans
      (LinearMap.mem_ker.1 hs)).trans (map_zero _).symm

include hC in
/-- **The classes vanish exactly on covariant derivatives.** -/
theorem ker_formClasses :
    LinearMap.ker (formClasses r hU b hD hδ) = LinearMap.range
      ((C.covariantDerivative (A := CommRingCat.of R) (𝟙 _) V).hom.app
        (op (openOver R U))).hom := by
  ext w
  refine ⟨fun hw => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hw)
    refine ⟨chartRowsEquiv r hU b v, ?_⟩
    rw [covariantDerivative_chartRowsEquiv_apply r hU b hD hδ hC, hv]
    exact (chartFormsEquiv r hU b D hD).apply_symm_apply w
  · rintro ⟨s, rfl⟩
    obtain ⟨v, rfl⟩ := (chartRowsEquiv r hU b).surjective s
    refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨v, ?_⟩)
    exact (((chartFormsEquiv r hU b D hD).symm_apply_eq).2
      (covariantDerivative_chartRowsEquiv_apply r hU b hD hδ hC v)).symm

section Restriction

variable {S' : Type u} [CommRing S'] [Algebra k S'] [Algebra (Polynomial k) S']
  [IsScalarTower k (Polynomial k) S'] [Algebra.FormallyEtale (Polynomial k) S']
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j'.left]
  (r' : AffineRestriction P (prodChart j' R)) {U' : X.left.Opens}
  (hU' : (U' : Set X.left) = Set.range j'.left) (h : U' ≤ U) {φ : S →ₐ[k] S'}
  {F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) φ) r.torsor r'.torsor}
  (hF : algHomEquivSpec F.toAlgHom ≫ r.point = r'.point)
  {D' : Derivation k S' S'} (hD' : D' (algebraMap (Polynomial k) S' Polynomial.X) = 1)
  {δ' : Derivation k r'.torsor.A r'.torsor.A}
  (hδ' : r'.torsor.IsConnectionOver (baseDerivation R D') δ') {f : S'}
  (hFδ : F.IsRestriction ((1 : R) ⊗ₜ[k] f) δ δ')

omit [IsSeparated X.hom] [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S] [Algebra (Polynomial k) S']
  [IsScalarTower k (Polynomial k) S'] [Algebra.FormallyEtale (Polynomial k) S'] in
include hF in
/-- **Horizontal sections restrict as horizontal rows.** -/
theorem map_horizontalSections
    (v : LinearMap.ker (rowsDerivativeLinear
      (m := fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i)) hδ)) :
    (((ConnectionAlongFst.scalars (X := X) (A := CommRingCat.of R) (𝟙 _)).obj
      (P.associatedBundle V)).obj.map
        (homOfLE ((fst X _).left.preimage_mono h : openOver R U' ≤ openOver R U)).op).hom
        (horizontalSections r hU b hδ v) =
      horizontalSections r' hU' b hδ' (horizontalRowsMap F _ hδ hδ' hFδ v) := by
  refine (map_chartRowsEquiv r hU b r' hU' h hF v.1).trans ?_
  exact congrArg (chartRowsEquiv r' hU' b) (coe_horizontalRowsMap F hδ hδ' hFδ v).symm

include hF in
/-- **Classes of one-forms restrict as classes of rows.** -/
theorem formClasses_map (hf : ∀ a, D' (φ a) = f * φ (D a)) (w : algHomEquivSpec φ ≫ j = j')
    (x : chartForms P V (openOver R U)) :
    formClasses r' hU' b hD' hδ'
        (((ConnectionAlongFst.oneForms P (A := CommRingCat.of R) (𝟙 _) V).obj.map
          (homOfLE ((fst X _).left.preimage_mono h : openOver R U' ≤ openOver R U)).op).hom x) =
      rowClassesMap F _ hδ hδ' hFδ (formClasses r hU b hD hδ x) := by
  obtain ⟨v, rfl⟩ := (chartFormsEquiv r hU b D hD).surjective x
  rw [map_chartFormsEquiv r hU b r' hU' h hF hf w hD hD' v]
  refine (congrArg Submodule.Quotient.mk
    ((chartFormsEquiv r' hU' b D' hD').symm_apply_apply _)).trans ?_
  refine ((rowClassesMap_mk F hδ hδ' hFδ v).symm).trans ?_
  exact congrArg (rowClassesMap F _ hδ hδ' hFδ)
    (congrArg Submodule.Quotient.mk ((chartFormsEquiv r hU b D hD).symm_apply_apply v).symm)

end Restriction

end LanglandsSpectral

end
