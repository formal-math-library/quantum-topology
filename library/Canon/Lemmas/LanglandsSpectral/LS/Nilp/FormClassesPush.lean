import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLegs
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowsAlong
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FormRowsAlong

/-!
# Classes of rows along a map of groups

When a map of torsors along a map of groups commutes with the derivations of two connections, the
differential descends to rows modulo derivatives, and classes of one-forms whose rows correspond
by the differential correspond by the descended map.

## Main definitions

* `LanglandsSpectral.HomAlong.differentialRowClasses`

## Main results

* `LanglandsSpectral.formClasses_eq_differentialRowClasses`
* `LanglandsSpectral.formClasses_formsIso_eq_differentialRowClasses`: for forms of which one
  restricts to the image of the other by the differential.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
  AlgebraicGeometry TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact adjointComodule antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {n n' : ℕ}

section Rows

variable [Algebra.FiniteType k H] [Algebra.FiniteType k H']
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d' : Fin n' → Fin n' → H'} {b' : Module.Basis (Fin n') k (PointDerivation k H')}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  (hb' : ∀ j, adjointCoact k H' (b' j) = ∑ i, b' i ⊗ₜ d' i j)
  (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {D : Derivation k S S}
  {T : AffineTorsor k H (R ⊗[k] S)} {T' : AffineTorsor k H' (R ⊗[k] S)}
  (f : HomAlong π (AlgHom.id k (R ⊗[k] S)) T T') {δ : Derivation k T.A T.A}
  (hδ : T.IsConnectionOver (baseDerivation R D) δ) {δ' : Derivation k T'.A T'.A}
  (hδ' : T'.IsConnectionOver (baseDerivation R D) δ')
  (hf : ∀ a, f.toAlgHom (δ a) = δ' (f.toAlgHom a))

/-- **The differential on rows modulo derivatives.** -/
def HomAlong.differentialRowClasses :
    (T'.rows (fun i l ↦ antipode k (d' l i)) ⧸
        LinearMap.range (rowsDerivativeLinear (m := fun i l ↦ antipode k (d' l i)) hδ')) →ₗ[R]
      T.rows (fun i l ↦ antipode k (d l i)) ⧸
        LinearMap.range (rowsDerivativeLinear (m := fun i l ↦ antipode k (d l i)) hδ) :=
  Submodule.mapQ _ _ (f.differentialRowsLinear hb hb' hd) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (f.rowsDerivativeLinear_differentialRows hb hb' hd hδ hδ' hf v).symm⟩)

/-- The image of the class of a row is the class of its image. -/
@[simp]
theorem HomAlong.differentialRowClasses_mk (v : T'.rows (fun i l ↦ antipode k (d' l i))) :
    f.differentialRowClasses hb hb' hd hδ hδ' hf (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (f.differentialRows hb hb' hd v) :=
  rfl

end Rows

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H']
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion j.left]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  (r : AffineRestriction P (prodChart j R)) (r' : AffineRestriction P' (prodChart j R))
  {U : X.left.Opens} (hU : (U : Set X.left) = Set.range j.left)
  (b : Module.Basis (Fin n) k (adjointComodule k H))
  (b' : Module.Basis (Fin n') k (adjointComodule k H'))
  (hb : ∀ l, adjointCoact k H (b l) =
    ∑ i, b i ⊗ₜ FDComod.coeff (adjointComodule k H) b i l)
  (hb' : ∀ l, adjointCoact k H' (b' l) =
    ∑ i, b' i ⊗ₜ FDComod.coeff (adjointComodule k H') b' i l)
  (hd : FDComod.IsComatrix (k := k)
    fun i l ↦ antipode k (FDComod.coeff (adjointComodule k H) b l i))
  (f : HomAlong π (AlgHom.id k (R ⊗[k] S)) r.torsor r'.torsor)
  {D : Derivation k S S} (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ)
  {δ' : Derivation k r'.torsor.A r'.torsor.A}
  (hδ' : r'.torsor.IsConnectionOver (baseDerivation R D) δ')
  (hf : ∀ a, f.toAlgHom (δ a) = δ' (f.toAlgHom a))

/-- **Classes of one-forms with rows corresponding by the differential correspond.** -/
theorem formClasses_eq_differentialRowClasses
    {m : chartForms P (adjointComodule k H) (openOver R U)}
    {m' : chartForms P' (adjointComodule k H') (openOver R U)}
    (hm : (chartFormsEquiv r hU b D hD).symm m =
      f.differentialRowsLinear hb hb' hd ((chartFormsEquiv r' hU b' D hD).symm m')) :
    formClasses r hU b hD hδ m =
      f.differentialRowClasses hb hb' hd hδ hδ' hf (formClasses r' hU b' hD hδ' m') :=
  congrArg Submodule.Quotient.mk hm

/-- **The classes of a form and of a form of a reduction with the same restriction** correspond by
the differential on rows modulo derivatives. -/
theorem formClasses_formsIso_eq_differentialRowClasses (w : TorsorMapAlong π P' P)
    (hfw : algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ w.hom)
    (x : ((ConnectionAlongFst.scalars (X := X) (S := (Spec (.of R)).asOver (Spec (.of k)))
      (A := CommRingCat.of R) (𝟙 _)).obj
      (ConnectionAlongFst.formsModule P (adjointComodule k H))).obj.obj (op (openOver R U)))
    (x' : ((ConnectionAlongFst.scalars (X := X) (S := (Spec (.of R)).asOver (Spec (.of k)))
      (A := CommRingCat.of R) (𝟙 _)).obj
      (ConnectionAlongFst.formsModule P' (adjointComodule k H'))).obj.obj (op (openOver R U)))
    (hx : (((ConnectionAlongFst.scalars (X := X) (S := (Spec (.of R)).asOver (Spec (.of k)))
      (A := CommRingCat.of R) (𝟙 _)).map
          (w.formsRestrict (adjointComodule k H))).hom.app (op (openOver R U))).hom x =
      (((ConnectionAlongFst.scalars (X := X) (S := (Spec (.of R)).asOver (Spec (.of k)))
      (A := CommRingCat.of R) (𝟙 _)).map
          (ConnectionAlongFst.formsMap P' (adjointRestrict π))).hom.app
            (op (openOver R U))).hom x') :
    formClasses r hU b hD hδ (((ConnectionAlongFst.formsIso P (A := CommRingCat.of R) (𝟙 _)
        (adjointComodule k H)).hom.hom.app (op (openOver R U))).hom x) =
      f.differentialRowClasses hb hb' hd hδ hδ' hf
        (formClasses r' hU b' hD hδ' (((ConnectionAlongFst.formsIso P' (A := CommRingCat.of R)
          (𝟙 _) (adjointComodule k H')).hom.hom.app (op (openOver R U))).hom x')) := by
  refine formClasses_eq_differentialRowClasses r r' hU b b' hb hb' hd f hD hδ hδ' hf
    (differentialRowsLinear_chartFormsEquiv_symm b b' w r r' hfw hU hD _ _ ?_).symm
  let e := ((sheafToPresheaf _ _).mapIso (ConnectionAlongFst.formsIso P (A := CommRingCat.of R)
    (𝟙 _) (adjointComodule k H))).app (op (openOver R U))
  let e' := ((sheafToPresheaf _ _).mapIso (ConnectionAlongFst.formsIso P' (A := CommRingCat.of R)
    (𝟙 _) (adjointComodule k H'))).app (op (openOver R U))
  exact (congrArg _ (ConcreteCategory.congr_hom e.hom_inv_id x)).trans
    (hx.trans (congrArg _ (ConcreteCategory.congr_hom e'.hom_inv_id x')).symm)

end LanglandsSpectral

end
