import Canon.Lemmas.LanglandsSpectral.LS.Closed.InverseImageRows
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartRestriction

/-!
# The rows of a one-form on the overlap and of its inverse image

On a chart with a coordinate that is the overlap of two charts of a curve, a one-form on the
overlap with values in the adjoint bundle of a local system has a row.  Along a morphism of local
systems the row of the inverse image is the image of the row, and likewise after restriction to an
open part through which the chart factors, so that deformations with these rows can be compared.

## Main definitions

* `LanglandsSpectral.overlapRow`: the row of a one-form on the overlap.

## Main results

* `LanglandsSpectral.IsInverseImageForm.overlapRow_eq`: the row of an inverse image is the image of
  the row.
* `LanglandsSpectral.mapRows_overlapRow`: so it stays along a restriction to an open part.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands
open ClassicalLanglands.LocalSystemPoint (restrict restrictObj restrictMap)
open HopfAlgebra (AffineTorsor antipode)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

namespace LanglandsSpectral

open Internal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {C : ClassicalLanglands.Picard.TwoChartCover X.hom}
  {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : A ⟶ A')
  {S : Type u} [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] [Algebra.FormallyEtale (Polynomial k) S]
  {jX : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion jX.left]
  (hU : ((C.U₀ ⊓ C.U₁ : X.left.Opens) : Set X.left) = Set.range jX.left)
  {V : FDComod.{u, u} k H} {n : ℕ} (bV : Module.Basis (Fin n) k V)
  {D : Derivation k S S} (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1)
  (rX : AffineRestriction A.toBunPoint.torsor (prodChart jX A.toBunPoint.algebra))
  (rX' : AffineRestriction A'.toBunPoint.torsor (prodChart jX A'.toBunPoint.algebra))

/-- The row of a one-form on the overlap. -/
abbrev overlapRow (x : overlapForms C V A) :
    rX.torsor.rows fun i l => antipode k (FDComod.coeff V bV l i) :=
  formRow rX hU bV hD x

variable {m}

/-- **The row of an inverse image is the image of the row.** -/
theorem IsInverseImageForm.overlapRow_eq
    {Fm : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S))
      rX.torsor rX'.torsor}
    (hFm : algHomEquivSpec Fm.toAlgHom ≫ rX.point = rX'.point ≫ m.toBunHom.torsor.hom)
    {x : overlapForms C V A} {x' : overlapForms C V A'} (hx : IsInverseImageForm C V m x x') :
    overlapRow hU bV hD rX' x' = Fm.mapRows (overlapRow hU bV hD rX x) :=
  IsPullbackForm.formRow_eq (m := m.toBunHom.torsor) rX rX' hU bV hD hFm
    (preimage_fst_le_whiskerLeft (algHomEquivSpec m.toBunHom.map.hom) (C.U₀ ⊓ C.U₁))
    (x := x) (μ := x') hx

variable (m) {U : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] {i : U ⟶ X}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} [IsIso j]
  {r : AffineRestriction (restrictObj i A).toBunPoint.torsor
    (prodChart j A.toBunPoint.algebra)}
  {r' : AffineRestriction (restrictObj i A').toBunPoint.torsor
    (prodChart j A'.toBunPoint.algebra)}
  {F₀ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra)
    (AlgHom.id k S)) rX.torsor r.torsor}
  (hF₀ : algHomEquivSpec F₀.toAlgHom ≫ rX.point = r.point ≫ (restrictMap i A).hom)
  {F₀' : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A'.toBunPoint.algebra)
    (AlgHom.id k S)) rX'.torsor r'.torsor}
  (hF₀' : algHomEquivSpec F₀'.toAlgHom ≫ rX'.point = r'.point ≫ (restrictMap i A').hom)

omit [Algebra.FinitePresentation k H] [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]
  [Algebra.FormallyEtale (Polynomial k) S] [IsOpenImmersion jX.left] [IsIso j] in
include hF₀ hF₀' in
/-- The maps of the torsors of a morphism and of its inverse image commute. -/
theorem restrictHom_comm
    {Fm : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S))
      rX.torsor rX'.torsor}
    (hFm : algHomEquivSpec Fm.toAlgHom ≫ rX.point = rX'.point ≫ m.toBunHom.torsor.hom)
    {F : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S))
      r.torsor r'.torsor}
    (hF : algHomEquivSpec F.toAlgHom ≫ r.point =
      r'.point ≫ ((restrict U X i _).map m).toBunHom.torsor.hom) (a : rX.torsor.A) :
    F.toAlgHom (F₀.toAlgHom a) = F₀'.toAlgHom (Fm.toAlgHom a) := by
  let χ := Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S)
  have h : F.comp F₀ (χ := χ) (tensorMap_apply_eq (fun _ ↦ rfl) fun _ ↦ rfl) =
      F₀'.comp Fm (χ := χ) (tensorMap_apply_eq (fun _ ↦ rfl) fun _ ↦ rfl) :=
    rX.hom_ext r' ((algHomEquivSpec_comp_points hF₀ hF).trans
      ((congrArg (r'.point ≫ ·) (LocalSystemPoint.restrictBunHom_hom i m)).trans
        (algHomEquivSpec_comp_points hFm hF₀').symm))
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom h) a

omit [IsIso j] in
include hF₀ hF₀' in
/-- Along the restriction the row of a form goes to the row of its inverse image. -/
theorem mapRows_overlapRow
    {F : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k S))
      r.torsor r'.torsor}
    (hF : algHomEquivSpec F.toAlgHom ≫ r.point =
      r'.point ≫ ((restrict U X i _).map m).toBunHom.torsor.hom)
    {x : overlapForms C V A} {x' : overlapForms C V A'} (hx : IsInverseImageForm C V m x x') :
    F.mapRows (F₀.mapRows (overlapRow hU bV hD rX x)) =
      F₀'.mapRows (overlapRow hU bV hD rX' x') := by
  refine Exists.elim (exists_chartHom rX rX' m) fun Fm hFm ↦ ?_
  refine Eq.trans ?_ (congrArg F₀'.mapRows
    (IsInverseImageForm.overlapRow_eq hU bV hD rX rX' hFm hx)).symm
  exact Subtype.ext (funext fun l ↦ restrictHom_comm m rX rX' hF₀ hF₀' hFm hF _)

end LanglandsSpectral

end
