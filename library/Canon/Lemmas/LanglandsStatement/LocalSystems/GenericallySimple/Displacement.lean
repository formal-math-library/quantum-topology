import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.FirstOrder.PointCharts
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ClassicalPoint

/-!
# Maps of bundles with connection on two charts

A connection on a bundle over a curve is a derivation on each of two charts. A map of bundles that
intertwines the derivations commutes with the transport along small displacements, so it is a map of
bundles with connection.

## Main results

* `LanglandsSpectral.IsDisplacement.pointAlong_comp`: transports along displacements.
* `LanglandsSpectral.commutes_of_isOpenPair`: maps of bundles with connection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open AlgebraicGeometry.SchemeTorsor (AffineRestriction MapOver ConnectionAlongFst pointAlong)
open BeilinsonDrinfeldGrassmannian (IsOpenPair)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral (IsDisplacement)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Krichever (restriction₀ restriction₁ exists_isDisplacement_away)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {A A' R R' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A'] [CommRing R]
  [Algebra k R] [CommRing R'] [Algebra k R']
  {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {j' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
  {r : AffineRestriction P (prodChart j R)} {δ : Derivation k r.torsor.A r.torsor.A}
  {r' : AffineRestriction P' (prodChart j' R')} {δ' : Derivation k r'.torsor.A r'.torsor.A}
  {C : P.ConnectionAlongFst} {C' : P'.ConnectionAlongFst}

/-- Transports along displacements commute with a map that intertwines the derivations. -/
theorem IsDisplacement.pointAlong_comp (hC : C.HasDerivation r δ) (hC' : C'.HasDerivation r' δ')
    {f : X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (m : MapOver f P' P)
    {g : firstOver X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (w₂ : g ≫ firstSnd X ▷ _ = firstSnd X ▷ _ ≫ f) (w₁ : g ≫ firstFst X ▷ _ = firstFst X ▷ _ ≫ f)
    {ψ : R ⊗[k] A →ₐ[k] R' ⊗[k] A'} {φ : AffineTorsor.Hom ψ r.torsor r'.torsor}
    (hφ : algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ m.hom) {h : R' ⊗[k] A'}
    (hres : φ.IsRestriction h δ δ') {T : Type u} [CommRing T] [Algebra k T]
    {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R')).asOver (Spec (.of k))}
    {p x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P'.tot} (hp : p ≫ P'.proj = c ≫ firstSnd X ▷ _)
    (hx : x ≫ P'.proj = c ≫ firstFst X ▷ _) (hd : IsDisplacement r' δ' p x) :
    pointAlong C'.iso c p hp ≫ m.hom = pointAlong C.iso (c ≫ g) (p ≫ m.hom)
      (by rw [Category.assoc, m.isPullback.w, reassoc_of% hp, Category.assoc, w₂]) := by
  obtain ⟨F, G, e, rfl, rfl, he, hG⟩ := hd
  have hpm : ∀ x : r'.torsor.A →ₐ[k] T, (algHomEquivSpec x ≫ r'.point) ≫ m.hom =
      algHomEquivSpec (x.comp φ.toAlgHom) ≫ r.point := fun x => by
    rw [algHomEquivSpec_comp_assoc, hφ, Category.assoc]
  rw [hC' T F G e he hG c hp hx.symm, hpm]
  refine Eq.symm ((SchemeTorsor.pointAlong_congr C.iso _ _ _ rfl (hpm F)).trans ?_)
  refine hC T (F.comp φ.toAlgHom) (G.comp φ.toAlgHom) (e * F (algebraMap _ r'.torsor.A h))
    (by rw [mul_mul_mul_comm, he, zero_mul]) (fun a => ?_) _ _ ?_
  · rw [AlgHom.comp_apply, hG, hres, map_mul]
    simp [mul_assoc]
  · rw [Category.assoc, w₁, ← reassoc_of% hx, ← hpm]
    simp only [Category.assoc, m.isPullback.w]

section TwoCharts

variable {A₀ A₁ : Type u} [CommRing A₀] [Algebra k A₀] [CommRing A₁]
  [Algebra k A₁] [Algebra (Polynomial k) A₀] [IsScalarTower k (Polynomial k) A₀]
  [Algebra.FormallyEtale (Polynomial k) A₀] [Algebra (Polynomial k) A₁]
  [IsScalarTower k (Polynomial k) A₁] [Algebra.FormallyEtale (Polynomial k) A₁]
  {j₀ : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ X} {j₁ : (Spec (.of A₁)).asOver (Spec (.of k)) ⟶ X}
  {D₀ : Derivation k A₀ A₀} {D₁ : Derivation k A₁ A₁}
  {r₀ : AffineRestriction P (prodChart j₀ R)} {r₁ : AffineRestriction P (prodChart j₁ R)}
  {δ₀ : Derivation k r₀.torsor.A r₀.torsor.A} {δ₁ : Derivation k r₁.torsor.A r₁.torsor.A}
  {r₀' : AffineRestriction P' (prodChart j₀ R')} {r₁' : AffineRestriction P' (prodChart j₁ R')}
  {δ₀' : Derivation k r₀'.torsor.A r₀'.torsor.A} {δ₁' : Derivation k r₁'.torsor.A r₁'.torsor.A}

/-- **Maps that intertwine the derivations on two charts commute with the connections.** -/
theorem commutes_of_isOpenPair (hj : IsOpenPair j₀ j₁)
    (hD₀ : D₀ (algebraMap (Polynomial k) A₀ Polynomial.X) = 1)
    (hD₁ : D₁ (algebraMap (Polynomial k) A₁ Polynomial.X) = 1)
    (hδ₀ : r₀'.torsor.IsConnectionOver (baseDerivation R' D₀) δ₀')
    (hδ₁ : r₁'.torsor.IsConnectionOver (baseDerivation R' D₁) δ₁')
    (hC₀ : C.HasDerivation r₀ δ₀) (hC₁ : C.HasDerivation r₁ δ₁)
    (hC₀' : C'.HasDerivation r₀' δ₀') (hC₁' : C'.HasDerivation r₁' δ₁')
    {f : X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (m : MapOver f P' P)
    {g : firstOver X ⊗ (Spec (.of R')).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))}
    (w₂ : g ≫ firstSnd X ▷ _ = firstSnd X ▷ _ ≫ f) (w₁ : g ≫ firstFst X ▷ _ = firstFst X ▷ _ ≫ f)
    {ψ₀ : R ⊗[k] A₀ →ₐ[k] R' ⊗[k] A₀} {φ₀ : AffineTorsor.Hom ψ₀ r₀.torsor r₀'.torsor}
    {ψ₁ : R ⊗[k] A₁ →ₐ[k] R' ⊗[k] A₁} {φ₁ : AffineTorsor.Hom ψ₁ r₁.torsor r₁'.torsor}
    (hφ₀ : algHomEquivSpec φ₀.toAlgHom ≫ r₀.point = r₀'.point ≫ m.hom)
    (hφ₁ : algHomEquivSpec φ₁.toAlgHom ≫ r₁.point = r₁'.point ≫ m.hom) {h₀ : R' ⊗[k] A₀}
    {h₁ : R' ⊗[k] A₁} (hres₀ : φ₀.IsRestriction h₀ δ₀ δ₀') (hres₁ : φ₁.IsRestriction h₁ δ₁ δ₁') :
    m.Commutes g w₂ w₁ C'.iso C.iso := by
  have := hj.left
  have := hj.right
  refine m.commutes_of_pointAlong fun T _ _ c p hp => hom_ext_away fun q => ?_
  rcases hj.covers ((p ≫ P'.proj ≫ fst _ _).left q) with hq | hq
  · obtain ⟨s, hs, z, hz, h⟩ := exists_isDisplacement_away hD₀ hδ₀ c p hp q hq
    refine ⟨s, hs, ?_⟩
    rw [← Category.assoc, SchemeTorsor.comp_pointAlong, SchemeTorsor.comp_pointAlong]
    exact (h.pointAlong_comp hC₀ hC₀' m w₂ w₁ hφ₀ hres₀ _ (by rw [hz, Category.assoc])).trans
      (SchemeTorsor.pointAlong_congr _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _))
  · obtain ⟨s, hs, z, hz, h⟩ := exists_isDisplacement_away hD₁ hδ₁ c p hp q hq
    refine ⟨s, hs, ?_⟩
    rw [← Category.assoc, SchemeTorsor.comp_pointAlong, SchemeTorsor.comp_pointAlong]
    exact (h.pointAlong_comp hC₁ hC₁' m w₂ w₁ hφ₁ hres₁ _ (by rw [hz, Category.assoc])).trans
      (SchemeTorsor.pointAlong_congr _ _ _ _ (Category.assoc _ _ _) (Category.assoc _ _ _))

end TwoCharts

end LanglandsSpectral
