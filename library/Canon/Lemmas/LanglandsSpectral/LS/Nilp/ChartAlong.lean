import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ConnectionOfDerivation
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AlongRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport

/-!
# Maps along a map of groups from charts

When one chart is the whole base, a map of affine torsors along a map of groups is the restriction
of a map of torsors along it.  On an affine curve with a coordinate this map is compatible with
connections whose derivations the map of affine torsors intertwines.

## Main results

* `LanglandsSpectral.exists_torsorMapAlong_of_homAlong`
* `LanglandsSpectral.isCompatible_of_homAlong`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry WithConv
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst)
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- **A map along a map of groups on a chart that is the whole base is that of a map of
torsors.** -/
theorem exists_torsorMapAlong_of_homAlong {S : Type u} [CommRing S] [Algebra k S]
    {Y : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
    {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} [IsIso j] {r : AffineRestriction P j}
    {r' : AffineRestriction Q j} (φ : HomAlong π (AlgHom.id k S) r.torsor r'.torsor) :
    ∃ w : TorsorMapAlong π Q P, algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ w.hom := by
  have := r'.isIso_point
  refine ⟨⟨inv r'.point ≫ algHomEquivSpec φ.toAlgHom ≫ r.point, ?_, ?_⟩,
    (IsIso.hom_inv_id_assoc _ _).symm⟩
  · rw [Category.assoc, IsIso.inv_comp_eq, Category.assoc, r.point_proj, r'.point_proj,
      ← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ j) (AlgHom.ext φ.map_algebraMap)
  · refine hom_ext_affinePoints fun T _ _ x => ?_
    obtain ⟨χ, hχ⟩ := algHomEquivSpec.surjective (x ≫ fst _ _ ≫ inv r'.point)
    obtain ⟨γ, hγ⟩ := algHomEquivSpec.surjective (x ≫ snd _ _)
    have hx : x = lift (algHomEquivSpec χ ≫ r'.point) (algHomEquivSpec γ) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [hχ, lift_fst, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      · rw [hγ, lift_snd]
    rw [hx, ← Category.assoc _ Q.act, show lift (algHomEquivSpec χ ≫ r'.point) (algHomEquivSpec γ) ≫
      Q.act = algHomEquivSpec (r'.torsor.isAlgebraCoaction.act χ (toConv γ)) ≫ r'.point from
        (spec_act_point r' χ (toConv γ)).symm, Category.assoc, IsIso.hom_inv_id_assoc]
    refine (exists_act_point_along φ χ (toConv γ)).trans ?_
    simp only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
      IsIso.hom_inv_id_assoc]

/-- **A map that intertwines the derivations is compatible with the connections.** -/
theorem isCompatible_of_homAlong {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {A : Type u} [CommRing A] [Algebra k A] [Algebra (Polynomial k) A]
    [IsScalarTower k (Polynomial k) A] [Algebra.FormallyEtale (Polynomial k) A] {R : Type u}
    [CommRing R] [Algebra k R] {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} [IsIso j]
    {D : Derivation k A A} (hD : D (algebraMap (Polynomial k) A Polynomial.X) = 1)
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {r : AffineRestriction P (prodChart j R)} {r' : AffineRestriction Q (prodChart j R)}
    {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation R D) δ') {c : P.ConnectionAlongFst}
    {c' : Q.ConnectionAlongFst} (hc : c.HasDerivation r δ) (hc' : c'.HasDerivation r' δ')
    {φ : HomAlong π (AlgHom.id k (R ⊗[k] A)) r.torsor r'.torsor}
    (hφ : ∀ a, φ.toAlgHom (δ a) = δ' (φ.toAlgHom a)) (w : TorsorMapAlong π Q P)
    (hw : algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ w.hom) :
    w.IsCompatible c' c := by
  refine w.isCompatible_of_affinePointAlong fun T _ _ a p hp => ?_
  obtain ⟨u, hu⟩ := exists_algHom_prodChart (j := j)
    (a ≫ Scheme.diagonalNeighbourhood.firstSnd X ▷ _)
  obtain ⟨v, hv⟩ := exists_algHom_prodChart (j := j)
    (a ≫ Scheme.diagonalNeighbourhood.firstFst X ▷ _)
  obtain ⟨F, rfl, -⟩ := r'.exists_algHom p u (hp.trans hu.symm)
  obtain ⟨G, e, he, -, hG, hGv⟩ := exists_displaced hD hδ' (F := F) hp.symm hv.symm
  have hfst : a ≫ Scheme.diagonalNeighbourhood.firstFst X ▷ _ =
      (algHomEquivSpec G ≫ r'.point) ≫ Q.proj := by
    rw [ConnectionAlongFst.algHomEquivSpec_point_proj, hGv, hv]
  have hpw : ∀ x : r'.torsor.A →ₐ[k] T, (algHomEquivSpec x ≫ r'.point) ≫ w.hom =
      algHomEquivSpec (x.comp φ.toAlgHom) ≫ r.point := fun x => by
    rw [algHomEquivSpec_comp_assoc, hw, Category.assoc]
  rw [hc' T F G e he hG a hp hfst, hpw]
  refine Eq.symm ((SchemeTorsor.pointAlong_congr c.iso _ _ _ rfl (hpw F)).trans ?_)
  refine hc T (F.comp φ.toAlgHom) (G.comp φ.toAlgHom) e he (fun b => ?_) a _ ?_
  · rw [AlgHom.comp_apply, hG, ← hφ]
    rfl
  · rw [← hpw, Category.assoc, w.hom_proj, hfst]

end LanglandsSpectral

end
