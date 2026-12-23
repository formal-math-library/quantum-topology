import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ConnectionOfDerivation
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AlongRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport

/-!
# Compatible maps intertwine the derivations of connections

On a chart of a curve with parameters, the map of affine torsors of a map of torsors along a map
of groups that is compatible with connections intertwines their derivations.

## Main results

* `LanglandsSpectral.apply_derivation_of_isCompatible`
* `LanglandsSpectral.exists_homAlong_of_isCompatible`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TrivSqZeroExt
open AlgebraicGeometry.SchemeTorsor (AffineRestriction ConnectionAlongFst pointAlong
  pointAlong_congr)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped TensorProduct

namespace LanglandsSpectral

/-- A compatible map carries a transported point to the transport of its image. -/
theorem pointAlong_map_of_isCompatible {k H H' : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
    {X S T : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    {P' : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ S)}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    {w : TorsorMapAlong π P' P} {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst}
    (hw : w.IsCompatible c' c) {a : T ⟶ Scheme.diagonalNeighbourhood.firstOver X ⊗ S}
    {p x : T ⟶ P'.tot} {hp : p ≫ P'.proj = a ≫ Scheme.diagonalNeighbourhood.firstSnd X ▷ S}
    (h : pointAlong c'.iso a p hp = x) {p₂ x₂ : T ⟶ P.tot} (hp₂ : p ≫ w.hom = p₂)
    (hx₂ : x ≫ w.hom = x₂)
    {hp' : p₂ ≫ P.proj = a ≫ Scheme.diagonalNeighbourhood.firstSnd X ▷ S} :
    pointAlong c.iso a p₂ hp' = x₂ := by
  subst hp₂ hx₂ h
  exact (w.pointAlong_comp hw a p hp).symm

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {A : Type u} [CommRing A] [Algebra k A] {R : Type u} [CommRing R] [Algebra k R]
  {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {D : Derivation k A A}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {r : AffineRestriction P (prodChart j R)} {r' : AffineRestriction Q (prodChart j R)}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ)
  (hδ' : r'.torsor.IsConnectionOver (baseDerivation R D) δ') {c : P.ConnectionAlongFst}
  {c' : Q.ConnectionAlongFst} (hc : c.HasDerivation r δ) (hc' : c'.HasDerivation r' δ')
  {w : TorsorMapAlong π Q P} (hw : w.IsCompatible c' c)

include hδ hδ' hc hc' hw in
/-- **A compatible map intertwines the derivations.** -/
theorem apply_derivation_of_isCompatible
    {f : HomAlong π (AlgHom.id k (R ⊗[k] A)) r.torsor r'.torsor}
    (hf : algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ w.hom) (a : r.torsor.A) :
    f.toAlgHom (δ a) = δ' (f.toAlgHom a) := by
  obtain ⟨g, hg⟩ := δ'.exists_algHom_dualNumber
  obtain ⟨g₀, hg₀⟩ := δ.exists_algHom_dualNumber
  let F : r'.torsor.A →ₐ[k] DualNumber r'.torsor.A := inlAlgHom k r'.torsor.A r'.torsor.A
  let G : r.torsor.A →ₐ[k] DualNumber r'.torsor.A := (DualNumber.mapAlgHom f.toAlgHom 1).comp g₀
  have hG : ∀ a, G a = inl (f.toAlgHom a) + inr (f.toAlgHom (δ a)) := fun a => by
    ext <;> simp [G, hg₀, -DualNumber.inr_eq_smul_eps]
  have hG' : ∀ a, g a = F a + inr 1 * F (δ' a) := fun a => by
    rw [hg]; ext <;> simp [F, inlAlgHom, -DualNumber.inr_eq_smul_eps]
  have hGe : ∀ a, G a =
      F.comp f.toAlgHom a + inr 1 * F.comp f.toAlgHom (δ a) := fun a => by
    rw [hG]; ext <;> simp [F, inlAlgHom, -DualNumber.inr_eq_smul_eps]
  obtain ⟨b, hbu, hbv⟩ := ConnectionAlongFst.exists_displacement (j := j)
    (d := baseDerivation R D)
    (fun s => by rw [baseDerivation_tmul, Derivation.map_one_eq_zero, TensorProduct.tmul_zero])
    (u := F.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r'.torsor.A))
    (v := g.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r'.torsor.A)) (e := inr 1)
    (inr_mul_inr _ _ _) fun x => by
      simp only [AlgHom.comp_apply, hG', IsScalarTower.coe_toAlgHom',
        hδ'.apply_algebraMap]
  have hp := (ConnectionAlongFst.algHomEquivSpec_point_proj r' F).trans hbu.symm
  have hv := (ConnectionAlongFst.algHomEquivSpec_point_proj r' g).trans hbv.symm
  have hpt := hc' (DualNumber r'.torsor.A) F g (inr 1) (inr_mul_inr _ _ _) hG' b hp hv.symm
  have hpw : ∀ x : r'.torsor.A →ₐ[k] DualNumber r'.torsor.A,
      (algHomEquivSpec x ≫ r'.point) ≫ w.hom =
      algHomEquivSpec (x.comp f.toAlgHom) ≫ r.point := fun x => by
    rw [algHomEquivSpec_comp_assoc, hf, Category.assoc]
  have hp₂ : (algHomEquivSpec (F.comp f.toAlgHom) ≫ r.point) ≫ P.proj =
      b ≫ Scheme.diagonalNeighbourhood.firstSnd X ▷ _ := by
    rw [← hpw, Category.assoc, w.hom_proj, hp]
  have hbase : G.comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) =
      (g.comp f.toAlgHom).comp (IsScalarTower.toAlgHom k (R ⊗[k] A) r.torsor.A) :=
    AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hG, hg, hδ.apply_algebraMap,
        f.map_algebraMap, AlgHom.id_apply, hδ'.apply_algebraMap]
  have hc₂ : b ≫ Scheme.diagonalNeighbourhood.firstFst X ▷ _ =
      (algHomEquivSpec G ≫ r.point) ≫ P.proj := by
    rw [ConnectionAlongFst.algHomEquivSpec_point_proj, hbase,
      ← ConnectionAlongFst.algHomEquivSpec_point_proj, ← hpw, Category.assoc, w.hom_proj, ← hv]
  have h₁ := hc (DualNumber r'.torsor.A) (F.comp f.toAlgHom) G (inr 1) (inr_mul_inr _ _ _) hGe b
    hp₂ hc₂
  have h₂ : pointAlong c.iso b (algHomEquivSpec (F.comp f.toAlgHom) ≫ r.point) hp₂ =
      algHomEquivSpec (g.comp f.toAlgHom) ≫ r.point :=
    pointAlong_map_of_isCompatible hw hpt (hpw F) (hpw g)
  have key : TrivSqZeroExt.snd (G a) = TrivSqZeroExt.snd (g.comp f.toAlgHom a) :=
    congrArg TrivSqZeroExt.snd
      (DFunLike.congr_fun (ConnectionAlongFst.eq_of_pointAlong h₂ h₁ hbase) a)
  rw [hG, AlgHom.comp_apply, hg, snd_add, snd_add, snd_inl, zero_add, zero_add, snd_inr,
    snd_inr] at key
  exact key

include hδ hδ' hc hc' hw in
/-- **A compatible map gives a map along the map of groups of the affine torsors that intertwines
the derivations.** -/
theorem exists_homAlong_of_isCompatible :
    ∃ f : HomAlong π (AlgHom.id k (R ⊗[k] A)) r.torsor r'.torsor,
      algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ w.hom ∧
        ∀ a, f.toAlgHom (δ a) = δ' (f.toAlgHom a) := by
  obtain ⟨f, hf⟩ := exists_homAlong_point w r r'
  exact ⟨f, hf, apply_derivation_of_isCompatible hδ hδ' hc hc' hw hf⟩

end LanglandsSpectral

end
