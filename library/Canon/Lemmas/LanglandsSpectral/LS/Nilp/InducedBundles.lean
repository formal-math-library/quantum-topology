import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport

/-!
# Bundles induced along a map of groups carry induced connections

Over a field a map of affine algebraic groups induces torsors, and since maps out of an induced
torsor are determined on the torsor, a connection on a torsor gives a compatible connection on
the induced one.

## Main results

* `LanglandsSpectral.exists_inducedConnection`
* `LanglandsSpectral.exists_inducedBundle`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag
  firstDiag_firstSnd firstDiag_firstFst)
open AlgebraicGeometry.SchemeTorsor (existsUnique_induced_desc)

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

section Descent

variable {Y N : Over (Spec (CommRingCat.of k))}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} (w : TorsorMapAlong π Q P)

/-- A section of a map is carried to a section equivariantly along a map of groups. -/
theorem TorsorMapAlong.sectionLift_pullback (d : Y ⟶ N) (q : N ⟶ Y) (h : d ≫ q = 𝟙 Y) :
    Q.sectionLift d q h ≫ (w.pullback q).hom = w.hom ≫ P.sectionLift d q h := by
  apply (P.isPullback_pullbackFst q).hom_ext
  · rw [Category.assoc, w.pullback_fst, SchemeTorsor.sectionLift_fst_assoc, Category.assoc,
      SchemeTorsor.sectionLift_fst, Category.comp_id]
  · rw [Category.assoc, (w.pullback q).hom_proj, SchemeTorsor.sectionLift_proj, Category.assoc,
      SchemeTorsor.sectionLift_proj, ← Category.assoc, w.hom_proj]

/-- The section of an inverse image is equivariant. -/
theorem act_sectionLift {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (R : SchemeTorsor G Y)
    (d : Y ⟶ N) (q : N ⟶ Y) (h : d ≫ q = 𝟙 Y) :
    R.act ≫ R.sectionLift d q h =
      lift (fst R.tot G ≫ R.sectionLift d q h) (snd R.tot G) ≫ (R.pullback q).act := by
  apply (R.isPullback_pullbackFst q).hom_ext
  · rw [Category.assoc, SchemeTorsor.sectionLift_fst, Category.comp_id, Category.assoc,
      R.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, Category.assoc,
      SchemeTorsor.sectionLift_fst, Category.comp_id, lift_snd, lift_fst_snd, Category.id_comp]
  · rw [Category.assoc, SchemeTorsor.sectionLift_proj, ← Category.assoc, R.act_proj,
      Category.assoc, Category.assoc, (R.pullback q).act_proj, lift_fst_assoc, Category.assoc,
      SchemeTorsor.sectionLift_proj]

/-- **An identification of inverse images descends to the induced torsor**, and is the identity
on a section where it is. -/
theorem exists_inducedIdentification {q₂ q₁ : N ⟶ Y} (e' : Q.pullback q₂ ≅ Q.pullback q₁)
    {d : Y ⟶ N} {h₂ : d ≫ q₂ = 𝟙 Y} {h₁ : d ≫ q₁ = 𝟙 Y}
    (he' : Q.IsIdOnSection d q₂ q₁ h₂ h₁ e') :
    ∃ e : P.pullback q₂ ≅ P.pullback q₁, P.IsIdOnSection d q₂ q₁ h₂ h₁ e ∧
      e'.inv.hom ≫ Q.pullbackFst q₂ ≫ w.hom =
        (w.pullback q₁).hom ≫ e.inv.hom ≫ P.pullbackFst q₂ := by
  let f := algHomEquivSpec (π : H →ₐ[k] H')
  obtain ⟨θ, ⟨hθ₁, hθ₂, hθ₃⟩, -⟩ := existsUnique_induced_desc f (w.pullback q₂).hom
    (w.pullback q₂).hom_proj (w.pullback q₂).act_hom (q := 𝟙 N)
    (e'.hom.hom ≫ (w.pullback q₁).hom)
    (by rw [Category.assoc, (w.pullback q₁).hom_proj, e'.hom.hom_proj, Category.comp_id])
    (by rw [← Category.assoc, e'.hom.act_hom, Category.assoc, (w.pullback q₁).act_hom,
          comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc])
  let φ : P.pullback q₂ ⟶ P.pullback q₁ :=
    { hom := θ, hom_proj := hθ₂.trans (Category.comp_id _), act_hom := hθ₃ }
  refine ⟨asIso φ, ?_, ?_⟩
  swap
  · have h₀ : φ.hom ≫ (asIso φ).inv.hom = 𝟙 _ :=
      TorsorMapAlong.iso_inv_hom_comp (asIso φ).symm
    have hc : e'.inv.hom ≫ (w.pullback q₂).hom = (w.pullback q₁).hom ≫ (asIso φ).inv.hom := by
      rw [← Category.comp_id (w.pullback q₂).hom, ← h₀, ← Category.assoc _ φ.hom, hθ₁,
        Category.assoc, ← Category.assoc, TorsorMapAlong.iso_inv_hom_comp, Category.id_comp]
    exact (congrArg (e'.inv.hom ≫ ·) (w.pullback_fst q₂).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (Category.assoc _ _ _)))
  obtain ⟨ϑ, -, huniq⟩ := existsUnique_induced_desc f w.hom w.hom_proj w.act_hom (q := d)
    (w.hom ≫ P.sectionLift d q₁ h₁)
    (by rw [Category.assoc, SchemeTorsor.sectionLift_proj, ← Category.assoc, w.hom_proj])
    (by rw [← Category.assoc, w.act_hom, Category.assoc, act_sectionLift,
          comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc])
  refine (huniq _ ⟨?_, ?_, ?_⟩).trans (huniq _ ⟨rfl, ?_, ?_⟩).symm
  · show w.hom ≫ P.sectionLift d q₂ h₂ ≫ θ = _
    rw [← Category.assoc, ← w.sectionLift_pullback d q₂ h₂, Category.assoc, hθ₁,
      ← Category.assoc, he', w.sectionLift_pullback d q₁ h₁]
  · show (P.sectionLift d q₂ h₂ ≫ φ.hom) ≫ (P.pullback q₁).proj = _
    rw [Category.assoc, φ.hom_proj, SchemeTorsor.sectionLift_proj]
  · show P.act ≫ P.sectionLift d q₂ h₂ ≫ φ.hom =
      lift (fst _ _ ≫ P.sectionLift d q₂ h₂ ≫ φ.hom) (snd _ _) ≫ _
    rw [← Category.assoc, act_sectionLift, Category.assoc, φ.act_hom, comp_lift_assoc,
      lift_fst_assoc, lift_snd, Category.assoc]
  · exact SchemeTorsor.sectionLift_proj _ _ _ _
  · exact act_sectionLift P d q₁ h₁

end Descent

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ S)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}

/-- **A connection induces a compatible one on an induced torsor.** -/
theorem exists_inducedConnection (w : TorsorMapAlong π Q P) (c' : Q.ConnectionAlongFst) :
    ∃ c : P.ConnectionAlongFst, w.IsCompatible c' c := by
  obtain ⟨e, he, hw⟩ := exists_inducedIdentification w (q₂ := firstSnd X ▷ S)
    (q₁ := firstFst X ▷ S) c'.iso (d := firstDiag X ▷ S) c'.iso_diag
  let c : P.ConnectionAlongFst := { iso := e, iso_diag := he }
  have hi : c.iso = e := rfl
  refine ⟨c, ?_⟩
  rw [TorsorMapAlong.IsCompatible, connectionTransport_hom, connectionTransport_hom,
    Category.assoc, hi]
  exact hw

/-- **Every torsor with connection of the smaller group induces one of the larger group.** -/
theorem exists_inducedBundle [Algebra.FiniteType k H] (π : H →ₐc[k] H')
    (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ S))
    (c' : Q.ConnectionAlongFst) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S))
      (c : P.ConnectionAlongFst) (w : TorsorMapAlong π Q P), w.IsCompatible c' c := by
  have : IsMonHom (algHomEquivSpec (π : H →ₐ[k] H')) :=
    ((bialgSpec (CommRingCat.of k)).map (CommBialgCat.ofHom π).op).isMonHom_hom
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have : Flat ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
  obtain ⟨P, t, ht, hta⟩ :=
    SchemeTorsor.exists_induced_of_monHom (algHomEquivSpec (π : H →ₐ[k] H')) Q
  let w : TorsorMapAlong π Q P :=
    { hom := t
      hom_proj := ht
      act_hom := hta.trans (congrArg (· ≫ P.act) rfl) }
  obtain ⟨c, hc⟩ := exists_inducedConnection w c'
  exact ⟨P, c, w, hc⟩

end LanglandsSpectral

end
