import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationPoint

/-!
# Modifications from affine modifications

A modification of a torsor is glued from the torsor off the graphs and an affine modification on
the disc, and maps of affine modifications over maps of parameters glue to maps of modifications.

## Main results

* `LanglandsStatement.Modification.isPush_of_hom`
* `LanglandsStatement.Modification.exists_of_affineTorsor`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- A square through an isomorphism, from the square after it. -/
theorem comp_eq_comp_of_iso {C : Type*} [Category C] {T S P₀ M₀ Q : C} (i : T ≅ S)
    {eP : T ⟶ P₀} {o : P₀ ⟶ M₀} {eQ : T ⟶ Q} {b : Q ⟶ M₀} {t : S ⟶ Q}
    (hQ : eQ = i.hom ≫ t) (h : (i.inv ≫ eP) ≫ o = t ≫ b) : eP ≫ o = eQ ≫ b := by
  rw [hQ, Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]

/-- A square through an isomorphism, from a map after it. -/
theorem comp_eq_comp_of_iso_of_map {C : Type*} [Category C] {T S S' Q S₀ P₀ M₀ : C} (i : T ≅ S)
    {eP : T ⟶ P₀} {o : P₀ ⟶ M₀} {eQ : T ⟶ Q} {b : Q ⟶ M₀} {t : S ⟶ S'} {s : S' ⟶ Q}
    {G : S' ⟶ S₀} {p : S₀ ⟶ M₀} (hQ : eQ = i.hom ≫ t ≫ s) (hG : s ≫ b = G ≫ p)
    (h : (i.inv ≫ eP) ≫ o = t ≫ G ≫ p) : eP ≫ o = eQ ≫ b :=
  comp_eq_comp_of_iso i hQ (by rw [h, Category.assoc, hG])

/-- **A map of affine modifications over a map of parameters makes one modification the inverse
image of the other.** -/
theorem isPush_of_hom {M : Modification A x P} {M' : Modification B x P} {g : A →ₐ[k] B}
    (hg : g.comp M.map = M'.map)
    {r : AffineRestriction M.source (discι (paramTuple x M.map))} {φ}
    (h : IsAffineModel M.off r φ)
    {r' : AffineRestriction M'.source (discι (paramTuple x M'.map))} {φ'}
    (h' : IsAffineModel M'.off r' φ')
    (G : AffineTorsor.Hom (discHom (paramTuple_comp hg)) r.torsor r'.torsor)
    (hG : ∀ a, φ'.toAlgHom (G.toAlgHom a) =
      (puncturedChange x P hg).toAlgHom (φ.toAlgHom a)) :
    IsPush g M M' := by
  let ι : (P.pullback (puncturedι (paramTuple x M'.map) ≫ discToBase x M'.map)).tot ≅
      (Spec (.of (puncturedTorsor x P M'.map).A)).asOver (Spec (.of k)) :=
    (puncturedRestriction x P M'.map).iso
  have hι : IsModel (P.pullback (puncturedι (paramTuple x M'.map) ≫ discToBase x M'.map))
      (puncturedTorsor x P M'.map).isAlgebraCoaction ι := (puncturedRestriction x P M'.map).isModel
  obtain ⟨eQ, heQ⟩ : ∃ e : MapOver (puncturedι (paramTuple x M'.map))
        (P.pullback (puncturedι (paramTuple x M'.map) ≫ discToBase x M'.map))
        (M'.source.pullback (discι (paramTuple x M'.map))),
      e.hom = ι.hom ≫ algHomEquivSpec φ'.toAlgHom ≫ r'.iso.inv :=
    r'.isModel.exists_mapOver_of_algHom hι φ'.toAlgHom φ'.map_algebraMap φ'.isEquivariant
  obtain ⟨b₀, hb₀⟩ := r.isModel.exists_mapOver_of_algHom r'.isModel G.toAlgHom G.map_algebraMap
    G.isEquivariant
  let eP := puncturedLift x P M'.map
  let b := MapOver.ofPullback M'.source (discι (paramTuple x M'.map))
  let a₀ := (offMap x P hg).compOver M.off (complementMap_ι x hg)
  let b₀' := b₀.compOver (MapOver.ofPullback M.source (discι (paramTuple x M.map)))
    (discHom_comp_discι (paramTuple_comp hg))
  have hcp : complementPoint x P M'.map = ι.inv ≫ eP.hom := rfl
  have hab : eP.hom ≫ M'.off.hom = eQ.hom ≫ b.hom := by
    refine comp_eq_comp_of_iso ι heQ ?_
    rw [← hcp]
    refine h'.symm.trans ?_
    exact (Category.assoc (algHomEquivSpec φ'.toAlgHom) r'.iso.inv b.hom).symm
  have key : complementPoint x P M'.map ≫ (offMap x P hg).hom ≫ M.off.hom =
      algHomEquivSpec φ'.toAlgHom ≫ algHomEquivSpec G.toAlgHom ≫ r.point := by
    set Φ := algHomEquivSpec (puncturedChange x P hg).toAlgHom with hΦ
    have hΦc : Φ ≫ complementPoint x P M.map =
        complementPoint x P M'.map ≫ (offMap x P hg).hom :=
      puncturedChange_comp_complementPoint hg
    have hGs : algHomEquivSpec φ'.toAlgHom ≫ algHomEquivSpec G.toAlgHom =
        Φ ≫ algHomEquivSpec φ.toAlgHom := by
      rw [hΦ, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
      exact congrArg algHomEquivSpec (AlgHom.ext hG)
    refine Eq.trans ?_ (Category.assoc (algHomEquivSpec φ'.toAlgHom) (algHomEquivSpec G.toAlgHom)
      r.point)
    refine Eq.trans ?_ (congrArg (· ≫ r.point) hGs).symm
    refine Eq.trans ?_ ((congrArg (Φ ≫ ·) h).symm.trans
      (Category.assoc Φ (algHomEquivSpec φ.toAlgHom) r.point).symm)
    exact (Category.assoc (complementPoint x P M'.map) (offMap x P hg).hom M.off.hom).symm.trans
      ((congrArg (· ≫ M.off.hom) hΦc.symm).trans
        (Category.assoc Φ (complementPoint x P M.map) M.off.hom))
  have hab₀ : eP.hom ≫ a₀.hom = eQ.hom ≫ b₀'.hom := by
    refine comp_eq_comp_of_iso_of_map ι heQ
      (G := algHomEquivSpec G.toAlgHom) (p := r.point) ?_ ?_
    · rw [show b₀'.hom = b₀.hom ≫ M.source.pullbackFst (discι (paramTuple x M.map)) from rfl,
        hb₀, AffineRestriction.point]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [← hcp]
      exact key
  obtain ⟨m, hma, -⟩ := (hasGlueCharts_discι (paramTuple x M'.map)).exists_mapOver
    (isPullback_puncturedToComplement (paramTuple x M'.map)) eP eQ M'.off b hab
    (f := X ◁ algHomEquivSpec g) rfl rfl
    a₀ b₀' hab₀
  exact ⟨hg, m, hma⟩

/-- **An affine modification on the disc comes from a modification.** -/
theorem exists_of_affineTorsor [Algebra.FinitePresentation k H] (f : R →ₐ[k] A)
    (Q : AffineTorsor k H (discRing (paramTuple x f)))
    (φ : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing (paramTuple x f))
      (puncturedRing (paramTuple x f))) Q (puncturedTorsor x P f)) :
    ∃ (N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (Spec (.of A)).asOver (Spec (.of k))))
      (off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N)
      (e : (N.pullback (discι (paramTuple x f))).tot ≅ (Spec (.of Q.A)).asOver (Spec (.of k)))
      (he : IsModel (N.pullback (discι (paramTuple x f))) Q.isAlgebraCoaction e),
      IsAffineModel off ⟨Q, e, he⟩ φ := by
  have : Algebra.FinitePresentation (discRing (paramTuple x f)) Q.A :=
    Q.isTorsor.finitePresentation
  let y := paramTuple x f
  let K := puncturedRestriction x P f
  obtain ⟨eQ, heQ⟩ := (isModel_ofAlgebra Q.isAlgebraCoaction Q.isTorsor).exists_mapOver_of_algHom
    K.isModel φ.toAlgHom φ.map_algebraMap φ.isEquivariant
  have : CompactSpace (X ⊗ (Spec (.of A)).asOver (Spec (.of k))).left := by
    have : CompactSpace ((Spec (.of A)).asOver (Spec (.of k))).left :=
      inferInstanceAs (CompactSpace (Spec (.of A)))
    exact QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd X.hom ((Spec (.of A)).asOver (Spec (.of k))).hom)
  obtain ⟨N, a, b, hab⟩ := (hasGlueCharts_discι y).canGlue
    (isPullback_puncturedToComplement y) (puncturedLift x P f) eQ
  let l := (MapOver.ofPullback N (discι y)).lift b (𝟙 _) (Category.id_comp _)
  have : IsIso l.hom := IsPullback.isIso_fst_of_isIso l.isPullback
  refine ⟨N, a, _, isModel_of_mapOver Q l, ?_⟩
  have hl : l.hom ≫ N.pullbackFst (discι y) = b.hom := MapOver.lift_hom_fst _ _ _ _
  show algHomEquivSpec φ.toAlgHom ≫ l.hom ≫ N.pullbackFst (discι y) =
    (K.iso.inv ≫ (puncturedLift x P f).hom) ≫ a.hom
  rw [← cancel_epi K.iso.hom]
  refine Eq.trans ?_ (congrArg (K.iso.hom ≫ ·) (Category.assoc K.iso.inv
    (puncturedLift x P f).hom a.hom)).symm
  refine Eq.trans ?_ (Iso.hom_inv_id_assoc K.iso _).symm
  refine Eq.trans ?_ hab.symm
  refine Eq.trans ?_ ((congrArg (fun t => (K.iso.hom ≫ t) ≫ b.hom)
    (Category.comp_id (algHomEquivSpec φ.toAlgHom))).symm.trans
      (congrArg (· ≫ b.hom) heQ).symm)
  refine (congrArg (K.iso.hom ≫ ·) (congrArg (algHomEquivSpec φ.toAlgHom ≫ ·) hl)).trans ?_
  exact (Category.assoc K.iso.hom (algHomEquivSpec φ.toAlgHom) b.hom).symm

end LanglandsStatement.Modification
