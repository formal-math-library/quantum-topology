import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.Torsor.BaseChangeInverse
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.FamilyConnection

/-!
# Families of connections are the connections over the parameters

The torsors on `X × S` with a connection along `X` are the torsors with connection on `X_S` over
`S` under the base change of the group: every one of the latter comes from one of the former, the
connections correspond, and so do the maps.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.existsUnique_toConnection_eq`: connections.
* `AlgebraicGeometry.SchemeTorsor.existsUnique_familyIsoMap_eq`: isomorphisms of torsors.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.comm_iff`: those that respect connections.
* `AlgebraicGeometry.SchemeTorsor.exists_family_iso`: all torsors with connection occur.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry.Scheme.diagonalNeighbourhood
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G]

/-- The map from an inverse image along an isomorphism is an isomorphism. -/
instance isIso_pullbackFst {Y Y' : Over B} (A : SchemeTorsor G Y) (f : Y' ⟶ Y) [IsIso f] :
    IsIso (A.pullbackFst f) :=
  IsPullback.isIso_fst_of_isIso (A.isPullback_pullbackFst f) inferInstance

section Transfer

variable {B' : Scheme.{u}} {b : B' ⟶ B} {N : Over B} {N' : Over B'}
  {v : (Over.map b).obj N' ⟶ N} [IsIso v]

/-- Isomorphisms on `N` are those of the torsors over `B'` on an isomorphic scheme. -/
theorem existsUnique_iso_changeBase {A A' : SchemeTorsor G N}
    (ψ : changeBase b (A.pullback v) ≅ changeBase b (A'.pullback v)) :
    ∃! e : A ≅ A', changeBaseIso b (pullbackIso v e) = ψ := by
  let ψ' : MapOver (𝟙 N') (changeBase b (A.pullback v)) (changeBase b (A'.pullback v)) :=
    MapOver.ofIso ψ
  obtain ⟨n, hn, -⟩ := existsUnique_changeBase_eq ψ'
  let m : MapOver (CategoryTheory.inv v) A (A.pullback v) :=
    (MapOver.ofPullback A v).lift (MapOver.idMap A rfl) _ (IsIso.inv_hom_id v)
  have hm : A.pullbackFst v ≫ m.hom = 𝟙 _ := by
    rw [← cancel_mono (A.pullbackFst v), Category.assoc, Category.id_comp]
    exact congrArg (_ ≫ ·) (MapOver.lift_hom_fst _ _ _ _) |>.trans (Category.comp_id _)
  let e : A ≅ A' :=
    ((m.compOver n rfl).compOver (MapOver.ofPullback A' v) rfl).toIso
      (by rw [CategoryTheory.Functor.map_id, Category.comp_id, IsIso.inv_hom_id])
  have he : (pullbackIso v e).hom.hom = n.hom := by
    rw [← cancel_mono (A'.pullbackFst v), pullbackIso_hom_fst]
    change A.pullbackFst v ≫ (m.hom ≫ n.hom) ≫ A'.pullbackFst v = _
    rw [Category.assoc, reassoc_of% hm]
  have hψ : changeBaseIso b (pullbackIso v e) = ψ := by
    refine Iso.ext (SchemeTorsor.Hom.ext (changeBase_hom_ext b _ ?_))
    rw [map_changeBaseIso_hom, he, ← MapOver.map_changeBase_hom n, hn]
    rfl
  refine ⟨e, hψ, fun e' he' => ?_⟩
  refine Iso.ext (SchemeTorsor.Hom.ext ((cancel_epi (A.pullbackFst v)).1 ?_))
  have h := congrArg (fun i => (Over.map b).map i.hom.hom ≫ (changeBaseTotal b _).hom) he'
  rw [← hψ] at h
  simp only [map_changeBaseIso_hom] at h
  rw [← pullbackIso_hom_fst, ← pullbackIso_hom_fst, (cancel_epi _).1 h]

omit [IsIso v] in
/-- The change of base of a composite of isomorphisms. -/
theorem changeBaseIso_trans {Y : Over B'} {A A' A'' : SchemeTorsor G ((Over.map b).obj Y)}
    (e : A ≅ A') (e' : A' ≅ A'') :
    changeBaseIso b (e ≪≫ e') = changeBaseIso b e ≪≫ changeBaseIso b e' := by
  refine Iso.ext (SchemeTorsor.Hom.ext (changeBase_hom_ext b _ ?_))
  rw [map_changeBaseIso_hom, Iso.trans_hom, Iso.trans_hom, comp_hom, comp_hom,
    Functor.map_comp, Category.assoc, map_changeBaseIso_hom, map_changeBaseIso_hom_assoc]

omit [IsIso v] in
/-- The inverse image of a composite of isomorphisms. -/
theorem pullbackIso_trans {A A' A'' : SchemeTorsor G N} (e : A ≅ A') (e' : A' ≅ A'') :
    pullbackIso v (e ≪≫ e') = pullbackIso v e ≪≫ pullbackIso v e' :=
  (pullbackFunctor v).mapIso_trans e e'

end Transfer

variable {X : Over B} {S : Over B} {P P' : SchemeTorsor G (X ⊗ S)}

/-- An isomorphism of torsors on `X × S`, on `X_S`. -/
def familyIsoMap (e : P ≅ P') : familyTorsor P ≅ familyTorsor P' :=
  changeBaseIso S.hom (pullbackIso (familyIso X S).hom e)

/-- **Isomorphisms of torsors on `X × S` are those on `X_S`.** -/
theorem existsUnique_familyIsoMap_eq (ψ : familyTorsor P ≅ familyTorsor P') :
    ∃! e : P ≅ P', familyIsoMap e = ψ :=
  existsUnique_iso_changeBase ψ

variable [IsSeparated X.hom]

namespace ConnectionAlongFst

omit [IsSeparated X.hom] in
theorem map_familyIsoMap_hom (e : P ≅ P') :
    (Over.map S.hom).map (familyIsoMap e).hom.hom ≫ familyFst P' = familyFst P ≫ e.hom.hom := by
  rw [familyFst, familyFst, familyIsoMap, map_changeBaseIso_hom_assoc, pullbackIso_hom_fst,
    Category.assoc]

omit [IsSeparated X.hom] in
instance isIso_familyFst (P : SchemeTorsor G (X ⊗ S)) : IsIso (familyFst P) := by
  unfold familyFst
  infer_instance

variable (v : (Over.map S.hom).obj (firstOver ((Over.pullback S.hom).obj X)) ⟶ firstOver X ⊗ S)
  {p : firstOver ((Over.pullback S.hom).obj X) ⟶ (Over.pullback S.hom).obj X}
  {q : firstOver X ⊗ S ⟶ X ⊗ S}

omit [IsSeparated X.hom] in
/-- The identification of the inverse images is natural in the torsor. -/
theorem neighbourhoodIso_natural (e : P ≅ P')
    (w : v ≫ q = (Over.map S.hom).map p ≫ (familyIso X S).hom) :
    neighbourhoodIso P v w ≪≫ pullbackIso p (familyIsoMap e) =
      changeBaseIso S.hom (pullbackIso v (pullbackIso q e)) ≪≫ neighbourhoodIso P' v w := by
  refine Iso.ext (SchemeTorsor.Hom.ext
    (((familyTorsor P').isPullback_pullbackFst p).hom_ext ?_ ?_))
  · refine familyTorsor_hom_ext ?_ ?_
    · simp only [Iso.trans_hom, comp_hom, Category.assoc, pullbackIso_hom_fst, Functor.map_comp]
      rw [map_familyIsoMap_hom, ← Category.assoc ((Over.map S.hom).map _), ← Category.assoc,
        Category.assoc _ _ (familyFst P), map_neighbourhoodIso_hom v w,
        map_neighbourhoodIso_hom v w, map_changeBaseIso_hom_assoc,
        reassoc_of% pullbackIso_hom_fst v (pullbackIso q e), pullbackIso_hom_fst]
      simp only [Category.assoc]
    · simp only [Category.assoc, pullbackFst_proj, Hom.hom_proj_assoc]
  · simp

variable [IsIso v] (w₁ : v ≫ firstFst X ▷ S =
    (Over.map S.hom).map (firstFst _) ≫ (familyIso X S).hom)
  (w₂ : v ≫ firstSnd X ▷ S = (Over.map S.hom).map (firstSnd _) ≫ (familyIso X S).hom)
  (w₀ : (Over.map S.hom).map (firstDiag _) ≫ v = (familyIso X S).hom ≫ firstDiag X ▷ S)

/-- Connections over `S` are connections along `X`. -/
theorem existsUnique_toConnectionOfMap_eq (C' : (familyTorsor P).Connection) :
    ∃! C : P.ConnectionAlongFst, C.toConnectionOfMap v w₁ w₂ w₀ = C' := by
  obtain ⟨e, he, huniq⟩ := existsUnique_iso_changeBase (v := v)
    (neighbourhoodIso P v w₂ ≪≫ C'.iso ≪≫ (neighbourhoodIso P v w₁).symm)
  have htr : neighbourhoodTransfer P v e w₁ w₂ = C'.iso := by
    rw [neighbourhoodTransfer, he]
    simp
  have hdiag : P.IsIdOnSection (firstDiag X ▷ S) (firstSnd X ▷ S) (firstFst X ▷ S)
      firstDiag_whisker_snd firstDiag_whisker_fst e := by
    rw [IsIdOnSection, ← cancel_epi (familyFst P)]
    refine (P.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, sectionLift_fst, Category.comp_id,
        ← Category.assoc (familyFst P), ← map_sectionLift_inv v w₂ (firstDiag_firstSnd _)
          firstDiag_whisker_snd w₀]
      simp only [Category.assoc]
      rw [← map_neighbourhoodTransfer v e w₁ w₂, htr, ← Functor.map_comp_assoc,
        reassoc_of% C'.iso_diag, sectionLift_fst, CategoryTheory.Functor.map_id, Category.id_comp]
    · simp
  refine ⟨⟨e, hdiag⟩, SchemeTorsor.Connection.ext htr, fun C hC => ?_⟩
  refine ConnectionAlongFst.ext (huniq C.iso ?_)
  have h : neighbourhoodTransfer P v C.iso w₁ w₂ = C'.iso := congrArg Connection.iso hC
  rw [← h, neighbourhoodTransfer]
  simp

omit [IsIso v] in
/-- The isomorphism is one of torsors with connection exactly when it is one along `X`. -/
theorem comm_iff_ofMap [IsIso v] (C : P.ConnectionAlongFst) (C' : P'.ConnectionAlongFst)
    (e : P ≅ P') :
    pullbackMap (firstSnd _) (familyIsoMap e).hom ≫ (C'.toConnectionOfMap v w₁ w₂ w₀).iso.hom =
        (C.toConnectionOfMap v w₁ w₂ w₀).iso.hom ≫ pullbackMap (firstFst _) (familyIsoMap e).hom ↔
      pullbackIso (firstSnd X ▷ S) e ≪≫ C'.iso = C.iso ≪≫ pullbackIso (firstFst X ▷ S) e := by
  have h₁ := neighbourhoodIso_natural v e w₁
  have h₂ := neighbourhoodIso_natural v e w₂
  have e₂ : pullbackIso (firstSnd _) (familyIsoMap e) ≪≫ neighbourhoodTransfer P' v C'.iso w₁ w₂ =
      (neighbourhoodIso P v w₂).symm ≪≫
        changeBaseIso S.hom (pullbackIso v (pullbackIso (firstSnd X ▷ S) e ≪≫ C'.iso)) ≪≫
          neighbourhoodIso P' v w₁ := by
    rw [pullbackIso_trans, changeBaseIso_trans]
    conv_lhs => rw [show pullbackIso (firstSnd _) (familyIsoMap e) =
      (neighbourhoodIso P v w₂).symm ≪≫ changeBaseIso S.hom
        (pullbackIso v (pullbackIso (firstSnd X ▷ S) e)) ≪≫ neighbourhoodIso P' v w₂ by
          rw [← h₂, Iso.symm_self_id_assoc]]
    simp [neighbourhoodTransfer]
  have e₁ : neighbourhoodTransfer P v C.iso w₁ w₂ ≪≫ pullbackIso (firstFst _) (familyIsoMap e) =
      (neighbourhoodIso P v w₂).symm ≪≫
        changeBaseIso S.hom (pullbackIso v (C.iso ≪≫ pullbackIso (firstFst X ▷ S) e)) ≪≫
          neighbourhoodIso P' v w₁ := by
    rw [pullbackIso_trans, changeBaseIso_trans, neighbourhoodTransfer, Iso.trans_assoc,
      Iso.trans_assoc, h₁, Iso.trans_assoc]
  constructor
  · intro h
    have h' : (neighbourhoodIso P v w₂).symm ≪≫
        changeBaseIso S.hom (pullbackIso v (pullbackIso (firstSnd X ▷ S) e ≪≫ C'.iso)) ≪≫
          neighbourhoodIso P' v w₁ = (neighbourhoodIso P v w₂).symm ≪≫
        changeBaseIso S.hom (pullbackIso v (C.iso ≪≫ pullbackIso (firstFst X ▷ S) e)) ≪≫
          neighbourhoodIso P' v w₁ := e₂.symm.trans ((Iso.ext h).trans e₁)
    refine (existsUnique_iso_changeBase (v := v) _).unique
      (Iso.ext ?_) (rfl : changeBaseIso S.hom
        (pullbackIso v (C.iso ≪≫ pullbackIso (firstFst X ▷ S) e)) = _)
    have h'' := congrArg Iso.hom h'
    simp only [Iso.trans_hom, Iso.symm_hom] at h''
    exact (cancel_mono _).1 ((cancel_epi _).1 h'')
  · intro h
    exact congrArg Iso.hom (e₂.trans ((congrArg (fun z => (neighbourhoodIso P v w₂).symm ≪≫
      changeBaseIso S.hom (pullbackIso v z) ≪≫ neighbourhoodIso P' v w₁) h).trans e₁.symm))

omit [IsIso v] in
/-- **Connections over `S` are exactly the connections along `X`.** -/
theorem existsUnique_toConnection_eq (C' : (familyTorsor P).Connection) :
    ∃! C : P.ConnectionAlongFst, C.toConnection S = C' :=
  haveI := (exists_neighbourhoodMap X S).choose_spec.2.2.2
  existsUnique_toConnectionOfMap_eq _ _ _ _ C'

omit [IsIso v] in
/-- **Isomorphisms respect connections over `S` exactly when they respect them along `X`.** -/
theorem comm_iff (C : P.ConnectionAlongFst) (C' : P'.ConnectionAlongFst) (e : P ≅ P') :
    pullbackMap (firstSnd _) (familyIsoMap e).hom ≫ (C'.toConnection S).iso.hom =
        (C.toConnection S).iso.hom ≫ pullbackMap (firstFst _) (familyIsoMap e).hom ↔
      pullbackIso (firstSnd X ▷ S) e ≪≫ C'.iso = C.iso ≪≫ pullbackIso (firstFst X ▷ S) e :=
  haveI := (exists_neighbourhoodMap X S).choose_spec.2.2.2
  comm_iff_ofMap _ _ _ _ C C' e

end ConnectionAlongFst

omit [IsSeparated X.hom] in
/-- An isomorphism of torsors carries connections with it. -/
theorem exists_connection_of_torsorIso {B₁ : Scheme.{u}} {G₁ X₁ : Over B₁} [GrpObj G₁]
    [IsSeparated X₁.hom] {A A' : SchemeTorsor G₁ X₁} (ι : A ≅ A') (C : A'.Connection) :
    ∃ C₀ : A.Connection,
      pullbackMap (firstSnd X₁) ι.hom ≫ C.iso.hom =
        C₀.iso.hom ≫ pullbackMap (firstFst X₁) ι.hom := by
  let e := pullbackIso (firstSnd X₁) ι ≪≫ C.iso ≪≫ (pullbackIso (firstFst X₁) ι).symm
  refine ⟨⟨e, ?_⟩, ?_⟩
  · have hd : ∀ (p : firstOver X₁ ⟶ X₁) (h : firstDiag X₁ ≫ p = 𝟙 X₁),
        A.sectionLift (firstDiag X₁) p h ≫ (pullbackIso p ι).hom.hom =
          ι.hom.hom ≫ A'.sectionLift (firstDiag X₁) p h := fun p h => by
      refine (A'.isPullback_pullbackFst p).hom_ext ?_ ?_
      · rw [Category.assoc, pullbackIso_hom_fst, sectionLift_fst_assoc, Category.assoc,
          sectionLift_fst, Category.comp_id]
      · simp
    have hi : (pullbackIso (firstFst X₁) ι).hom.hom ≫ (pullbackIso (firstFst X₁) ι).inv.hom =
        𝟙 _ := by rw [← comp_hom, Iso.hom_inv_id, id_hom]
    simp only [e, Iso.trans_hom, Iso.symm_hom, comp_hom]
    rw [reassoc_of% hd (firstSnd X₁) (firstDiag_firstSnd X₁), reassoc_of% C.iso_diag,
      ← reassoc_of% hd (firstFst X₁) (firstDiag_firstFst X₁), hi, Category.comp_id]
  · change (pullbackIso (firstSnd X₁) ι).hom ≫ C.iso.hom = e.hom ≫ (pullbackIso (firstFst X₁) ι).hom
    simp [e]

/-- **Every torsor with connection on `X_S` over `S` is that of a family.** -/
theorem exists_family_iso
    (A : TorsorWithConnection ((Over.pullback S.hom).obj G) ((Over.pullback S.hom).obj X)) :
    ∃ (P : SchemeTorsor G (X ⊗ S)) (C : P.ConnectionAlongFst),
      Nonempty ((⟨familyTorsor P, C.toConnection S⟩ : TorsorWithConnection
        ((Over.pullback S.hom).obj G) ((Over.pullback S.hom).obj X)) ⟶ A) := by
  obtain ⟨Q, ⟨ι⟩⟩ := exists_changeBase_iso S.hom A.torsor
  let j := familyIso X S
  let P := Q.pullback j.inv
  let m : MapOver (𝟙 _) (P.pullback j.hom) Q :=
    (MapOver.ofPullback P j.hom).compOver (MapOver.ofPullback Q j.inv) j.hom_inv_id
  let ι' : familyTorsor P ≅ A.torsor := changeBaseIso S.hom (m.toIso rfl) ≪≫ ι
  obtain ⟨C₀, hC₀⟩ := exists_connection_of_torsorIso ι' A.connection
  obtain ⟨C, hC, -⟩ := ConnectionAlongFst.existsUnique_toConnection_eq (P := P) C₀
  exact ⟨P, C, ⟨⟨ι'.hom, by rw [hC]; exact hC₀⟩⟩⟩

end AlgebraicGeometry.SchemeTorsor
