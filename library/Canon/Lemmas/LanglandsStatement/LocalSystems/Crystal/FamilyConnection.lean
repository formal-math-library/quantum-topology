import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.BaseChange
import Canon.Lemmas.ClassicalLanglands.Torsor.BaseChange

/-!
# A family of connections is a connection over the parameters

For `X` and `S` over `B`, with `X` separated, a torsor on `X × S` with a connection along `X` is a
torsor with connection on `X_S` over `S` under the base change of the group.

## Main results

* `AlgebraicGeometry.SchemeTorsor.familyTorsor`: the torsor on `X_S` over `S`.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.toConnection`: its connection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry.Scheme.diagonalNeighbourhood
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G X : Over B} [GrpObj G] (S : Over B)

/-- The base change of `X` is separated. -/
instance isSeparated_pullback_hom [IsSeparated X.hom] :
    IsSeparated ((Over.pullback S.hom).obj X).hom :=
  inferInstanceAs (IsSeparated (pullback.snd X.hom S.hom))

variable (X) in
/-- `X × S` over `B` is `X_S`. -/
def familyIso : (Over.map S.hom).obj ((Over.pullback S.hom).obj X) ≅ X ⊗ S :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans pullback.condition)

variable {S}

/-- The torsor on `X_S` over `S`. -/
abbrev familyTorsor (P : SchemeTorsor G (X ⊗ S)) :
    SchemeTorsor ((Over.pullback S.hom).obj G) ((Over.pullback S.hom).obj X) :=
  changeBase S.hom (P.pullback (familyIso X S).hom)

variable [IsSeparated X.hom]

variable (X S) in
/-- The neighbourhood of the diagonal of `X_S` over `S` is that of `X`, times `S`. -/
theorem exists_neighbourhoodMap :
    ∃ v : (Over.map S.hom).obj (firstOver ((Over.pullback S.hom).obj X)) ⟶ firstOver X ⊗ S,
      v ≫ firstFst X ▷ S = (Over.map S.hom).map (firstFst _) ≫ (familyIso X S).hom ∧
      v ≫ firstSnd X ▷ S = (Over.map S.hom).map (firstSnd _) ≫ (familyIso X S).hom ∧
      (Over.map S.hom).map (firstDiag ((Over.pullback S.hom).obj X)) ≫ v =
        (familyIso X S).hom ≫ firstDiag X ▷ S ∧ IsIso v := by
  let X' := (Over.pullback S.hom).obj X
  have h : IsPullback (pullback.fst X.hom S.hom) X'.hom X.hom S.hom :=
    IsPullback.of_hasPullback _ _
  obtain ⟨v₀, hv, hsnd, hdiag⟩ := exists_isPullback_fst h 1
  have hw : v₀ ≫ (firstOver X).hom = (firstOver X').hom ≫ S.hom := by
    change v₀ ≫ fst X.hom 1 ≫ X.hom = (fst X'.hom 1 ≫ X'.hom) ≫ S.hom
    rw [reassoc_of% hv.w, h.w, Category.assoc]
  let q₁ : (Over.map S.hom).obj (firstOver X') ⟶ firstOver X := Over.homMk v₀ hw
  let q₂ : (Over.map S.hom).obj (firstOver X') ⟶ S := Over.homMk (firstOver X').hom rfl
  refine ⟨lift q₁ q₂, ?_, ?_, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_whiskerRight, lift_fst]
      exact Over.OverMorphism.ext (hv.w.trans (congrArg (· ≫ _) (Category.comp_id _).symm))
    · rw [lift_whiskerRight, lift_snd]
      exact Over.OverMorphism.ext (congrArg (· ≫ X'.hom) (Category.comp_id _).symm)
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_whiskerRight, lift_fst]
      exact Over.OverMorphism.ext (hsnd.trans (congrArg (· ≫ _) (Category.comp_id _).symm))
    · rw [lift_whiskerRight, lift_snd]
      exact Over.OverMorphism.ext ((condition X'.hom 1).trans
        (congrArg (· ≫ X'.hom) (Category.comp_id _).symm))
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst]
      exact Over.OverMorphism.ext (hdiag.trans (congrArg (· ≫ diag X.hom 1)
        (Category.id_comp _).symm) |>.trans (Category.assoc _ _ _))
    · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd]
      exact Over.OverMorphism.ext ((diag_fst_assoc X'.hom 1 X'.hom).trans
        (Category.id_comp _).symm)
  · have hpb : IsPullback v₀ (firstOver X').hom (firstOver X).hom S.hom := hv.paste_vert h
    have : IsIso ((Over.forget B).map (lift q₁ q₂)) := by
      rw [show (Over.forget B).map (lift q₁ q₂) = hpb.isoPullback.hom from pullback.hom_ext
        ((congrArg CommaMorphism.left (lift_fst q₁ q₂)).trans hpb.isoPullback_hom_fst.symm)
        ((congrArg CommaMorphism.left (lift_snd q₁ q₂)).trans hpb.isoPullback_hom_snd.symm)]
      exact hpb.isoPullback.isIso_hom
    exact isIso_of_reflects_iso _ (Over.forget B)

/-- An isomorphism of torsors gives one of their inverse images. -/
def pullbackIso {Y Y' : Over B} {T T' : SchemeTorsor G Y} (f : Y' ⟶ Y) (e : T ≅ T') :
    T.pullback f ≅ T'.pullback f :=
  (pullbackFunctor f).mapIso e

omit [IsSeparated X.hom] in
theorem pullbackIso_hom_fst {Y Y' : Over B} {T T' : SchemeTorsor G Y} (f : Y' ⟶ Y) (e : T ≅ T') :
    (pullbackIso f e).hom.hom ≫ T'.pullbackFst f = T.pullbackFst f ≫ e.hom.hom :=
  pullbackMap_fst e.hom

namespace ConnectionAlongFst

variable {P : SchemeTorsor G (X ⊗ S)} (C : P.ConnectionAlongFst)
variable (v : (Over.map S.hom).obj (firstOver ((Over.pullback S.hom).obj X)) ⟶ firstOver X ⊗ S)
variable {p : firstOver ((Over.pullback S.hom).obj X) ⟶ (Over.pullback S.hom).obj X}
  {q : firstOver X ⊗ S ⟶ X ⊗ S}

variable (P) in
/-- An inverse image of `P` on the neighbourhood maps to the torsor on `X_S`. -/
def neighbourhoodMapOver (w : v ≫ q = (Over.map S.hom).map p ≫ (familyIso X S).hom) :
    MapOver p (changeBase S.hom ((P.pullback q).pullback v)) (familyTorsor P) :=
  MapOver.changeBase ((MapOver.ofPullback P _).lift
    ((MapOver.ofPullback _ v).compOver (MapOver.ofPullback P q) w) _ rfl)

variable (P) in
/-- The same as an isomorphism with the inverse image of the torsor on `X_S`. -/
def neighbourhoodIso (w : v ≫ q = (Over.map S.hom).map p ≫ (familyIso X S).hom) :
    changeBase S.hom ((P.pullback q).pullback v) ≅ (familyTorsor P).pullback p :=
  isoPullback (neighbourhoodMapOver P v w).hom (neighbourhoodMapOver P v w).isPullback
    (neighbourhoodMapOver P v w).act_hom

/-- The torsor on `X_S` maps to `P`. -/
def familyFst (P : SchemeTorsor G (X ⊗ S)) :
    (Over.map S.hom).obj (familyTorsor P).tot ⟶ P.tot :=
  (changeBaseTotal S.hom _).hom ≫ P.pullbackFst (familyIso X S).hom

omit [IsSeparated X.hom] in
theorem familyFst_proj (P : SchemeTorsor G (X ⊗ S)) :
    familyFst P ≫ P.proj = (Over.map S.hom).map (familyTorsor P).proj ≫ (familyIso X S).hom := by
  rw [familyFst, Category.assoc, pullbackFst_proj, ← Category.assoc, changeBaseTotal_hom_proj]

omit [IsSeparated X.hom] in
/-- Maps to the torsor on `X_S` are determined by their composites with the two maps. -/
theorem familyTorsor_hom_ext {T : Over S.left} {x y : T ⟶ (familyTorsor P).tot}
    (h : (Over.map S.hom).map x ≫ familyFst P = (Over.map S.hom).map y ≫ familyFst P)
    (h' : x ≫ (familyTorsor P).proj = y ≫ (familyTorsor P).proj) : x = y := by
  refine changeBase_hom_ext S.hom _ ((P.isPullback_pullbackFst _).hom_ext ?_ ?_)
  · simpa only [familyFst, Category.assoc] using h
  · have h'' := congrArg ((Over.map S.hom).map) h'
    rw [Functor.map_comp, Functor.map_comp] at h''
    rw [Category.assoc, Category.assoc, changeBaseTotal_hom_proj]
    exact h''

omit [IsSeparated X.hom] in
/-- The map to `P` of an inverse image on the neighbourhood. -/
@[reassoc]
theorem map_neighbourhoodIso_hom (w : v ≫ q = (Over.map S.hom).map p ≫ (familyIso X S).hom) :
    (Over.map S.hom).map (neighbourhoodIso P v w).hom.hom ≫
        (Over.map S.hom).map ((familyTorsor P).pullbackFst p) ≫ familyFst P =
      (changeBaseTotal S.hom _).hom ≫ (P.pullback q).pullbackFst v ≫ P.pullbackFst q := by
  rw [← Functor.map_comp_assoc, neighbourhoodIso, isoPullback_hom_fst, neighbourhoodMapOver,
    familyFst, MapOver.map_changeBase_hom_assoc]
  exact congrArg (_ ≫ ·) (MapOver.lift_hom_fst _ _ _ _)

variable (P) in
/-- An isomorphism of inverse images on the neighbourhood, on the torsor on `X_S`. -/
def neighbourhoodTransfer {q₁ q₂ : firstOver X ⊗ S ⟶ X ⊗ S}
    {p₁ p₂ : firstOver ((Over.pullback S.hom).obj X) ⟶ (Over.pullback S.hom).obj X}
    (e : P.pullback q₂ ≅ P.pullback q₁)
    (w₁ : v ≫ q₁ = (Over.map S.hom).map p₁ ≫ (familyIso X S).hom)
    (w₂ : v ≫ q₂ = (Over.map S.hom).map p₂ ≫ (familyIso X S).hom) :
    (familyTorsor P).pullback p₂ ≅ (familyTorsor P).pullback p₁ :=
  (neighbourhoodIso P v w₂).symm ≪≫
    changeBaseIso S.hom (pullbackIso v e) ≪≫ neighbourhoodIso P v w₁

omit [IsSeparated X.hom] in
/-- The transferred isomorphism is the isomorphism, seen in `P`. -/
theorem map_neighbourhoodTransfer {q₁ q₂ : firstOver X ⊗ S ⟶ X ⊗ S}
    {p₁ p₂ : firstOver ((Over.pullback S.hom).obj X) ⟶ (Over.pullback S.hom).obj X}
    (e : P.pullback q₂ ≅ P.pullback q₁)
    (w₁ : v ≫ q₁ = (Over.map S.hom).map p₁ ≫ (familyIso X S).hom)
    (w₂ : v ≫ q₂ = (Over.map S.hom).map p₂ ≫ (familyIso X S).hom) :
    (Over.map S.hom).map ((neighbourhoodTransfer P v e w₁ w₂).hom.hom ≫
        (familyTorsor P).pullbackFst p₁) ≫ familyFst P =
      (Over.map S.hom).map (neighbourhoodIso P v w₂).inv.hom ≫ (changeBaseTotal S.hom _).hom ≫
        (P.pullback q₂).pullbackFst v ≫ e.hom.hom ≫ P.pullbackFst q₁ := by
  simp only [neighbourhoodTransfer, Iso.trans_hom, Iso.symm_hom, comp_hom, Functor.map_comp,
    Category.assoc]
  rw [map_neighbourhoodIso_hom v w₁, map_changeBaseIso_hom_assoc,
    reassoc_of% pullbackIso_hom_fst v e]

omit [IsSeparated X.hom] in
/-- A common section of the maps carries `P` into the inverse image on the neighbourhood. -/
theorem map_sectionLift_inv {q : firstOver X ⊗ S ⟶ X ⊗ S}
    {p : firstOver ((Over.pullback S.hom).obj X) ⟶ (Over.pullback S.hom).obj X}
    (w : v ≫ q = (Over.map S.hom).map p ≫ (familyIso X S).hom)
    {d : (Over.pullback S.hom).obj X ⟶ firstOver ((Over.pullback S.hom).obj X)}
    {d₀ : X ⊗ S ⟶ firstOver X ⊗ S} (hd : d ≫ p = 𝟙 _) (hd₀ : d₀ ≫ q = 𝟙 _)
    (w₀ : (Over.map S.hom).map d ≫ v = (familyIso X S).hom ≫ d₀) :
    (Over.map S.hom).map ((familyTorsor P).sectionLift d p hd) ≫
        (Over.map S.hom).map (neighbourhoodIso P v w).inv.hom ≫
          (changeBaseTotal S.hom _).hom ≫ (P.pullback q).pullbackFst v =
      familyFst P ≫ P.sectionLift d₀ q hd₀ := by
  let σ := (familyTorsor P).sectionLift d p hd ≫ (neighbourhoodIso P v w).inv.hom
  have hσ : σ ≫ (neighbourhoodIso P v w).hom.hom = (familyTorsor P).sectionLift d p hd := by
    rw [Category.assoc, ← comp_hom, Iso.inv_hom_id, id_hom, Category.comp_id]
  have hσp : σ ≫ (changeBase S.hom ((P.pullback q).pullback v)).proj =
      (familyTorsor P).proj ≫ d := by
    rw [Category.assoc, Hom.hom_proj, sectionLift_proj]
  rw [← Functor.map_comp_assoc]
  apply (P.isPullback_pullbackFst q).hom_ext
  · rw [Category.assoc, Category.assoc, Category.assoc, sectionLift_fst, Category.comp_id]
    rw [← map_neighbourhoodIso_hom v w, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, reassoc_of% hσ, sectionLift_fst, CategoryTheory.Functor.map_id,
      Category.id_comp]
  · rw [Category.assoc, Category.assoc, Category.assoc, sectionLift_proj,
      ← Category.assoc (familyFst P), familyFst_proj, Category.assoc, pullbackFst_proj,
      changeBaseTotal_hom_proj_assoc, ← Functor.map_comp_assoc, hσp, Functor.map_comp,
      Category.assoc, w₀]

/-- **A connection along `X` on a torsor on `X × S` is one on the torsor on `X_S` over `S`.** -/
def toConnectionOfMap (w₁ : v ≫ firstFst X ▷ S =
      (Over.map S.hom).map (firstFst _) ≫ (familyIso X S).hom)
    (w₂ : v ≫ firstSnd X ▷ S = (Over.map S.hom).map (firstSnd _) ≫ (familyIso X S).hom)
    (w₀ : (Over.map S.hom).map (firstDiag _) ≫ v = (familyIso X S).hom ≫ firstDiag X ▷ S) :
    (familyTorsor P).Connection where
  iso := neighbourhoodTransfer P v C.iso w₁ w₂
  iso_diag := by
    apply ((familyTorsor P).isPullback_pullbackFst _).hom_ext
    · apply familyTorsor_hom_ext
      · rw [Category.assoc, sectionLift_fst, CategoryTheory.Functor.map_id, Category.id_comp,
          Functor.map_comp, Category.assoc, map_neighbourhoodTransfer]
        refine Eq.trans ?_ (Category.comp_id (familyFst P))
        rw [← P.sectionLift_fst (firstDiag X ▷ S) (firstFst X ▷ S) firstDiag_whisker_fst,
          ← C.iso_diag, ← Category.assoc (familyFst P), ← Category.assoc (familyFst P),
          ← map_sectionLift_inv v w₂ (firstDiag_firstSnd _) firstDiag_whisker_snd w₀]
        simp only [Category.assoc]
      · simp only [Category.assoc, pullbackFst_proj, Hom.hom_proj_assoc, sectionLift_proj_assoc]

    · rw [Category.assoc, Hom.hom_proj, sectionLift_proj, sectionLift_proj]

variable (S) in
/-- **A connection along `X` on a torsor on `X × S`, as a connection over `S`.** -/
def toConnection : (familyTorsor P).Connection :=
  C.toConnectionOfMap _ (exists_neighbourhoodMap X S).choose_spec.1
    (exists_neighbourhoodMap X S).choose_spec.2.1 (exists_neighbourhoodMap X S).choose_spec.2.2.1

end ConnectionAlongFst

end AlgebraicGeometry.SchemeTorsor
