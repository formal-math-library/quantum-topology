/-
The unit endofunctor of a module 2-category with its half-braiding.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CocycleIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitBraid

/-!
# The half-braiding of the unit endofunctor

The braid of the unit makes the identity endofunctor of a module 2-category an object of the
Drinfeld centre: its monoidality cells are natural and coherent at three objects, because all their
components are compositions of trivialisations.

* `FurtherProofs.EmergentFermions.isTriv_splitIso_unit`: the monoidality cells at an object.
* `FurtherProofs.EmergentFermions.unitHalfBraiding`: the half-braiding.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The two trivialisations of a composite with an identity. -/
theorem core_trivIdRight {o : Q} {f : o ⟶ o} (e : f ≅ 𝟙 o) :
    whiskerRightIso e (𝟙 o) ≪≫ λ_ (𝟙 o) = ρ_ f ≪≫ e := by
  ext
  simp [unitors_equal]

/-- The rebracketings around a unit. -/
theorem core_unitRebracket {P : Type u₁} [Bicategory.{w₁, v₁} P] (K : P ⥤ᵖ Q) {p p' : P}
    (s : p ⟶ p') {i : p ⟶ p} (e : i ≅ 𝟙 p) {c : Q} (γ : K.obj p' ⟶ c) :
    (𝟙 (K.map s) ▷ (γ ≫ 𝟙 c) ≫
        K.map s ◁ ((ρ_ γ).hom ≫ (whiskerRightIso (K.mapId p') γ ≪≫ λ_ γ).inv)) ≫
      ((α_ _ _ _).inv ≫ (K.mapComp s (𝟙 p')).inv ▷ γ) ≫
        K.map₂ ((ρ_ s).hom ≫ (whiskerRightIso e s ≪≫ λ_ s).inv) ▷ γ =
    ((α_ _ _ _).inv ≫ 𝟙 (K.map s ≫ γ) ▷ 𝟙 c) ≫
      ((ρ_ (K.map s ≫ γ)).hom ≫
        (whiskerRightIso (K.map₂Iso e ≪≫ K.mapId p) (K.map s ≫ γ) ≪≫ λ_ _).inv) ≫
          (α_ _ _ _).inv ≫ (K.mapComp i s).inv ▷ γ := by
  have h₁ : (K.mapComp s (𝟙 p')).inv ≫ K.map₂ (ρ_ s).hom =
      K.map s ◁ (K.mapId p').hom ≫ (ρ_ (K.map s)).hom := by
    rw [K.map₂_right_unitor, Iso.inv_hom_id_assoc]
  have h₂ : K.map₂ (λ_ s).inv ≫ K.map₂ (e.inv ▷ s) =
      (λ_ (K.map s)).inv ≫ (K.mapId p).inv ▷ K.map s ≫ K.map₂ e.inv ▷ K.map s ≫
        (K.mapComp i s).inv := by
    have : K.map₂ (λ_ s).inv = (λ_ (K.map s)).inv ≫ (K.mapId p).inv ▷ K.map s ≫
        (K.mapComp (𝟙 p) s).inv := by
      rw [← cancel_mono (K.map₂ (λ_ s).hom), ← K.map₂_comp, Iso.inv_hom_id, K.map₂_id,
        K.map₂_left_unitor]
      simp
    rw [this, K.map₂_whisker_right]
    simp
  simp only [Iso.trans_inv, whiskerRightIso_inv, K.map₂_comp, comp_whiskerRight,
    PrelaxFunctor.map₂Iso_inv]
  calc
    _ = 𝟙 _ ⊗≫ K.map s ◁ (K.mapId p').inv ▷ γ ⊗≫
          ((K.mapComp s (𝟙 p')).inv ≫ K.map₂ (ρ_ s).hom) ▷ γ ⊗≫
          (K.map₂ (λ_ s).inv ≫ K.map₂ (e.inv ▷ s)) ▷ γ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ K.map s ◁ ((K.mapId p').inv ≫ (K.mapId p').hom) ▷ γ ⊗≫
          (K.mapId p).inv ▷ (K.map s ≫ γ) ⊗≫ K.map₂ e.inv ▷ (K.map s ≫ γ) ⊗≫
          (K.mapComp i s).inv ▷ γ := by rw [h₁, h₂]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A unit square along a trivialised 2-morphism is trivialised. -/
theorem core_isTriv_of_isUnitSquare {o : Q} {u w t t' : o ⟶ o} {n : u ≫ t' ⟶ t ≫ w} {κ : u ⟶ w}
    {e : t ≅ 𝟙 o} {e' : t' ≅ 𝟙 o} (h : IsUnitSquare n κ e e') {tu : u ≅ 𝟙 o} {tw : w ≅ 𝟙 o}
    (hκ : IsTriv κ tu tw) : IsTriv n (trivComp tu e') (trivComp e tw) := by
  simp only [IsTriv, IsUnitSquare, Iso.trans_hom, whiskerRightIso_hom] at *
  have h' := congrArg (· ≫ tw.hom) h
  simp only [Category.assoc, hκ] at h'
  rw [h', ← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal, leftUnitor_naturality]

/-- Two readings along the same 1-morphism are trivialised. -/
theorem core_isTriv_read {o : Q} {u w f : o ⟶ o} (a : u ≅ f) (b : w ≅ f) {e e' : f ≅ 𝟙 o}
    (h : e = e') : IsTriv (a.hom ≫ b.inv) (a ≪≫ e) (b ≪≫ e') := by
  simp [IsTriv, h]

/-- A cell between threefold composites with identities, freed of them. -/
theorem core_isTriv_split {o : Q} {H F f G g : o ⟶ o} (a : F ≅ f) (b : G ≅ g) {s : H ≅ 𝟙 o}
    {e : f ≅ 𝟙 o} {e' : g ≅ 𝟙 o} {R : 𝟙 o ≫ H ≫ 𝟙 o ≅ F ≫ 𝟙 o ≫ G}
    (h : IsTriv R.hom (trivComp (Iso.refl _) (trivComp s (Iso.refl _)))
      (trivComp (a ≪≫ e) (trivComp (Iso.refl _) (b ≪≫ e')))) :
    IsTriv ((ρ_ _).symm ≪≫ (λ_ _).symm ≪≫ R ≪≫ readComp a (readComp (Iso.refl _) b) ≪≫
      whiskerLeftIso _ (λ_ _)).hom s (trivComp e e') := by
  have hc : IsTriv (readComp a (readComp (Iso.refl (𝟙 o)) b)).hom
      (trivComp (a ≪≫ e) (trivComp (Iso.refl _) (b ≪≫ e')))
      (trivComp e (trivComp (Iso.refl _) e')) := by
    refine (congrArg Iso.hom (core_trivComp_trans a (readComp (Iso.refl (𝟙 o)) b) e
      (trivComp (Iso.refl _) e'))).trans ?_
    rw [core_trivComp_trans, Iso.refl_trans]
  exact IsTriv.rightUnitor_inv.comp (IsTriv.leftUnitor_inv.comp (h.comp (hc.comp
    (IsTriv.whiskerLeft IsTriv.leftUnitor_hom))))

/-- A square between trivialised 1-morphisms, freed of two of them. -/
theorem core_isTriv_regroup {o : Q} {g t H₁ H₂ : o ⟶ o} (a : g ≅ 𝟙 o) (b : t ≅ 𝟙 o) {s₁ : H₁ ≅ 𝟙 o}
    {s₂ : H₂ ≅ 𝟙 o} {n : g ≫ H₂ ≅ H₁ ≫ t} (h : IsTriv n.hom (trivComp a s₂) (trivComp s₁ b)) :
    IsTriv ((λ_ _).symm ≪≫ whiskerRightIso a.symm _ ≪≫ n ≪≫ whiskerLeftIso _ b ≪≫ ρ_ _).hom
      s₂ s₁ :=
  IsTriv.leftUnitor_inv.comp ((IsTriv.whiskerRight (IsTriv.of_iso_inv a)).comp (h.comp
    ((IsTriv.whiskerLeft (IsTriv.inv (η := b.symm) (IsTriv.of_iso_inv b))).comp
      IsTriv.rightUnitor_hom)))

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The monoidality cells of the unit are natural. -/
theorem unitMonoidality_natural {X Y X' Y' : LinearModuleEnd k A} (g : X ⟶ X') (g' : Y ⟶ Y') :
    let C := OppEnd.monoidal k A
    C.tensorHom (C.tensorHom (𝟙 C.tensorUnit.unit) g) g' ◁ (unitMonoidality C X' Y').hom ≫
        (pasteNat (C.tensorNat ((unitBraid C).naturality g) (idNat g'))
          (pasteNat (C.assocNat g (𝟙 C.tensorUnit.unit) g')
            (C.tensorNat (idNat g) ((unitBraid C).naturality g')))).hom =
      (pasteNat (C.assocNat (𝟙 C.tensorUnit.unit) g g')
          (pasteNat ((unitBraid C).naturality (C.tensorHom g g'))
            (C.assocNat g g' (𝟙 C.tensorUnit.unit)))).hom ≫
        (unitMonoidality C X Y).hom ▷ C.tensorHom g (C.tensorHom g' (𝟙 C.tensorUnit.unit)) := by
  intro U
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_))
  let I := U.tensorUnit.unit
  let B := unitBraid U
  have h₁ := OppEnd.cellApp_tensorNat k A (B.naturality g) (idNat g') m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₁
  have hL := isUnitSquare_tensor_left (U.tensorHom (𝟙 I) g).hom.trans
    (isUnitSquare_unitBraid_naturality k A X (g'.hom.trans.app m))
    (isUnitSquare_unitBraid k A g (Y'.1.obj m))
    (n := cellApp k A (U.tensorNat (B.naturality g) (idNat g')).hom m) h₁
  have h₃ := OppEnd.cellApp_tensorNat k A (idNat g) (B.naturality g') m
  simp only [hcompComp_hom_app, hcompHom₂_app] at h₃
  have hR := isUnitSquare_tensor_right g.hom.trans (isUnitSquare_unitBraid k A g' m)
    (n := cellApp k A (U.tensorNat (idNat g) (B.naturality g')).hom m) h₃
  have hl := hL.paste (n := cellIso k A (U.tensorNat (B.naturality g) (idNat g')) m)
    (n₂ := cellIso k A (pasteNat (U.assocNat g (𝟙 I) g')
      (U.tensorNat (idNat g) (B.naturality g'))) m)
    (IsUnitSquare.paste (n := cellIso k A (U.assocNat g (𝟙 I) g') m)
      (n₂ := cellIso k A (U.tensorNat (idNat g) (B.naturality g')) m)
      (OppEnd.cellApp_assocNat k A g (𝟙 I) g' m) hR)
  have hr := IsUnitSquare.paste (n := cellIso k A (U.assocNat (𝟙 I) g g') m)
    (OppEnd.cellApp_assocNat k A (𝟙 I) g g' m)
    (n₂ := cellIso k A (pasteNat (B.naturality (U.tensorHom g g')) (U.assocNat g g' (𝟙 I))) m)
    (IsUnitSquare.paste (n := cellIso k A (B.naturality (U.tensorHom g g')) m)
      (n₂ := cellIso k A (U.assocNat g g' (𝟙 I)) m)
      (isUnitSquare_unitBraid k A (U.tensorHom g g') m)
      (OppEnd.cellApp_assocNat k A g g' (𝟙 I) m))
  let T (X Y : LinearModuleEnd k A) := trivComp (Q := M)
    (readRight k A (B.app X) Y m ≪≫ readUnitBraid k A X (Y.1.obj m))
    (trivComp (Q := M) (readAssoc k A X I Y m)
      (readLeft k A X (B.app Y) m ≪≫ trivMap X.1.toPseudofunctor (readUnitBraid k A Y m)))
  have hM : ∀ (X Y : LinearModuleEnd k A), cellApp k A (unitMonoidality U X Y).hom m = _ :=
    fun X Y => (Iso.eq_comp_inv _).2 (isTriv_unitMonoidality k A X Y m)
  refine Eq.trans (congrArg (fun z => _ ◁ z ≫ _) (hM X' Y'))
    (Eq.trans ?_ (congrArg (fun z => _ ≫ z ▷ _) (hM X Y)).symm)
  refine IsUnitSquare.natural (Q := M) hr (hl.congr (e₁ := T X Y) (e₁' := T X' Y') ?_ ?_ ?_)
  · exact core_unitRebracket X.1.toPseudofunctor (g'.hom.trans.app m) (Y.1.mapId m)
      (g.hom.trans.app (Y'.1.obj m))
  · exact congrArg Iso.hom (congrArg₂ (fun x y => trivComp (Q := M) x (trivComp (Iso.refl _) y))
      (Iso.trans_assoc _ _ _).symm (core_trivIdRight (Q := M) _))
  · exact congrArg Iso.hom (congrArg₂ (fun x y => trivComp (Q := M) x (trivComp (Iso.refl _) y))
      (Iso.trans_assoc _ _ _).symm (core_trivIdRight (Q := M) _))

/-- The braid of the unit at a tensor product, split into its factors. -/
theorem isTriv_splitIso_unit (X Y : LinearModuleEnd k A) (m : M) :
    IsTriv (Q := M) (splitIso k A (unitMonoidality (OppEnd.monoidal k A) X Y) m).hom
      (readUnitBraid k A ((OppEnd.monoidal k A).tensorObj X Y) m)
      (trivComp (Q := M) (readUnitBraid k A X (Y.1.obj m))
        (trivMap X.1.toPseudofunctor (readUnitBraid k A Y m))) :=
  core_isTriv_split (Q := M) (readRight k A ((unitBraid (OppEnd.monoidal k A)).app X) Y m)
    (readLeft k A X ((unitBraid (OppEnd.monoidal k A)).app Y) m)
    (R := cellIso k A (unitMonoidality (OppEnd.monoidal k A) X Y) m)
    (isTriv_unitMonoidality k A X Y m)

/-- The braid of the unit at the two bracketings of a threefold tensor product. -/
theorem isTriv_regroupIso_unit (X Y Z : LinearModuleEnd k A) (m : M) :
    IsTriv (Q := M) (regroupIso k A
        (fun g => (unitBraid (OppEnd.monoidal k A)).naturality g) X Y Z m).hom
      (readUnitBraid k A ((OppEnd.monoidal k A).tensorObj X
        ((OppEnd.monoidal k A).tensorObj Y Z)) m)
      (readUnitBraid k A ((OppEnd.monoidal k A).tensorObj
        ((OppEnd.monoidal k A).tensorObj X Y) Z) m) := by
  let U := OppEnd.monoidal k A
  refine core_isTriv_regroup (Q := M)
    (readLeft k A U.tensorUnit.unit (U.assocApp X Y Z) m ≪≫ U.tensorUnit.unit.1.mapId _)
    (readRight k A (U.assocApp X Y Z) U.tensorUnit.unit m ≪≫
      readAssoc k A X Y Z (U.tensorUnit.unit.1.obj m))
    (n := cellIso k A ((unitBraid U).naturality (U.assocApp X Y Z)) m)
    (core_isTriv_of_isUnitSquare (Q := M) (isUnitSquare_unitBraid k A (U.assocApp X Y Z) m)
      (core_isTriv_read (Q := M) _ _ rfl))

/-- The monoidality cells of the unit are coherent at three objects. -/
theorem unitMonoidality_cocycle (X Y Z : LinearModuleEnd k A) :
    cocycleA (OppEnd.monoidal k A).pentagonator
        (fun g => (unitBraid (OppEnd.monoidal k A)).naturality g)
        (unitMonoidality (OppEnd.monoidal k A)) X Y Z =
      cocycleB (OppEnd.monoidal k A).pentagonator (unitMonoidality (OppEnd.monoidal k A))
        X Y Z := by
  refine (cocycle_iff k A (fun g => (unitBraid (OppEnd.monoidal k A)).naturality g)
    (unitMonoidality (OppEnd.monoidal k A)) X Y Z).2 fun m => ?_
  let K := X.1.toPseudofunctor
  let U := OppEnd.monoidal k A
  have h₁ := core_isTriv_congr (Q := M) (isTriv_splitIso_unit k A (U.tensorObj X Y) Z m) rfl
    (congrArg (trivComp _) (trivMap_comp (Q := M) (P := M) Y.1.toPseudofunctor K
      (readUnitBraid k A Z m)))
  refine IsTriv.eq (Q := M) ((isTriv_regroupIso_unit k A X Y Z m).comp (h₁.comp
    (IsTriv.whiskerRight (isTriv_splitIso_unit k A X Y (Z.1.obj m)))))
    ((isTriv_splitIso_unit k A X (U.tensorObj Y Z) m).comp ((IsTriv.whiskerLeft
      ((IsTriv.map₂ K (isTriv_splitIso_unit k A Y Z m)).comp (IsTriv.mapComp_hom K))).comp
        IsTriv.associator_inv))

/-- **The unit with its half-braiding.** -/
def unitHalfBraiding :
    TwoHalfBraiding (OppEnd.monoidal k A) (OppEnd.monoidal k A).tensorUnit.unit where
  braid := unitBraid (OppEnd.monoidal k A)
  isEquivalence X := by
    obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := Bicategory.IsEquivalence.comp
      (f := (OppEnd.monoidal k A).tensorUnit.lApp X) (g := (OppEnd.monoidal k A).rInv X)
      ⟨_, ⟨MonoidalBicategory.modIso (OppEnd.monoidal k A).tensorUnit.leftUnitor.unit X⟩,
        ⟨(OppEnd.monoidal k A).lInvHomId X⟩⟩
      ⟨_, ⟨((OppEnd.monoidal k A).rInvHomId X).symm⟩, ⟨(OppEnd.monoidal k A).rHomInvId X⟩⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c, rfl⟩
  monoidality := unitMonoidality (OppEnd.monoidal k A)
  monoidality_naturality := unitMonoidality_natural k A
  cocycle := unitMonoidality_cocycle k A

end FurtherProofs.EmergentFermions
