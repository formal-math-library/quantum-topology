/-
The braid of the unit of a monoidal bicategory, read for module endofunctors.
-/
import Canon.HigherFusion.FusionTwo.DrinfeldCentre.Unit
import Canon.Lemmas.Bicategory.Monoidal.DualPairAdjoints
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.CellSquare
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Pentagon

/-!
# The braid of the unit

The unit of a monoidal bicategory passes an object through the left unitor and the inverse right
unitor (`HigherFusion.unitBraid`), and its monoidality cells are pasted from the three comparisons
of the unitors with the associator. For the endofunctors of a module 2-category the unitors have
identity components, so the braid and its cells are trivialised at every object.

* `FurtherProofs.EmergentFermions.isUnitSquare_unitBraid`: the naturality of the braid.
* `FurtherProofs.EmergentFermions.isTriv_unitMonoidality`: the monoidality cells.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section General

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (MC : MonoidalBicategory C)

/-- Tensoring with `Y` on the right has the unit constraint of the tensor product. -/
theorem tensorRightBy_mapId_hom (X Y : C) :
    ((tensorRightBy MC.toTensorAssociator Y).mapId X).hom = (MC.tensorIdIso X Y).hom := by
  change MC.tensor.map₂ (𝟙 (𝟙 (X, Y))) ≫ _ = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- Tensoring with `X` on the left has the unit constraint of the tensor product. -/
theorem tensorLeftBy_mapId_hom (X Y : C) :
    ((tensorLeftBy MC.toTensorAssociator X).mapId Y).hom = (MC.tensorIdIso X Y).hom := by
  change MC.tensor.map₂ (𝟙 (𝟙 (X, Y))) ≫ _ = _
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

end General

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Every square of trivialised 1-morphisms is a unit square. -/
theorem core_isUnitSquare_mk {a b : Q} {u w : a ⟶ b} {t : a ⟶ a} {t' : b ⟶ b}
    (n : u ≫ t' ⟶ t ≫ w) (e : t ≅ 𝟙 a) (e' : t' ≅ 𝟙 b) :
    IsUnitSquare n ((ρ_ u).inv ≫ u ◁ e'.inv ≫ n ≫ e.hom ▷ w ≫ (λ_ w).hom) e e' := by
  simp [IsUnitSquare]

/-- The 2-morphism along which a square is a unit square. -/
theorem core_isUnitSquare_unique {a b : Q} {u w : a ⟶ b} {t : a ⟶ a} {t' : b ⟶ b}
    {n : u ≫ t' ⟶ t ≫ w} {κ κ' : u ⟶ w} {e : t ≅ 𝟙 a} {e' : t' ≅ 𝟙 b}
    (h : IsUnitSquare n κ e e') (h' : IsUnitSquare n κ' e e') : κ = κ' := by
  refine (cancel_epi (whiskerLeftIso u e' ≪≫ ρ_ u).hom).1 ?_
  simpa only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] using h.symm.trans h'

/-- A square that a unit square turns into an identity square is a unit square along the
inverse. -/
theorem core_isUnitSquare_section {a b : Q} {u v : a ⟶ b} {t : a ⟶ a} {t' : b ⟶ b}
    (n : u ≫ t' ≅ t ≫ v) {n₂ : v ≫ 𝟙 b ≅ 𝟙 a ≫ u} (κ : v ≅ u)
    (h₂ : IsUnitSquare n₂.hom κ.hom (Iso.refl _) (Iso.refl _)) (ε : t ≫ 𝟙 a ≅ 𝟙 a)
    (ε' : t' ≫ 𝟙 b ≅ 𝟙 b)
    (H : u ◁ ε'.hom ≫ (idNat u).hom = (pasteNat n n₂).hom ≫ ε.hom ▷ u) :
    IsUnitSquare n.hom κ.inv ((ρ_ t).symm ≪≫ ε) ((ρ_ t').symm ≪≫ ε') := by
  have h := core_isUnitSquare_mk n.hom ((ρ_ t).symm ≪≫ ε) ((ρ_ t').symm ≪≫ ε')
  have hp := h.paste h₂
  have hid : IsUnitSquare (pasteNat n n₂).hom (𝟙 u)
      (whiskerRightIso ((ρ_ t).symm ≪≫ ε) (𝟙 a) ≪≫ λ_ _ ≪≫ Iso.refl _)
      (whiskerRightIso ((ρ_ t').symm ≪≫ ε') (𝟙 b) ≪≫ λ_ _ ≪≫ Iso.refl _) := by
    have hE : ∀ {c : Q} {s : c ⟶ c} (η : s ≫ 𝟙 c ≅ 𝟙 c),
        (whiskerRightIso ((ρ_ s).symm ≪≫ η) (𝟙 c) ≪≫ λ_ _ ≪≫ Iso.refl _).hom = η.hom := by
      intro c s η
      simp [unitors_equal]
    unfold IsUnitSquare
    rw [hE, hE, ← Category.assoc, ← H]
    simp [idNat]
  have hκ := core_isUnitSquare_unique hp hid
  refine h.of_eq rfl ?_
  rw [← Iso.comp_hom_eq_id]
  exact hκ

/-- The two trivialisations of a composite with an identity. -/
theorem core_readUnitRight {o : Q} {f : o ⟶ o} (e : f ≅ 𝟙 o) :
    ((ρ_ f).hom ≫ e.hom) ≫ 𝟙 _ = (whiskerRightIso e (𝟙 o) ≪≫ λ_ (𝟙 o)).hom ≫ 𝟙 (𝟙 o) := by
  simp [unitors_equal]

/-- A unit whose counit defines the trivialisation respects it. -/
theorem core_isTriv_unitOfTriangle {o : Q} {i : o ⟶ o} {η : 𝟙 o ⟶ 𝟙 o ≫ i} (ε : i ≫ 𝟙 o ≅ 𝟙 o)
    (h : leftZigzag η ε.hom = (λ_ (𝟙 o)).hom ≫ (ρ_ (𝟙 o)).inv) :
    IsTriv η (Iso.refl (𝟙 o)) (trivComp (Iso.refl (𝟙 o)) ((ρ_ i).symm ≪≫ ε)) := by
  simp only [IsTriv, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight,
    Category.id_comp, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ leftZigzag η ε.hom ⊗≫ 𝟙 _ := by
      simp only [leftZigzag]
      bicategory
    _ = _ := by rw [h]; bicategory

/-- A counit respects the trivialisation that it defines. -/
theorem core_isTriv_counitOfDef {o : Q} {i : o ⟶ o} (ε : i ≫ 𝟙 o ≅ 𝟙 o) :
    IsTriv ε.hom (trivComp ((ρ_ i).symm ≪≫ ε) (Iso.refl (𝟙 o))) (Iso.refl (𝟙 o)) := by
  simp [IsTriv, unitors_equal]

/-- The image of a trivialised unit is trivialised. -/
theorem core_isTriv_mapUnit {P : Type u₁} [Bicategory.{w₁, v₁} P] (K : P ⥤ᵖ Q) {p : P}
    {f g : p ⟶ p} {ef : f ≅ 𝟙 p} {eg : g ≅ 𝟙 p} {η : 𝟙 p ⟶ f ≫ g}
    (h : IsTriv η (Iso.refl (𝟙 p)) (trivComp ef eg)) :
    IsTriv ((K.mapId p).inv ≫ K.map₂ η ≫ (K.mapComp f g).hom) (Iso.refl (𝟙 (K.obj p)))
      (trivComp (trivMap K ef) (trivMap K eg)) :=
  (IsTriv.mapId_hom K).inv.comp ((IsTriv.map₂ K h).comp (IsTriv.mapComp_hom K))

/-- A 2-morphism is trivialised when what it reads as is. -/
theorem core_isTriv_of_reads {o : Q} {f g f' g' : o ⟶ o} {η : f ⟶ g} {ef : f ≅ f'} {eg : g ≅ g'}
    {η' : f' ⟶ g'} (h : Reads η ef eg η') {e : f' ≅ 𝟙 o} {e' : g' ≅ 𝟙 o} (h' : IsTriv η' e e') :
    IsTriv η (ef ≪≫ e) (eg ≪≫ e') := by
  simp only [IsTriv, Reads, Iso.trans_hom] at *
  rw [reassoc_of% h, h']

/-- The trivialisation of a read composite. -/
theorem core_trivComp_trans {o : Q} {f f' g g' : o ⟶ o} (a : f ≅ f') (b : g ≅ g') (e : f' ≅ 𝟙 o)
    (e' : g' ≅ 𝟙 o) : readComp a b ≪≫ trivComp e e' = trivComp (a ≪≫ e) (b ≪≫ e') := by
  ext
  simp [readComp, whisker_exchange_assoc]

/-- The comparison respects trivialisations of the factors. -/
theorem core_isTriv_unitPaste {o : Q} {l₁ a₁ l i r a₂ r₂ i₂ i₁ r₁ a₃ l₂ h₁ h₂ : o ⟶ o}
    {eL : l₁ ≅ a₁ ≫ l} {eR : r ≅ a₂ ≫ r₂} {eM : r₁ ≅ a₃ ≫ l₂} {ε : i ≫ r ≅ 𝟙 o}
    {u₂ : 𝟙 o ≅ r₂ ≫ i₂} {u₁ : 𝟙 o ≅ i₁ ≫ r₁} {s₁ : h₁ ≅ l₁ ≫ i₁} {s₂ : h₂ ≅ l₂ ≫ i₂}
    {tl₁ : l₁ ≅ 𝟙 o} {ta₁ : a₁ ≅ 𝟙 o} {tl : l ≅ 𝟙 o} {ti : i ≅ 𝟙 o} {tr : r ≅ 𝟙 o}
    {ta₂ : a₂ ≅ 𝟙 o} {tr₂ : r₂ ≅ 𝟙 o} {ti₂ : i₂ ≅ 𝟙 o} {ti₁ : i₁ ≅ 𝟙 o} {tr₁ : r₁ ≅ 𝟙 o}
    {ta₃ : a₃ ≅ 𝟙 o} {tl₂ : l₂ ≅ 𝟙 o} {th₁ : h₁ ≅ 𝟙 o} {th₂ : h₂ ≅ 𝟙 o}
    (hL : IsTriv eL.hom tl₁ (trivComp ta₁ tl)) (hR : IsTriv eR.hom tr (trivComp ta₂ tr₂))
    (hM : IsTriv eM.hom tr₁ (trivComp ta₃ tl₂)) (hε : IsTriv ε.hom (trivComp ti tr) (Iso.refl _))
    (hu₂ : IsTriv u₂.hom (Iso.refl _) (trivComp tr₂ ti₂))
    (hu₁ : IsTriv u₁.hom (Iso.refl _) (trivComp ti₁ tr₁))
    (hs₁ : IsTriv s₁.hom th₁ (trivComp tl₁ ti₁)) (hs₂ : IsTriv s₂.hom th₂ (trivComp tl₂ ti₂)) :
    IsTriv (unitPaste eL eR eM ε u₂ u₁ s₁ s₂).hom (trivComp ta₁ (trivComp (trivComp tl ti) ta₂))
      (trivComp th₁ (trivComp ta₃ th₂)) := by
  simp only [unitPaste, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    Category.id_comp, Category.comp_id]
  repeat' first
    | exact hL.inv
    | exact hR.inv
    | exact hM
    | exact hε
    | exact hu₁
    | exact hu₂
    | exact hs₁.inv
    | exact hs₂.inv
    | with_reducible apply IsTriv.whiskerLeft
    | with_reducible apply IsTriv.whiskerRight
    | with_reducible apply IsTriv.comp
    | exact IsTriv.associator_hom
    | exact IsTriv.associator_inv
    | exact IsTriv.leftUnitor_hom
    | exact IsTriv.rightUnitor_hom
    | exact IsTriv.leftUnitor_inv
    | exact IsTriv.rightUnitor_inv
    | exact IsTriv.id

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- A unit of `f` and `g` tensored with an identity on the right. -/
theorem reads_mapUnitIso_right {X X' : LinearModuleEnd k A} {f : X ⟶ X'} {g : X' ⟶ X}
    (e : 𝟙 X ≅ f ≫ g) (Y : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A
        ((tensorRightBy (OppEnd.monoidal k A).toTensorAssociator Y).mapUnitIso e).hom m)
      (Iso.refl (𝟙 (X.1.obj (Y.1.obj m)))) (readComp (readRight k A f Y m) (readRight k A g Y m))
      (cellApp k A e.hom (Y.1.obj m)) := by
  have h₀ : Reads (cellIso k A
      ((tensorRightBy (OppEnd.monoidal k A).toTensorAssociator Y).mapId X) m).hom
      (readRight k A (𝟙 X) Y m) (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)).hom := by
    have e := (congrArg (fun η => cellApp k A η m) (tensorRightBy_mapId_hom (OppEnd.monoidal k A)
      X Y)).trans (cellApp_tensorIdIso k A X Y m)
    refine (congrArg (· ≫ _) e).trans ?_
    exact core_readUnitRight (Q := M) (X.1.mapId (Y.1.obj m))
  have h := (Reads.inv h₀).comp ((reads_rightMap₂ k A e.hom Y m).comp
    (reads_rightComp k A f g Y m))
  refine h.of_eq rfl ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A unit of `f` and `g` tensored with an identity on the left. -/
theorem reads_mapUnitIso_left {Y Y' : LinearModuleEnd k A} {f : Y ⟶ Y'} {g : Y' ⟶ Y}
    (e : 𝟙 Y ≅ f ≫ g) (X : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A
        ((tensorLeftBy (OppEnd.monoidal k A).toTensorAssociator X).mapUnitIso e).hom m)
      (Iso.refl (𝟙 (X.1.obj (Y.1.obj m)))) (readComp (readLeft k A X f m) (readLeft k A X g m))
      ((X.1.mapId _).inv ≫ X.1.map₂ (cellApp k A e.hom m) ≫ (X.1.mapComp _ _).hom) := by
  have h₀ : Reads (cellIso k A
      ((tensorLeftBy (OppEnd.monoidal k A).toTensorAssociator X).mapId Y) m).hom
      (readLeft k A X (𝟙 Y) m) (Iso.refl (𝟙 _)) (X.1.mapId _).hom := by
    have e := (congrArg (fun η => cellApp k A η m) (tensorLeftBy_mapId_hom (OppEnd.monoidal k A)
      X Y)).trans (cellApp_tensorIdIso k A X Y m)
    exact (congrArg (· ≫ _) e).trans (Category.comp_id _)
  exact (Reads.inv h₀).comp ((reads_leftMap₂ k A e.hom X m).comp
    (reads_leftComp k A X f g m))

/-- The inverse right unitor has identities as components. -/
def readUnitInv (X : LinearModuleEnd k A) (m : M) :
    ((OppEnd.monoidal k A).rInv X).hom.trans.app m ≅ 𝟙 (X.1.obj m) :=
  (ρ_ _).symm ≪≫ cellIso k A ((OppEnd.monoidal k A).rInvHomId X) m

/-- The naturality of the inverse right unitor. -/
theorem isUnitSquare_unitInv {X Y : LinearModuleEnd k A} (θ : X ⟶ Y) (m : M) :
    IsUnitSquare (cellApp k A ((OppEnd.monoidal k A).tensorUnit.rightUnitor.inv.naturality θ).hom m)
      (readRight k A θ (OppEnd.monoidal k A).tensorUnit.unit m).inv (readUnitInv k A X m)
      (readUnitInv k A Y m) := by
  refine core_isUnitSquare_section (Q := M)
    (cellIso k A ((OppEnd.monoidal k A).tensorUnit.rightUnitor.inv.naturality θ) m)
    (n₂ := cellIso k A ((OppEnd.monoidal k A).tensorUnit.rNat θ) m)
    (readRight k A θ (OppEnd.monoidal k A).tensorUnit.unit m) (cellApp_rNat k A θ m)
    (cellIso k A ((OppEnd.monoidal k A).rInvHomId X) m)
    (cellIso k A ((OppEnd.monoidal k A).rInvHomId Y) m) ?_
  have h := (OppEnd.monoidal k A).tensorUnit.rightUnitor.counit.hom.as.naturality θ
  rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat'] at h
  exact congrArg (fun η => cellApp k A η m) h

/-- The components of the inverse right unitor are natural. -/
theorem isUnitSquare_unitInv_naturality (X : LinearModuleEnd k A) {m m' : M} (f : m ⟶ m') :
    IsUnitSquare (((OppEnd.monoidal k A).rInv X).hom.trans.naturality f).hom (𝟙 (X.1.map f))
      (readUnitInv k A X m) (readUnitInv k A X m') := by
  refine core_isUnitSquare_section (Q := M) (u := X.1.map f)
    (((OppEnd.monoidal k A).rInv X).hom.trans.naturality f)
    (n₂ := ((OppEnd.monoidal k A).tensorUnit.rApp X).hom.trans.naturality f)
    (Iso.refl _) ?_
    (cellIso k A ((OppEnd.monoidal k A).rInvHomId X) m)
    (cellIso k A ((OppEnd.monoidal k A).rInvHomId X) m') ?_
  · exact IsUnitSquare.refl (Q := M) (X.1.map f)
  have h := ((OppEnd.monoidal k A).rInvHomId X).hom.hom.1.as.naturality f
  have h₁ := congrArg Iso.hom (naturality_comp_eq_pasteNat ((OppEnd.monoidal k A).rInv X).hom.trans
    ((OppEnd.monoidal k A).tensorUnit.rApp X).hom.trans f)
  have h₂ := congrArg Iso.hom (naturality_id_eq_idNat' X.1.toPseudofunctor f)
  exact (congrArg (_ ≫ ·) h₂.symm).trans (h.trans (congrArg (· ≫ _) h₁))

/-- The braid of the unit has identities as components. -/
def readUnitBraid (X : LinearModuleEnd k A) (m : M) :
    ((unitBraid (OppEnd.monoidal k A)).app X).hom.trans.app m ≅ 𝟙 (X.1.obj m) :=
  trivComp (Q := M) (Iso.refl (𝟙 (X.1.obj m))) (readUnitInv k A X m)

/-- The naturality of the braid of the unit. -/
theorem isUnitSquare_unitBraid {X Y : LinearModuleEnd k A} (θ : X ⟶ Y) (m : M) :
    IsUnitSquare (cellApp k A ((unitBraid (OppEnd.monoidal k A)).naturality θ).hom m)
      ((ρ_ (θ.hom.trans.app m)).hom ≫
        (readRight k A θ (OppEnd.monoidal k A).tensorUnit.unit m).inv)
      (readUnitBraid k A X m) (readUnitBraid k A Y m) := by
  have h := IsUnitSquare.paste (Q := M)
    (n := cellIso k A ((OppEnd.monoidal k A).tensorUnit.lNat θ) m)
    (n₂ := cellIso k A ((OppEnd.monoidal k A).tensorUnit.rightUnitor.inv.naturality θ) m)
    (cellApp_lNat k A θ m) (isUnitSquare_unitInv k A θ m)
  refine h.of_eq ?_ rfl
  exact congrArg (fun η => cellApp k A (Iso.hom η) m)
    (naturality_comp_eq_pasteNat (OppEnd.monoidal k A).tensorUnit.leftUnitor.hom
      (OppEnd.monoidal k A).tensorUnit.rightUnitor.inv θ)

/-- The components of the braid of the unit are natural. -/
theorem isUnitSquare_unitBraid_naturality (X : LinearModuleEnd k A) {m m' : M} (f : m ⟶ m') :
    IsUnitSquare (((unitBraid (OppEnd.monoidal k A)).app X).hom.trans.naturality f).hom
      (𝟙 (X.1.map f)) (readUnitBraid k A X m) (readUnitBraid k A X m') := by
  have h := IsUnitSquare.paste (Q := M) (IsUnitSquare.refl (Q := M) (X.1.map f))
    (n := ((OppEnd.monoidal k A).tensorUnit.lApp X).hom.trans.naturality f)
    (n₂ := ((OppEnd.monoidal k A).rInv X).hom.trans.naturality f)
    (isUnitSquare_unitInv_naturality k A X f)
  refine h.of_eq ?_ (Category.id_comp _)
  exact congrArg Iso.hom (naturality_comp_eq_pasteNat
    ((OppEnd.monoidal k A).tensorUnit.lApp X).hom.trans ((OppEnd.monoidal k A).rInv X).hom.trans f)

/-- The right unitor followed by its inverse is trivialised. -/
theorem isTriv_rHomInvId (X : LinearModuleEnd k A) (m : M) :
    IsTriv (Q := M) (cellApp k A ((OppEnd.monoidal k A).rHomInvId X).inv m)
      (Iso.refl (𝟙 (X.1.obj m)))
      (trivComp (Q := M) (Iso.refl (𝟙 (X.1.obj m))) (readUnitInv k A X m)) := by
  exact core_isTriv_unitOfTriangle (Q := M) (cellIso k A ((OppEnd.monoidal k A).rInvHomId X) m)
    (congrArg (fun η => cellApp k A η m)
      (MonoidalBicategory.rAdjunction (M := OppEnd.monoidal k A) X).left_triangle)

/-- The inverse right unitor followed by the right unitor is trivialised. -/
theorem isTriv_rInvHomId (X : LinearModuleEnd k A) (m : M) :
    IsTriv (Q := M) (cellApp k A ((OppEnd.monoidal k A).rInvHomId X).hom m)
      (trivComp (Q := M) (readUnitInv k A X m) (Iso.refl (𝟙 (X.1.obj m))))
      (Iso.refl (𝟙 (X.1.obj m))) :=
  core_isTriv_counitOfDef (Q := M) (cellIso k A ((OppEnd.monoidal k A).rInvHomId X) m)

/-- The monoidality cells of the unit are trivialised. -/
theorem isTriv_unitMonoidality (X Y : LinearModuleEnd k A) (m : M) :
    IsTriv (Q := M) (cellApp k A (unitMonoidality (OppEnd.monoidal k A) X Y).hom m)
      (trivComp (Q := M) (readAssoc k A (OppEnd.monoidal k A).tensorUnit.unit X Y m)
        (trivComp (Q := M) (readUnitBraid k A ((OppEnd.monoidal k A).tensorObj X Y) m)
          (readAssoc k A X Y (OppEnd.monoidal k A).tensorUnit.unit m)))
      (trivComp (Q := M) (readRight k A ((unitBraid (OppEnd.monoidal k A)).app X) Y m ≪≫
          readUnitBraid k A X (Y.1.obj m))
        (trivComp (Q := M) (readAssoc k A X (OppEnd.monoidal k A).tensorUnit.unit Y m)
          (readLeft k A X ((unitBraid (OppEnd.monoidal k A)).app Y) m ≪≫
            trivMap X.1.toPseudofunctor (readUnitBraid k A Y m)))) := by
  let U := OppEnd.monoidal k A
  let o := X.1.obj (Y.1.obj m)
  let K := X.1.toPseudofunctor
  refine core_isTriv_unitPaste (Q := M) (o := o)
    (tl₁ := readRight k A (U.tensorUnit.lApp X) Y m ≪≫ Iso.refl (𝟙 o)) (ta₁ := Iso.refl (𝟙 o))
    (tl := Iso.refl (𝟙 o)) (ti := readUnitInv k A (U.tensorObj X Y) m) (tr := Iso.refl (𝟙 o))
    (ta₂ := Iso.refl (𝟙 o))
    (tr₂ := readLeft k A X (U.tensorUnit.rApp Y) m ≪≫ trivMap K (Iso.refl (𝟙 _)))
    (ti₂ := readLeft k A X (U.rInv Y) m ≪≫ trivMap K (readUnitInv k A Y m))
    (ti₁ := readRight k A (U.rInv X) Y m ≪≫ readUnitInv k A X (Y.1.obj m))
    (tr₁ := readRight k A (U.tensorUnit.rApp X) Y m ≪≫ Iso.refl (𝟙 o)) (ta₃ := Iso.refl (𝟙 o))
    (tl₂ := readLeft k A X (U.tensorUnit.lApp Y) m ≪≫ trivMap K (Iso.refl (𝟙 _)))
    (eL := cellIso k A (U.twoUnitors.lambda X Y) m) (eR := cellIso k A (U.twoUnitors.rho X Y) m)
    (eM := cellIso k A (U.twoUnitors.mu X Y) m)
    (ε := cellIso k A (U.rInvHomId (U.tensorObj X Y)) m)
    (u₂ := cellIso k A
      ((tensorLeftBy U.toTensorAssociator X).mapUnitIso (U.rHomInvId Y).symm) m)
    (u₁ := cellIso k A
      ((tensorRightBy U.toTensorAssociator Y).mapUnitIso (U.rInvHomId X).symm) m)
    (s₁ := cellIso k A (rightComp (S := U.toTensorAssociator) (U.tensorUnit.lApp X) (U.rInv X) Y) m)
    (s₂ := cellIso k A (leftComp (S := U.toTensorAssociator) X (U.tensorUnit.lApp Y) (U.rInv Y)) m)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_eq (Q := M)
      (twoUnitors_lambda_cellApp k A X Y m)) (Iso.ext (core_trivFirst (Q := M)
        (PrelaxFunctor.map₂_id _ _) ((U.tensorObj U.tensorUnit.unit X).1.mapId (Y.1.obj m))
          (Iso.refl _))).symm rfl
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_eq (Q := M)
      (twoUnitors_rho_cellApp k A X Y m)) rfl (congrArg (trivComp (Iso.refl _))
        (Iso.ext (core_trivSecond (Q := M) rfl)).symm)
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_eq (Q := M)
      (twoUnitors_mu_cellApp k A X Y m)) (Iso.ext (core_trivFirst (Q := M)
        (PrelaxFunctor.map₂_id _ _) ((U.tensorObj X U.tensorUnit.unit).1.mapId (Y.1.obj m))
          (Iso.refl _))).symm (congrArg (trivComp (Iso.refl _))
        (Iso.ext (core_trivSecond (Q := M) rfl)).symm)
  · exact isTriv_rInvHomId k A (U.tensorObj X Y) m
  · refine core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_mapUnitIso_left k A (U.rHomInvId Y).symm X m) (e := Iso.refl _) ?_) (Iso.refl_trans _)
      (core_trivComp_trans (Q := M) _ _ _ _)
    exact core_isTriv_mapUnit K (isTriv_rHomInvId k A Y m)
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_mapUnitIso_right k A (U.rInvHomId X).symm Y m) (e := Iso.refl _)
        (IsTriv.inv (η := cellIso k A (U.rInvHomId X) (Y.1.obj m))
          (isTriv_rInvHomId k A X (Y.1.obj m)))) (Iso.refl_trans _)
      (core_trivComp_trans (Q := M) _ _ _ _)
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_rightComp k A (U.tensorUnit.lApp X) (U.rInv X) Y m) (IsTriv.id (Q := M))) rfl
      (core_trivComp_trans (Q := M) _ _ _ _)
  · exact core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
      (reads_leftComp k A X (U.tensorUnit.lApp Y) (U.rInv Y) m)
        (IsTriv.mapComp_hom (Q := M) (P := M) K)) rfl (core_trivComp_trans (Q := M) _ _ _ _)

end FurtherProofs.EmergentFermions
