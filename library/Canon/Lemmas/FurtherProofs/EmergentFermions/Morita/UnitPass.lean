/-
The action of the unit is the identity over the endofunctors.
-/
import Canon.Lemmas.Bicategory.InverseMate
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionCommutant
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionExchangeSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseExchange

/-!
# The action of the unit over the endofunctors

The action of the unit object on a module 2-category is the identity, as a module 2-functor over
the endofunctors: the unit equivalence of the module commutes with every endofunctor through the
inverse of its unit cell.

* `FurtherProofs.EmergentFermions.unitPassComparison`: the comparison.
* `FurtherProofs.EmergentFermions.isInverseSquare_unitPass`: it is inverse to the unit cell.
* `FurtherProofs.EmergentFermions.unitPass`: the module transformation.
* `FurtherProofs.EmergentFermions.isEquivalence_unitPass`: it is an equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Removing identities from the legs of a square with inverted ends. -/
theorem core_unitPassSquare {a b p : Q} {u : a ⟶ p} {x : a ⟶ b} {v : b ⟶ p} {y : b ⟶ a}
    {η : 𝟙 a ≅ x ≫ y} {γ : u ≅ x ≫ v} {Z : (v ≫ 𝟙 p) ≫ 𝟙 p ≅ y ≫ u}
    (h : IsInverseSquare η (λ_ (𝟙 p)).symm (ρ_ u ≪≫ γ ≪≫ whiskerLeftIso x (ρ_ v).symm) Z) :
    IsInverseSquare η (λ_ (𝟙 p)).symm (ρ_ u ≪≫ γ) (whiskerRightIso (ρ_ v).symm (𝟙 p) ≪≫ Z) := by
  have h' := h.changeLeg (ρ_ v)
  have e : (ρ_ u ≪≫ γ ≪≫ whiskerLeftIso x (ρ_ v).symm) ≪≫ whiskerLeftIso x (ρ_ v) = ρ_ u ≪≫ γ := by
    ext
    simp
  rwa [e] at h'

/-- Conjugating the exchange of identities. -/
theorem core_unitorSwap {a b : Q} {g h : a ⟶ b} (e : g ≅ h) (e' : g ≅ h) (h' : e' = e) :
    whiskerRightIso e.symm (𝟙 b) ≪≫ (ρ_ g ≪≫ (λ_ g).symm) ≪≫ whiskerLeftIso (𝟙 a) e' =
      ρ_ h ≪≫ (λ_ h).symm := by
  subst h'
  ext
  simp

/-- The law at a unit, for the inverse comparisons. -/
theorem core_unitLaw {w w' g g' s s' : Q} {a : w ⟶ g} {a' : w' ⟶ g'} {t : g ⟶ g'} {t₁ : w ⟶ w'}
    {t₂ : s ⟶ s'} {x : w ⟶ s} {x' : w' ⟶ s'} {z : s ⟶ g} {z' : s' ⟶ g'} (N : t₁ ≫ a' ≅ a ≫ t)
    (κ : x ≫ t₂ ≅ t₁ ≫ x') (ν : z ≫ t ≅ t₂ ≫ z') (γ : a ≅ x ≫ z) (γ' : a' ≅ x' ≫ z')
    (h : γ.hom ▷ t ⊗≫ x ◁ ν.hom ⊗≫ κ.hom ▷ z' = N.inv ⊗≫ t₁ ◁ γ'.hom ⊗≫ 𝟙 _) :
    SquareComm N (pasteNat κ.symm ν.symm) γ.hom γ'.hom := by
  unfold SquareComm
  rw [← Iso.inv_comp_eq]
  have h' : N.inv ≫ t₁ ◁ γ'.hom ≫ (α_ _ _ _).inv = γ.hom ▷ t ≫ (α_ _ _ _).hom ≫ x ◁ ν.hom ≫
      (α_ _ _ _).inv ≫ κ.hom ▷ z' := by
    simpa [bicategoricalComp] using h.symm
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [reassoc_of% h']
  simp

/-- The exchange of identities is inverse to itself. -/
theorem core_unitorSwap_inverse {a b : Q} (g : a ⟶ b) :
    SquareComm (idNat g) (pasteNat (idNat g) (ρ_ g ≪≫ (λ_ g).symm)) (λ_ (𝟙 a)).symm.hom
      (λ_ (𝟙 b)).symm.hom := by
  simp only [SquareComm, pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

/-- The exchange of identities with a composite. -/
theorem core_exchangeSplit_id {a : Q} {g : a ⟶ a} (e : g ≅ 𝟙 a) {i : 𝟙 a ≅ 𝟙 a}
    (hi : i = Iso.refl _) :
    ((whiskerLeftIso (𝟙 a) i ≪≫ ρ_ (𝟙 a)).symm ≪≫ (λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm ≪≫
      whiskerLeftIso (𝟙 a) ((ρ_ g ≪≫ e).symm ≪≫ (ρ_ (g ≫ 𝟙 a)).symm)) ≪≫
        λ_ ((g ≫ 𝟙 a) ≫ 𝟙 a)) ≪≫ whiskerRightIso (ρ_ g) (𝟙 a) = e.symm ≪≫ (ρ_ g).symm := by
  subst hi
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, Iso.refl_inv]
  bicategory

/-- The unit cell of a composite is pasted. -/
theorem core_unitComposite {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {a : Q} {b p q : P}
    {u : a ⟶ F.obj b} {x : a ⟶ F.obj p} {u' : p ⟶ b} {z : p ⟶ q} {w : q ⟶ b}
    (γ : u ≅ x ≫ F.map u') (δ : u' ≅ z ≫ w) :
    SquareComm (ρ_ u ≪≫ γ ≪≫ whiskerLeftIso x (F.map₂Iso δ ≪≫ F.mapComp z w) ≪≫ (α_ _ _ _).symm)
      (pasteNat (ρ_ u ≪≫ γ) (F.mapSquare (ρ_ u' ≪≫ δ))) (Iso.refl (x ≫ F.map z)).hom
      ((λ_ (𝟙 (F.obj b))).symm ≪≫ whiskerLeftIso _ (F.mapId b).symm).hom := by
  have e : (F.mapSquare (ρ_ u' ≪≫ δ)).hom =
      F.map u' ◁ (F.mapId b).hom ≫ (ρ_ (F.map u')).hom ≫ F.map₂ δ.hom ≫ (F.mapComp z w).hom := by
    simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂_comp, F.map₂_right_unitor, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, e, Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ (u ◁ (F.mapId b).inv ≫ γ.hom ▷ F.map (𝟙 b)) ⊗≫ x ◁ F.map u' ◁ (F.mapId b).hom ⊗≫
          x ◁ (F.map₂ δ.hom ≫ (F.mapComp z w).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ γ.hom ⊗≫ x ◁ F.map u' ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ⊗≫
          x ◁ (F.map₂ δ.hom ≫ (F.mapComp z w).hom) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id, PrelaxFunctor.map₂Iso_hom]; bicategory

/-- The unit of two identities. -/
theorem core_unitIdentities {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) (b : P) :
    (λ_ (𝟙 (F.obj b))).symm.hom ≫
        ((λ_ (𝟙 (F.obj b))).symm ≪≫ whiskerLeftIso _ (F.mapId b).symm).hom ▷ 𝟙 _ ≫
          (𝟙 _ ≫ F.map (𝟙 b)) ◁ ((F.mapId b).symm ≪≫ (ρ_ (F.map (𝟙 b))).symm).hom =
      (pasteUnit (λ_ (𝟙 (F.obj b))).symm (F.mapUnitIso (λ_ (𝟙 b)).symm)).hom := by
  have e : (F.mapUnitIso (λ_ (𝟙 b)).symm).hom =
      (F.mapId b).inv ≫ (ρ_ (F.map (𝟙 b))).inv ≫ F.map (𝟙 b) ◁ (F.mapId b).inv := by
    simp only [Pseudofunctor.mapUnitIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      F.mapComp_id_right_hom, unitors_inv_equal, ← F.map₂_comp_assoc, Iso.inv_hom_id, F.map₂_id,
      Category.id_comp]
  simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, e]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- The identity exchanges by unitors with the image of a 1-morphism. -/
theorem exchangeNat_idFunctor (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    exchangeNat (ModuleTwoFunctor.id (evalModule k A)) G x =
      ρ_ (G.1.map x) ≪≫ (λ_ (G.1.map x)).symm :=
  core_unitorSwap (Q := M) (ρ_ (G.1.map x)) _ rfl

/-- The identity exchanges by unitors with the components of a transformation. -/
theorem exchangeSquare_idFunctor {G G' : LinearModuleEnd k A} (θ : G ⟶ G') (m : M) :
    exchangeSquare (ModuleTwoFunctor.id (evalModule k A)) θ m =
      ρ_ (θ.hom.trans.app m) ≪≫ (λ_ (θ.hom.trans.app m)).symm :=
  core_unitorSwap (Q := M)
    (dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) (θ.hom.trans.app m)) _ rfl

/-- The identity exchanges with composites by the unit constraint. -/
theorem exchangeSplit_idFunctor (G H : LinearModuleEnd k A) (m : M) :
    exchangeSplit (ModuleTwoFunctor.id (evalModule k A)) G H m =
      (G.1.mapId (H.1.obj m)).symm ≪≫ (ρ_ (G.1.map (𝟙 (H.1.obj m)))).symm :=
  core_exchangeSplit_id (Q := M) (G.1.mapId (H.1.obj m)) rfl

variable (k) in
/-- The unit equivalence of the module commutes with the exchange. -/
def unitPassComparison (F : LinearModuleEnd k A) (m : M) :
    (actPassFunctor k A MC.tensorUnit.unit).χApp F m ≫
        A.unit.hom.app ((evalModule k A).actObj F m) ≅
      (evalModule k A).actHom (𝟙 F) (A.unit.hom.app m) ≫
        (ModuleTwoFunctor.id (evalModule k A)).χApp F m :=
  (inverseSquare (F.1.isEquivalence_χApp MC.tensorUnit.unit m)
    (backUnit F MC.tensorUnit.unit m) (λ_ (𝟙 (F.1.obj m))).symm
    (ρ_ _ ≪≫ F.1.γ m ≪≫ whiskerLeftIso _ (ρ_ _).symm)).symm

/-- Its square is inverse to the unit cell of the endofunctor. -/
theorem isInverseSquare_unitPass (F : LinearModuleEnd k A) (m : M) :
    IsInverseSquare (backUnit F MC.tensorUnit.unit m) (λ_ (𝟙 (F.1.obj m))).symm
      (ρ_ _ ≪≫ F.1.γ m) (comparisonSquare (P := actPassFunctor k A MC.tensorUnit.unit)
        (Q := ModuleTwoFunctor.id (evalModule k A)) (t := A.unit.hom) (unitPassComparison k) F m) :=
  core_unitPassSquare (Q := M)
    (isInverseSquare_inverseSquare (F.1.isEquivalence_χApp MC.tensorUnit.unit m) _ _ _)

variable (k A)

/-- The comparisons are natural. -/
theorem unitPassComparison_natural : ComparisonNatural
    (F := actPassFunctor k A MC.tensorUnit.unit) (G := ModuleTwoFunctor.id (evalModule k A))
    (t := A.unit.hom) (unitPassComparison k) := by
  refine (comparisonNatural_iff (P := actPassFunctor k A MC.tensorUnit.unit)
    (Q := ModuleTwoFunctor.id (evalModule k A)) (t := A.unit.hom) (unitPassComparison k)).2
      ⟨fun G m m' x => ?_, fun {G G'} θ m => ?_⟩
  · rw [exchangeNat_idFunctor]
    refine IsInverseSquare.cube (B := M) (G.1.isEquivalence_χApp _ m) (isInverseSquare_unitPass G m)
      (isInverseSquare_unitPass G m') (isInverseSquare_backSquare G (𝟙 _) x) (Nx' := idNat _)
      (core_unitorSwap_inverse (Q := M) (G.1.map x))
      ((SquareComm.rightUnitor_hom (C := M) (A.unitNat (G.1.map x))).comp ?_)
    exact G.1.γ_naturality x
  · rw [exchangeSquare_idFunctor]
    exact IsInverseSquare.cube (B := M) (G.1.isEquivalence_χApp _ m) (isInverseSquare_unitPass G m)
      (isInverseSquare_unitPass G' m) (isInverseSquare_exchangeSquare θ _ m) (Nx' := idNat _)
      (core_unitorSwap_inverse (Q := M) (θ.hom.trans.app m))
      ((SquareComm.rightUnitor_hom (C := M) (A.unitNat (θ.hom.trans.app m))).comp
        (core_unitLaw (Q := M) _ _ _ _ _ (θ.hom.unit_axiom m)))

/-- The comparisons are associative. -/
theorem unitPassComparison_assoc : ComparisonAssoc
    (F := actPassFunctor k A MC.tensorUnit.unit) (G := ModuleTwoFunctor.id (evalModule k A))
    (t := A.unit.hom) (unitPassComparison k) := by
  refine (comparisonAssoc_iff (P := actPassFunctor k A MC.tensorUnit.unit)
    (Q := ModuleTwoFunctor.id (evalModule k A)) (t := A.unit.hom) (unitPassComparison k)).2
      fun G H m => ?_
  rw [exchangeSplit_idFunctor]
  exact core_changeEnds (Q := M) (isInverseSquare_unitPass ((OppEnd.monoidal k A).tensorObj G H) m)
    ((isInverseSquare_unitPass G (H.1.obj m)).paste
      ((isInverseSquare_unitPass H m).map G.1.toPseudofunctor))
    (((OppEnd.monoidal k A).tensorObj G H).1.isEquivalence_χApp _ m) (Iso.refl _) _ _ _
    ((congrArg (_ ≫ ·) ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))).trans
      (backUnit_exchangeSplit G H m _))
    (core_unitIdentities (Q := M) G.1.toPseudofunctor (H.1.obj m))
    (core_unitComposite (Q := M) G.1.toPseudofunctor (G.1.γ (H.1.obj m)) (H.1.γ m))

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- **The action of the unit is the identity over the endofunctors.** -/
def unitPass : (comm k A).obj MC.tensorUnit.unit ⟶
    (OppEnd.monoidal k (evalModule k A)).tensorUnit.unit :=
  InducedBicategory.mkHom (transformationOfComparison
    (F := actPassFunctor k A MC.tensorUnit.unit) (G := ModuleTwoFunctor.id (evalModule k A))
    A.unit.hom (unitPassComparison k) (unitPassComparison_natural k A)
    (unitPassComparison_assoc k A))

/-- The identification of the action of the unit with the identity is an equivalence. -/
theorem isEquivalence_unitPass : Bicategory.IsEquivalence (unitPass k A) :=
  LinearModuleEnd.isEquivalence_of_app (unitPass k A) fun m =>
    ⟨A.unit.inv.app m, ⟨Reduction.modAppIso A.unit.unit m⟩, ⟨Reduction.modAppIso A.unit.counit m⟩⟩

end FurtherProofs.EmergentFermions

end
