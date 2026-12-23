import Canon.Lemmas.TopologicalTheories.Fusion.CentreCellClosure
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SingleCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.LineSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Pentagon
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Shift
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Twists
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.LineParity

/-!
# Twists of cells in the delooping of a fermion

In the delooping of a fermion, an object with a half-braiding passes every object by an invertible
object of the braided category. So a cell over an endomorphism `f` of it is the braiding up to an
endomorphism of `f`, the twist of the cell. Here the laws of cells are stated for their twists.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.cellsCommute_iff_twists`,
  `FurtherProofs.EmergentFermions.FermionDelooping.cellsPaste_iff_twists`: naturality and
  monoidality.
* `FurtherProofs.EmergentFermions.FermionDelooping.twists_idCell`,
  `FurtherProofs.EmergentFermions.FermionDelooping.twists_compCell`: cells over the identity and
  over a composite.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Cells

variable {D : Type u} [Bicategory.{w, v} D]
  {S : TensorAssociator D} {a a' : D} {h : BraidFamily S a} {h' : BraidFamily S a'}
  {n : FamilySquares S h} {n' : FamilySquares S h'} {f : a ⟶ a'} {x x' : D} (g : x ⟶ x')
  (γ : CellAt h h' f x) (γ' : CellAt h h' f x')

/-- Cells commute with a 1-morphism if its naturality squares correspond along them. -/
theorem cellsCommute_iff_pasteNat :
    CellsCommute n n' g γ γ' ↔ S.tensorHom f (𝟙 x) ◁ (n' g).hom ≫
        (pasteNat γ (S.tensorInterchange g f).symm).hom =
      (pasteNat (S.tensorInterchange f g) γ').hom ≫ (n g).hom ▷ S.tensorHom (𝟙 x') f := by
  have h₁ : (pasteNat (S.tensorInterchange f g) γ').hom ≫ (n g).hom ▷ S.tensorHom (𝟙 x') f =
      ((α_ _ _ _).inv ≫ (S.tensorInterchange f g).hom ▷ h' x' ≫ (α_ _ _ _).hom) ≫
        (S.tensorHom (𝟙 a) g ◁ γ'.hom ≫ (pasteNat (n g) (S.tensorInterchange g f)).hom) ≫
          (α_ _ _ _).hom ≫ h x ◁ (S.tensorInterchange g f).inv ≫ (α_ _ _ _).inv := by
    simp [pasteNat]
  have h₂ : S.tensorHom f (𝟙 x) ◁ (n' g).hom ≫
        (pasteNat γ (S.tensorInterchange g f).symm).hom =
      ((α_ _ _ _).inv ≫ (S.tensorInterchange f g).hom ▷ h' x' ≫ (α_ _ _ _).hom) ≫
        ((pasteNat (S.tensorInterchange f g).symm (n' g)).hom ≫ γ.hom ▷ S.tensorHom g (𝟙 a')) ≫
          (α_ _ _ _).hom ≫ h x ◁ (S.tensorInterchange g f).inv ≫ (α_ _ _ _).inv := by
    simp [pasteNat]
  rw [h₁, h₂, cancel_epi, cancel_mono, eq_comm]
  rfl

end Cells

open MonoidalCategory

section Units

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]

/-- Two objects cross two units by the unitors. -/
theorem tensorμ_unit_right (X Y : M) :
    ((𝟙 (X ⊗ Y) ⊗ₘ (λ_ (𝟙_ M)).inv) ≫ tensorμ X Y (𝟙_ M) (𝟙_ M)) ≫ ((ρ_ X).hom ⊗ₘ (ρ_ Y).hom) =
      (ρ_ (X ⊗ Y)).hom := by
  rw [tensorμ, braiding_tensorUnit_right]
  monoidal

/-- Two units cross two objects by the unitors. -/
theorem tensorμ_unit_left (X Y : M) :
    (((ρ_ (𝟙_ M)).inv ⊗ₘ 𝟙 (X ⊗ Y)) ≫ tensorμ (𝟙_ M) (𝟙_ M) X Y) ≫ ((λ_ X).hom ⊗ₘ (λ_ Y).hom) =
      (λ_ (X ⊗ Y)).hom := by
  rw [tensorμ, braiding_tensorUnit_left]
  monoidal

end Units

namespace StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {K : Type w} [Monoid K] {R : StepRelation M K} {x y : StepDelooping R}

/-- The ends of a square may be replaced by isomorphic ones. -/
theorem SquarePasses.of_iso {s : ℂ} {Z : M} {f f' : x ⟶ x} {g g' : y ⟶ y} {a : x ⟶ y}
    {u : Hom.obj f ⟶ Z} {v : Hom.obj g ⟶ Z} {n : f ≫ a ≅ a ≫ g} (h : SquarePasses s u v n)
    (i : f' ≅ f) (j : g ≅ g') : SquarePasses s (mor i.hom ≫ u) (mor j.inv ≫ v)
      (Bicategory.whiskerRightIso i a ≪≫ n ≪≫ Bicategory.whiskerLeftIso a j) :=
  Passes.of_comp h (mor i.hom) (mor j.inv)
    (show (i.hom ▷ a ≫ n.hom ≫ a ◁ j.hom) ≫ a ◁ j.inv = i.hom ▷ a ≫ n.hom by simp)

/-- The identity passes every 1-morphism as the braiding does. -/
theorem SquarePasses.idNat_symm (a : x ⟶ y) :
    SquarePasses 1 (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M)) (Bicategory.idNat a).symm := by
  change ((λ_ (Hom.obj a)).hom ≫ (ρ_ (Hom.obj a)).inv) ≫ Hom.obj a ◁ 𝟙 (𝟙_ M) =
    (1 : ℂ) • (𝟙 (𝟙_ M) ▷ Hom.obj a ≫ (β_ (𝟙_ M) (Hom.obj a)).hom)
  simp

end StepDelooping

namespace FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K}

section Lines

variable [TensorCat.IsFusion ℂ M]

/-- Two squares that pass an endomorphism up to twists correspond along an isomorphism if the twists
agree. -/
theorem squareComm_iff (hF : F.IsIsing) (hc : c.elt ≠ 1) {x y z : FermionDelooping F c} {f : x ⟶ x}
    {f₁ : y ⟶ y} {g₁ : z ⟶ z} (p : Hom.obj f₁ ≅ Hom.obj f) (q : Hom.obj g₁ ≅ Hom.obj f)
    {U U' : Hom.obj f ⟶ Hom.obj f} {s s' : ZMod 2 → ℂ} {a a' : y ⟶ z} {n : f₁ ≫ a ≅ a ≫ g₁}
    {n' : f₁ ≫ a' ≅ a' ≫ g₁}
    (h : ∀ {b} (ξ : Hom.obj f ⟶ F.line b), SquarePasses (s b) (p.hom ≫ U ≫ ξ) (q.hom ≫ ξ) n)
    (h' : ∀ {b} (ξ : Hom.obj f ⟶ F.line b), SquarePasses (s' b) (p.hom ≫ U' ≫ ξ) (q.hom ≫ ξ) n')
    (ha : ¬ Limits.IsZero (Hom.obj a')) (R : a ≅ a') :
    f₁ ◁ R.hom ≫ n'.hom = n.hom ≫ R.hom ▷ g₁ ↔
      ∀ {b} (ξ : Hom.obj f ⟶ F.line b), s b • U ≫ ξ = s' b • U' ≫ ξ := by
  refine ⟨fun hR b ξ => ?_, fun hU => ?_⟩
  · have e := Passes.smul_eq_smul ((h ξ).conj R hR) (h' ξ) ha
    refine (cancel_epi p.hom).1 ?_
    rw [Linear.comp_smul, Linear.comp_smul, e]
  · let m : f₁ ≫ a' ≅ a' ≫ g₁ := whiskerLeftIso f₁ R.symm ≪≫ n ≪≫ whiskerRightIso R g₁
    have hR : f₁ ◁ R.hom ≫ m.hom = n.hom ≫ R.hom ▷ g₁ := by simp [m]
    have hm : mor m.hom = mor n'.hom := by
      refine (cancel_mono (Hom.obj a' ◁ q.hom)).1 (whiskerLeft_ext_lines hF hc f fun {b} ξ => ?_)
      have e {t : ℂ} {V : Hom.obj f₁ ⟶ F.line b} : t • (V ▷ Hom.obj a' ≫ (β_ (F.line b) _).hom) =
          (t • V) ▷ Hom.obj a' ≫ (β_ (F.line b) _).hom := by
        rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
      have e' : s b • p.hom ≫ U ≫ ξ = s' b • p.hom ≫ U' ≫ ξ :=
        (Linear.comp_smul _ _ _ _ _ _).symm.trans
          ((congrArg (p.hom ≫ ·) (hU ξ)).trans (Linear.comp_smul _ _ _ _ _ _))
      rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      refine ((h ξ).conj R hR).trans (Eq.trans ?_ (h' ξ).symm)
      rw [e, e, e']
    rw [← hR]
    exact congrArg (f₁ ◁ R.hom ≫ ·) hm.symm

end Lines

section Pastings

variable {α : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c)))} {κ : K → K → K → ZMod 2}
  (hα : AssociatorSigns α 0 0 κ) {a : FermionDelooping F c}
  {h : BraidFamily (withAssociator α) a} {f : a ⟶ a} {y z : FermionDelooping F c}
  {U V W : Hom.obj f ⟶ Hom.obj f} {b : ZMod 2}

include hα in
/-- The pasting of the cells at two objects. -/
theorem squarePasses_left {γ : CellAt h h f y} {δ : CellAt h h f z} (hγ : Twists (mor γ.hom) U)
    (hδ : Twists (mor δ.hom) V) (ξ : Hom.obj f ⟶ F.line b) :
    SquarePasses 1 (((ρ_ (Hom.obj f)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ U ≫ V ≫ ξ)
      ((𝟙 (𝟙_ M) ⊗ₘ (λ_ (Hom.obj f)).hom) ≫ (λ_ (Hom.obj f)).hom ≫ ξ)
      (pasteNat ((withAssociator α).tensorNat γ (idNat (𝟙 z)))
        (pasteNat ((withAssociator α).assocNat (𝟙 y) f (𝟙 z))
          ((withAssociator α).tensorNat (idNat (𝟙 y)) δ))) := by
  have h₁ : SquarePasses 1 ((ρ_ (Hom.obj f)).hom ≫ U) (λ_ (Hom.obj f)).hom γ := hγ
  have h₂ : SquarePasses 1 ((ρ_ (Hom.obj f)).hom ≫ V) (λ_ (Hom.obj f)).hom δ := hδ
  have k₁ := (h₁.tensorNat α (SquarePasses.idNat (𝟙 z)) (braiding_unit_inv _)).comp
    ((ρ_ (Hom.obj f)).hom ≫ V ≫ ξ)
  have k₂ := ((SquarePasses.idNat (𝟙 y)).tensorNat α h₂ (unit_braiding_inv _)).comp
    ((λ_ (Hom.obj f)).hom ≫ ξ)
  have k₃ := hα.squarePasses_second y a z (V ≫ ξ)
  refine (k₁.pasteNat (k₃.pasteNat k₂ ?_) rfl).congr (by simp) ?_ rfl
  · change _ = (𝟙 (𝟙_ M) ⊗ₘ ((ρ_ (Hom.obj f)).hom ≫ V)) ≫ (λ_ (Hom.obj f)).hom ≫ ξ
    monoidal
  · change (((ρ_ (Hom.obj f)).hom ≫ U) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ V ≫ ξ = _
    monoidal

include hα in
/-- The pasting of the cell at a tensor product. -/
theorem squarePasses_right {ε : CellAt h h f ((withAssociator α).tensorObj y z)}
    (hε : Twists (mor ε.hom) W) (ξ : Hom.obj f ⟶ F.line b) :
    SquarePasses (sign (κ y.elt z.elt a.elt * b))
      (((ρ_ (Hom.obj f)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (Hom.obj f)).hom ≫ W ≫ ξ)
      ((𝟙 (𝟙_ M) ⊗ₘ (λ_ (Hom.obj f)).hom) ≫ (λ_ (Hom.obj f)).hom ≫ ξ)
      (pasteNat ((withAssociator α).assocNat f (𝟙 y) (𝟙 z))
        (pasteNat (Bicategory.whiskerRightIso ((withAssociator α).tensorHomIso (Iso.refl f)
            ((withAssociator α).tensorIdIso y z)) _ ≪≫ ε ≪≫
          Bicategory.whiskerLeftIso _ ((withAssociator α).tensorHomIso
            ((withAssociator α).tensorIdIso y z).symm (Iso.refl f)))
          ((withAssociator α).assocNat (𝟙 y) (𝟙 z) f))) := by
  have h₁ : SquarePasses 1 (((ρ_ (Hom.obj f)).hom ≫ W) ≫ ξ) ((λ_ (Hom.obj f)).hom ≫ ξ) ε :=
    Passes.comp hε ξ
  have k₁ := hα.squarePasses_first a y z (W ≫ ξ)
  have k₂ := hα.squarePasses_third y z a ξ
  refine (k₁.pasteNat ((h₁.of_iso _ _).pasteNat k₂ rfl) ?_).congr ?_ rfl rfl
  · exact congrArg ((𝟙 (Hom.obj f) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ ·) (Category.assoc _ _ _).symm
  · simp

/-- Cells paste when their twists do, up to the sign of the associator. -/
theorem cellsPaste_iff_twists [TensorCat.IsFusion ℂ M] (hF : F.IsIsing) (hc : c.elt ≠ 1)
    (hα : AssociatorSigns α 0 0 κ) {R : ∀ x y, MonoidalityCell (withAssociator α) h x y}
    {γ : CellAt h h f y} {δ : CellAt h h f z}
    {ε : CellAt h h f ((withAssociator α).tensorObj y z)} (hγ : Twists (mor γ.hom) U)
    (hδ : Twists (mor δ.hom) V) (hε : Twists (mor ε.hom) W)
    (hz : ¬ Limits.IsZero (Hom.obj ((withAssociator α).tensorHom (h y) (𝟙 z) ≫
      (withAssociator α).assocApp y a z ≫ (withAssociator α).tensorHom (𝟙 y) (h z)))) :
    CellsPaste R R γ δ ε ↔
      ∀ {b} (ξ : Hom.obj f ⟶ F.line b), sign (κ y.elt z.elt a.elt * b) • W ≫ ξ = (U ≫ V) ≫ ξ := by
  refine (squareComm_iff (f := f) hF hc
    (MonoidalCategory.tensorIso (ρ_ (Hom.obj f)) (Iso.refl (𝟙_ M)) ≪≫ ρ_ _)
    (MonoidalCategory.tensorIso (Iso.refl (𝟙_ M)) (λ_ (Hom.obj f)) ≪≫ λ_ _) (U := W) (U' := U ≫ V)
    (s := fun b => sign (κ y.elt z.elt a.elt * b)) (s' := fun _ => 1) (fun {b} ξ => ?_)
    (fun {b} ξ => ?_) hz (R y z)).trans ?_
  · exact (squarePasses_right hα hε ξ).congr rfl (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm
  · exact (squarePasses_left hα hγ hδ ξ).congr rfl ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm (Category.assoc _ _ _).symm
  · simp only [one_smul]

/-- Cells commute with a 1-morphism when their twists differ by the sign of its charge. -/
theorem cellsCommute_iff_twists [TensorCat.IsFusion ℂ M] (hF : F.IsIsing) (hc : c.elt ≠ 1)
    {n : FamilySquares (withAssociator α) h} {g : y ⟶ z} {γ : CellAt h h f y} {δ : CellAt h h f z}
    (hγ : Twists (mor γ.hom) U) (hδ : Twists (mor δ.hom) V) {e : ZMod 2}
    (hg : F.HasCharge e (Hom.obj g))
    (hz : ¬ Limits.IsZero (Hom.obj (h y ≫ (withAssociator α).tensorHom g (𝟙 a)))) :
    CellsCommute n n g γ δ ↔
      ∀ {b} (ξ : Hom.obj f ⟶ F.line b), V ≫ ξ = sign (e * b) • U ≫ ξ := by
  rw [cellsCommute_iff_pasteNat]
  refine (squareComm_iff (f := f) hF hc (MonoidalCategory.rightUnitor (Hom.obj f))
    (MonoidalCategory.leftUnitor (Hom.obj f)) (U := V) (U' := U)
    (s := fun _ => 1) (s' := fun b => sign (e * b)) (fun {b} ξ => ?_) (fun {b} ξ => ?_) hz
    (n g)).trans ?_
  · have h₁ : SquarePasses 1 (((ρ_ (Hom.obj f)).hom ≫ V) ≫ ξ) ((λ_ (Hom.obj f)).hom ≫ ξ) δ :=
      Passes.comp hδ ξ
    have h₂ := ((SquarePasses.idNat f).tensorNat α (SquarePasses.idNat_symm g)
      (unit_braiding_inv _)).comp (((ρ_ (Hom.obj f)).hom ≫ V) ≫ ξ)
    rw [FarTopology.Fusion.tensorInterchange_eq]
    have e : (𝟙 (Hom.obj f) ⊗ₘ 𝟙 (𝟙_ M)) ≫ ((ρ_ (Hom.obj f)).hom ≫ V) ≫ ξ =
        ((ρ_ (Hom.obj f)).hom ≫ V) ≫ ξ := by simp
    exact (h₂.pasteNat h₁ e).congr (by simp) (e.trans (Category.assoc _ _ _)) rfl
  · have h₁ : SquarePasses 1 (((ρ_ (Hom.obj f)).hom ≫ U) ≫ ξ) ((λ_ (Hom.obj f)).hom ≫ ξ) γ :=
      Passes.comp hγ ξ
    have h₂ := ((SquarePasses.idNat_symm g).tensorNat α ((SquarePasses.idNat f).comp ξ)
      (hg.braiding_inv (Iso.refl _))).comp (λ_ (F.line b)).hom
    rw [FarTopology.Fusion.tensorInterchange_symm_eq]
    have e : (𝟙 (𝟙_ M) ⊗ₘ (𝟙 (Hom.obj f) ≫ ξ)) ≫ (λ_ (F.line b)).hom =
        (λ_ (Hom.obj f)).hom ≫ ξ := by simp
    exact (h₁.pasteNat h₂ e.symm).congr (by simp) (Category.assoc _ _ _) e
  · simp only [one_smul]

end Pastings

section Composites

variable {α : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c)))} {a : FermionDelooping F c}
  {h : BraidFamily (withAssociator α) a} {f g : a ⟶ a} {x : FermionDelooping F c}

/-- The twist of a cell over a composite is the tensor product of those over the factors. -/
theorem twists_compCell {γ : CellOver (withAssociator α) h h f}
    {δ : CellOver (withAssociator α) h h g} {U : Hom.obj f ⟶ Hom.obj f} {V : Hom.obj g ⟶ Hom.obj g}
    (hγ : Twists (mor (γ x).hom) U) (hδ : Twists (mor (δ x).hom) V) :
    Twists (X := Hom.obj f ⊗ Hom.obj g) (mor (compCell γ δ x).hom) (U ⊗ₘ V) := by
  have e : (compCell γ δ x).hom ≫ h x ◁ (leftComp x f g).hom = (rightComp f g x).hom ▷ h x ≫
      (Bicategory.associator _ _ _).hom ≫ (withAssociator α).tensorHom f (𝟙 x) ◁ (δ x).hom ≫
        (Bicategory.associator _ _ _).inv ≫ (γ x).hom ▷ (withAssociator α).tensorHom (𝟙 x) g ≫
          (Bicategory.associator _ _ _).hom := by
    simp [compCell]
  have h₁ : SquarePasses _ _ _ (compCell γ δ x) := Passes.of_comp (Passes.vcomp hγ hδ) _ _ e
  refine h₁.congr (one_mul 1) ?_ (tensorμ_unit_left _ _)
  have e' : ((ρ_ (Hom.obj f)).hom ≫ U) ⊗ₘ ((ρ_ (Hom.obj g)).hom ≫ V) =
    ((ρ_ (Hom.obj f)).hom ⊗ₘ (ρ_ (Hom.obj g)).hom) ≫ (U ⊗ₘ V) := by simp
  exact (congrArg (_ ≫ ·) e').trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (tensorμ_unit_right _ _)))

/-- The cell over the identity has no twist. -/
theorem twists_idCell : Twists (X := 𝟙_ M) (mor (idCell h x).hom) (𝟙 (𝟙_ M)) := by
  have e : idCell h x = Bicategory.whiskerRightIso ((withAssociator α).tensorIdIso a x) (h x) ≪≫
      (idNat (h x)).symm ≪≫
        Bicategory.whiskerLeftIso (h x) ((withAssociator α).tensorIdIso x a).symm := by
    ext
    simp [idCell, idNat]
  rw [e]
  refine ((SquarePasses.idNat_symm (h x)).of_iso _ _).congr rfl ?_ ?_
  · change (λ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M) = (ρ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M)
    rw [MonoidalCategory.unitors_equal]
  · exact Category.comp_id (λ_ (𝟙_ M)).hom

/-- A 2-morphism is compatible with cells when it commutes with their twists. -/
theorem compatible_iff [TensorCat.IsFusion ℂ M] {γ : CellOver (withAssociator α) h h f}
    {δ : CellOver (withAssociator α) h h g} {U : Hom.obj f ⟶ Hom.obj f} {V : Hom.obj g ⟶ Hom.obj g}
    (hγ : Twists (mor (γ x).hom) U) (hδ : Twists (mor (δ x).hom) V)
    (hx : TensorCat.IsInvertible (Hom.obj (h x))) (η : f ⟶ g) :
    rightMap₂ η x ▷ h x ≫ (δ x).hom = (γ x).hom ≫ h x ◁ leftMap₂ x η ↔
      U ≫ mor η = mor η ≫ V :=
  hγ.comm_iff hδ hx (mor η)

/-- An invertible endomorphism is the twist of a cell. -/
theorem exists_cellAt {U : Hom.obj f ⟶ Hom.obj f} (hU : IsIso U) :
    ∃ γ : CellAt h h f x, Twists (mor γ.hom) U := by
  let e : (Hom.obj f ⊗ 𝟙_ M) ⊗ Hom.obj (h x) ≅ Hom.obj (h x) ⊗ (𝟙_ M ⊗ Hom.obj f) :=
    MonoidalCategory.whiskerRightIso (MonoidalCategory.rightUnitor _ ≪≫ asIso U) _ ≪≫ β_ _ _ ≪≫
      MonoidalCategory.whiskerLeftIso _ (MonoidalCategory.leftUnitor _).symm
  exact ⟨homIso e, twists_iff.2 rfl⟩

end Composites

end FermionDelooping

end FurtherProofs.EmergentFermions
