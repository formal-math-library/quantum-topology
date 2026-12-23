/-
1- and 2-morphisms over the endofunctors are images of those of half-braided endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LiftCells

/-!
# Images of 1-morphisms and 2-morphisms of half-braided endofunctors

Every 1-morphism between half-braided endofunctors over the endofunctors is the image of a
1-morphism of half-braided endofunctors, and 2-morphisms between such images are compatible with the
cells on one side if and only if they are so on the other.

* `FurtherProofs.EmergentFermions.liftBackHom`, `FurtherProofs.EmergentFermions.liftBackIso`,
  `FurtherProofs.EmergentFermions.liftBackIso_compatible`: 1-morphisms are images.
* `FurtherProofs.EmergentFermions.isModuleModification_of_cellCompatible`,
  `FurtherProofs.EmergentFermions.cellCompatible_of_modification`: 2-morphisms.
* `FurtherProofs.EmergentFermions.isEquivalence_sharpLifting`: an equivalence of categories.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.OppEnd (cellSquare)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Compatible

variable {P P' : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}
  {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P'}

/-- A 2-morphism is compatible with cells if and only if it lies over them at the objects. -/
theorem compatible_iff_overCell {f g : P ⟶ P'} {X : LinearModuleEnd k A} (γ : CellAt h h' f X)
    (δ : CellAt h h' g X) (η : f ⟶ g) :
    rightMap₂ η X ▷ h' X ≫ δ.hom = γ.hom ≫ h X ◁ leftMap₂ X η ↔ ∀ m : M,
      X.1.toPseudofunctor.OverCell (squareAt k A γ m) (squareAt k A δ m)
        (cellApp k A η (X.1.obj m)) (cellApp k A η m) := by
  have key (m : M) : cellApp k A (rightMap₂ η X ▷ h' X ≫ δ.hom) m =
      cellApp k A (γ.hom ≫ h X ◁ leftMap₂ X η) m ↔
      X.1.toPseudofunctor.OverCell (squareAt k A γ m) (squareAt k A δ m)
        (cellApp k A η (X.1.obj m)) (cellApp k A η m) :=
    reads_eq_iff ((Reads.whiskerRight (OppEnd.reads_rightMap₂ k A η X m)).comp
      (core_readsSquare (Q := M) _ _ (cellIso k A δ m)))
      ((core_readsSquare (Q := M) _ _ (cellIso k A γ m)).comp
        (Reads.whiskerLeft (OppEnd.reads_leftMap₂ k A η X m)))
  exact ⟨fun H m ↦ (key m).1 (congrArg (fun θ ↦ cellApp k A θ m) H),
    fun H ↦ InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m ↦
      (key m).2 (H m))⟩

end Compatible

variable {X X' : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- A module modification between images is compatible with the cells below. -/
theorem cellCompatible_of_modification {f g : X ⟶ X'} (η : sharp.map f ⟶ sharp.map g)
    (h : ModuleTwoFunctor.Transformation.IsModuleModification
      (θ := (TwoHalfBraiding.Hom.hom f).hom) (θ' := (TwoHalfBraiding.Hom.hom g).hom) η.hom.1) :
    CellCompatible (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g)
      (InducedBicategory.mkHom₂ ⟨η.hom.1, h⟩) := by
  intro G
  let η' : TwoHalfBraiding.Hom.hom f ⟶ TwoHalfBraiding.Hom.hom g :=
    InducedBicategory.mkHom₂ ⟨η.hom.1, h⟩
  refine InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m ↦ ?_)
  have h' := (isModuleModification_iff _).1 η.hom.2 G m
  rw [actionSquare_sharpMap, actionSquare_sharpMap] at h'
  exact (reads_eq_iff ((Reads.whiskerRight (OppEnd.reads_leftMap₂ k A η' G m)).comp
      (reads_sharpHomSquare g G m)) ((reads_sharpHomSquare f G m).comp
        (Reads.whiskerLeft (OppEnd.reads_rightMap₂ k A η' G m)))).2 h'

/-- Half-braided endofunctors over the endofunctors, on 1-morphisms. -/
def sharpLifting (X X' : HalfBraided (LinearModuleEnd.monoidal k A)) :
    (X ⟶ X') ⥤ TwoHalfBraiding.Hom (sharpBraiding X) (sharpBraiding X') where
  obj f := ⟨sharp.map f, sharpCell f, sharpCell_natural f, sharpCell_monoidal f⟩
  map η := ⟨sharp.map₂ η, sharpCell_map₂ η⟩
  map_id f := Subtype.ext (sharp.map₂_id f)
  map_comp η θ := Subtype.ext (sharp.map₂_comp η θ)

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- A 2-morphism between images that is compatible with the cells is a module modification. -/
theorem isModuleModification_of_cellCompatible {f g : X ⟶ X'} (η : sharp.map f ⟶ sharp.map g)
    (h : CellCompatible (sharpCell f) (sharpCell g) η) :
    ModuleTwoFunctor.Transformation.IsModuleModification
      (θ := (TwoHalfBraiding.Hom.hom f).hom) (θ' := (TwoHalfBraiding.Hom.hom g).hom) η.hom.1 := by
  refine (isModuleModification_iff_exchangeSquare (k := k) (A := A) (f := TwoHalfBraiding.Hom.hom f)
    (g := TwoHalfBraiding.Hom.hom g) _).2 fun c m ↦ ?_
  have h' : ((comm k A).obj c).1.toPseudofunctor.OverCell
      (cellSquare k (evalModule k A) (sharpCell f) ((comm k A).obj c) m)
      (cellSquare k (evalModule k A) (sharpCell g) ((comm k A).obj c) m) _ _ :=
    (compatible_iff_overCell _ _ _).1 (h ((comm k A).obj c)) m
  rw [cellSquare_sharpCell, cellSquare_sharpCell] at h'
  exact h'

variable (φ : TwoHalfBraiding.Hom (sharpBraiding X) (sharpBraiding X'))

/-- The 1-morphism of half-braided endofunctors below a 1-morphism of the centre. -/
def liftBackHom : X ⟶ X' :=
  (⟨liftBack φ, liftBackCell φ, liftBackCell_natural φ, liftBackCell_monoidal φ⟩ :
    TwoHalfBraiding.Hom X.braiding X'.braiding)

/-- The image of the 1-morphism has the same squares as the given one. -/
theorem liftBackIso_module : ModuleTwoFunctor.Transformation.IsModuleModification
    (θ := (sharp.map (liftBackHom φ)).hom) (θ' := φ.hom.hom) (𝟙 φ.hom.hom.trans) := by
  refine (isModuleModification_iff _).2 fun G m ↦ ?_
  have e : actionSquare (sharp.map (liftBackHom φ)).hom G m = actionSquare φ.hom.hom G m :=
    (actionSquare_sharpMap (liftBackHom φ) G m).trans (endSquareAt_liftBackCell φ G m)
  exact core_legsCongr (LegsComm.refl _) e (G.1.map₂_id _).symm rfl

/-- Its image is the given 1-morphism. -/
def liftBackIso : sharp.map (liftBackHom φ) ≅ φ.hom :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk (Iso.refl φ.hom.hom.trans)
    (liftBackIso_module φ))

/-- The isomorphism is compatible with the cells. -/
theorem liftBackIso_compatible (hc : (comm k A).IsBiequivalence) :
    CellCompatible (sharpCell (liftBackHom φ)) φ.cell (liftBackIso φ).hom := by
  refine cellCompatible_of_image (comm k A) (X := ⟨sharpObj X, sharpBraiding X⟩)
    (X' := ⟨sharpObj X', sharpBraiding X'⟩) hc.1 (sharpCell_natural _) φ.natural fun c ↦ ?_
  refine (compatible_iff_overCell _ _ _).2 fun m ↦ ?_
  have e : cellSquare k (evalModule k A) (sharpCell (liftBackHom φ)) ((comm k A).obj c) m =
      cellSquare k (evalModule k A) φ.cell ((comm k A).obj c) m :=
    (cellSquare_sharpCell (liftBackHom φ) _ m).trans
      ((commutesWithAction_lift φ).exchangeSquare_hom c m)
  exact overCell_of_eq (F := ((comm k A).obj c).1.toPseudofunctor) e

/-- **Half-braided endofunctors and their images have the same 1-morphisms.** -/
theorem isEquivalence_sharpLifting (hc : (comm k A).IsBiequivalence)
    (X X' : HalfBraided (LinearModuleEnd.monoidal k A)) : (sharpLifting X X').IsEquivalence where
  faithful := ⟨fun h ↦ Subtype.ext (InducedBicategory.hom₂_ext (Subtype.ext
    (congrArg (fun η ↦ η.1.hom.1) h)))⟩
  full := ⟨fun η ↦ ⟨⟨InducedBicategory.mkHom₂ ⟨η.1.hom.1,
      isModuleModification_of_cellCompatible η.1 η.2⟩,
      cellCompatible_of_modification η.1 (isModuleModification_of_cellCompatible η.1 η.2)⟩, rfl⟩⟩
  essSurj := ⟨fun φ ↦ ⟨liftBackHom φ,
    ⟨HalfBraided.isoMk (X := ⟨_, sharpBraiding X⟩) (Y := ⟨_, sharpBraiding X'⟩) (liftBackIso φ)
      (liftBackIso_compatible φ hc)⟩⟩⟩

end FurtherProofs.EmergentFermions

end
