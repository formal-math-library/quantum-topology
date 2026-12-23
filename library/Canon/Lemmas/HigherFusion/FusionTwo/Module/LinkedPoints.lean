import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.OrdDeloop

/-!
# Actions on two linked points

The natural numbers with their order and sum, with integers as 2-cells, are a monoidal 2-category
with a 1-morphism for each inequality. It acts on the 2-category with two points, one 1-morphism
between any two of them and integers as 2-cells, through any map `r` of the two points: each object
acts by `r`, and a 2-cell of the points is kept. There are 1-morphisms between different objects, so
the laws of modifications are conditions here.

## Main definitions

* `HigherFusion.LinkedModel.base`: the monoidal 2-category.
* `HigherFusion.LinkedModel.act r`, `assoc r`, `unit r`: the action with its equivalences.
-/

namespace HigherFusion.LinkedModel

open CategoryTheory Bicategory OrdDeloop
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The monoidal 2-category of the ordered monoid `ℕ`, with integers as 2-cells, pentagonator `0`
and 2-unitors `0`. -/
def base : MonoidalBicategory (OrdDeloop ℕ ℤ) where
  toTensorAssociator := tensorAssociator ℕ ℤ
  pentagonator := OrdDeloop.pentagonator ℤ (fun _ _ _ _ => 0) fun _ _ _ _ => rfl
  associahedron := (associahedron_iff _ _).mpr fun _ _ _ _ _ => rfl
  tensorUnit := tensorUnit ℕ ℤ
  twoUnitors := twoUnitors ℤ (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl
  unitPrism₂ _ _ _ := val_injective (by simp [bicategoricalComp])
  unitPrism₃ _ _ _ := val_injective (by simp [bicategoricalComp])

/-- The tensor product of `base` is the sum. -/
@[simp] theorem base_tensorObj_pt (a b : OrdDeloop ℕ ℤ) :
    (base.tensorObj a b).pt = a.pt + b.pt := rfl

/-- The unit of `base` is `0`. -/
@[simp] theorem base_unit_pt : base.tensorUnit.unit.pt = 0 := rfl

/-- Two points. -/
inductive Points
  /-- The first point. -/
  | first
  /-- The second point. -/
  | second
  deriving DecidableEq

/-- Each point lies below the other. -/
instance : Preorder Points := Preorder.lift fun _ => PUnit.unit.{1}

/-- Any two points are related. -/
theorem le (a b : Points) : a ≤ b := trivial

/-- The equivalence of two pseudofunctors into the linked points that have the same values on
2-cells and on their constraints: its naturality 2-cells are `0`. -/
def equiv {B : Type} [Bicategory.{0, 0} B] (F F' : B ⥤ᵖ OrdDeloop Points ℤ)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val ℤ (F.map₂ η) = val ℤ (F'.map₂ η))
    (hid : ∀ a : B, val ℤ (F.mapId a).hom = val ℤ (F'.mapId a).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val ℤ (F.mapComp f g).hom = val ℤ (F'.mapComp f g).hom) : Bicategory.Equivalence F F' :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := transOfLE (fun _ => le _ _) h₂ hid hcomp)
    (g := transOfLE (fun _ => le _ _) (fun η => (h₂ η).symm) (fun a => (hid a).symm)
      fun f g => (hcomp f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => val_injective (by simp))
    (Pseudofunctor.StrongTrans.isoMk (fun _ => isoOf 0) fun _ => val_injective (by simp))

/-- Every object acts on the two points by the map `r`. -/
def act (r : Points → Points) : OrdDeloop ℕ ℤ × OrdDeloop Points ℤ ⥤ᵖ OrdDeloop Points ℤ where
  obj p := ⟨r p.2.pt⟩
  map _ := homOfLE (le _ _)
  map₂ θ := cell (val ℤ θ.2)
  mapId _ := isoOf 0
  mapComp _ _ := isoOf 0
  map₂_whisker_left := by intros; exact val_injective (by simp)
  map₂_whisker_right := by intros; exact val_injective (by simp)
  map₂_associator := by intros; exact val_injective (by simp)
  map₂_left_unitor := by intros; exact val_injective (by simp)
  map₂_right_unitor := by intros; exact val_injective (by simp)

/-- The associativity equivalence of `act r`. -/
def assoc (r : Points → Points) :
    Bicategory.Equivalence ((base.tensor.prod (Pseudofunctor.id (OrdDeloop Points ℤ))).comp (act r))
      ((Prod.reassoc (OrdDeloop ℕ ℤ) (OrdDeloop ℕ ℤ) (OrdDeloop Points ℤ)).toPseudofunctor.comp
        (((Pseudofunctor.id (OrdDeloop ℕ ℤ)).prod (act r)).comp (act r))) :=
  equiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

/-- The unit equivalence of `act r`. -/
def unit (r : Points → Points) :
    Bicategory.Equivalence
      ((Prod.sectR base.tensorUnit.unit (OrdDeloop Points ℤ)).toPseudofunctor.comp (act r))
      (Pseudofunctor.id (OrdDeloop Points ℤ)) :=
  equiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl

end HigherFusion.LinkedModel
