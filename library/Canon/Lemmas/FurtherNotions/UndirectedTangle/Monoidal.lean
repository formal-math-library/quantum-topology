/-
The braided category of framed tangles without directions.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Composition
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnClasses
import Canon.FurtherNotions.FramedTangleAlgebra
import Canon.Tangle.FramedRibbon

/-!
# The braided category of framed tangles without directions

The framed tangles without directions are the morphisms of a category with numbers of end points as
objects.  Juxtaposition makes it monoidal, the crossings of bundles of strands braid it, and a point
is dual to itself.  All this is inherited from the category `TangleB.FT` of directed framed tangles:
every framed tangle without directions comes from a directed one, two composable ones come from
composable directed ones, and the operations do not depend on the directions.

## Main definitions

* `FurtherNotions.UndirectedTangleCat`: the category, with its monoidal structure and its braiding.
* `FurtherNotions.UndirectedTangleCat.forget`: the directions of a tangle are forgotten.
* `FurtherNotions.UndirectedTangleCat.point`: one end point.

## Main results

* `FurtherNotions.UndirectedTangleCat.exists_forget`: every framed tangle without directions is given by
  a directed one.
* `FurtherNotions.UndirectedTangleCat.crossIso_hom`, `FurtherNotions.UndirectedTangleCat.crossIso_inv`: the
  braiding is the crossing of two bundles of strands with any directions.
* `FurtherNotions.UndirectedTangleCat.exactPairing`: a point is dual to itself, by a minimum and a
  maximum.
-/

open CategoryTheory MonoidalCategory TangleB Supplements

noncomputable section

namespace FurtherNotions

/-- The objects of the category of framed tangles without directions: the numbers of end points. -/
@[ext]
structure UndirectedTangleCat where
  /-- The number of end points. -/
  card : ℕ

namespace UndirectedTangleCat

open UndirectedTangle

/-- The category of framed tangles without directions. -/
instance category : Category UndirectedTangleCat where
  Hom X Y := UndirectedTangle X.card Y.card
  id X := strands X.card
  comp f g := UndirectedTangle.comp f g
  id_comp := strands_comp
  comp_id := comp_strands
  assoc := comp_assoc

variable {u v w u' v' : FT} {X Y Z X' Y' : UndirectedTangleCat}

/-! ### Directed tangles -/

/-- The framed tangle without directions of a morphism of the category of directed framed
tangles. -/
def forget (F : u ⟶ v) (hu : List.length u = X.card) (hv : List.length v = Y.card) : X ⟶ Y :=
  ofClass F hu hv

/-- Composition does not depend on the directions. -/
theorem forget_comp (F : u ⟶ v) (G : v ⟶ w) (hu : List.length u = X.card)
    (hv : List.length v = Y.card) (hw : List.length w = Z.card) :
    (forget F hu hv : X ⟶ Y) ≫ (forget G hv hw : Y ⟶ Z) = forget (F ≫ G) hu hw :=
  comp_ofClass F G hu hv hw

/-- Every framed tangle without directions is given by a directed one. -/
theorem exists_forget (f : X ⟶ Y) : ∃ (u v : FT) (F : u ⟶ v) (hu : List.length u = X.card)
    (hv : List.length v = Y.card), f = forget F hu hv :=
  exists_ofClass f

/-- Two composable framed tangles without directions are given by composable directed ones. -/
theorem exists_forget_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ (u v w : FT) (F : u ⟶ v) (G : v ⟶ w) (hu : List.length u = X.card)
      (hv : List.length v = Y.card) (hw : List.length w = Z.card),
      f = forget F hu hv ∧ g = forget G hv hw := by
  obtain ⟨u, v, w, -, F, G, -, hu, hv, hw, -, hf, hg, -⟩ := exists_ofClass_stack f g (𝟙 Z)
  exact ⟨u, v, w, F, G, hu, hv, hw, hf, hg⟩

/-- An equality of sign words gives an equality of numbers of end points. -/
theorem forget_eqToHom (h : u = v) (hu : List.length u = X.card) (hv : List.length v = Y.card) :
    (forget (eqToHom h) hu hv : X ⟶ Y) =
      eqToHom (UndirectedTangleCat.ext (hu.symm.trans ((congrArg List.length h).trans hv))) := by
  subst h
  obtain rfl : X = Y := UndirectedTangleCat.ext (hu.symm.trans hv)
  exact ofClass_strands hu

/-- Vertical strands with any directions are the identity. -/
theorem forget_id (hu hu' : List.length u = X.card) : (forget (𝟙 u) hu hu' : X ⟶ X) = 𝟙 X :=
  ofClass_strands hu

/-- A sign word with as many letters as `X` has points. -/
def word (X : UndirectedTangleCat) : FT := List.replicate X.card true

theorem length_word (X : UndirectedTangleCat) : List.length X.word = X.card :=
  List.length_replicate

/-! ### Juxtaposition -/

instance monoidalCategoryStruct : MonoidalCategoryStruct UndirectedTangleCat where
  tensorObj X Y := ⟨X.card + Y.card⟩
  tensorUnit := ⟨0⟩
  tensorHom f g := UndirectedTangle.tensor f g
  whiskerLeft X _ _ f := UndirectedTangle.tensor (𝟙 X) f
  whiskerRight f Y := UndirectedTangle.tensor f (𝟙 Y)
  associator _ _ _ := eqToIso (UndirectedTangleCat.ext (Nat.add_assoc _ _ _))
  leftUnitor _ := eqToIso (UndirectedTangleCat.ext (Nat.zero_add _))
  rightUnitor _ := eqToIso (UndirectedTangleCat.ext (Nat.add_zero _))

theorem length_unit : List.length (𝟙_ FT : FT) = (𝟙_ UndirectedTangleCat).card := rfl

theorem length_tensor (hu : List.length u = X.card) (hv : List.length v = Y.card) :
    List.length (u ⊗ v : FT) = (X ⊗ Y).card :=
  List.length_append.trans (congrArg₂ (· + ·) hu hv)

/-- Juxtaposition does not depend on the directions. -/
theorem forget_tensorHom (F : u ⟶ v) (G : u' ⟶ v') (hu : List.length u = X.card)
    (hv : List.length v = Y.card) (hu' : List.length u' = X'.card)
    (hv' : List.length v' = Y'.card) :
    (forget F hu hv : X ⟶ Y) ⊗ₘ (forget G hu' hv' : X' ⟶ Y') =
      forget (F ⊗ₘ G) (length_tensor hu hu') (length_tensor hv hv') :=
  tensor_ofClass F G hu hv hu' hv'

theorem whiskerLeft_forget (F : u ⟶ v) (hu : List.length u = X.card)
    (hv : List.length v = Y.card) (hw : List.length w = Z.card) :
    Z ◁ (forget F hu hv : X ⟶ Y) = forget (w ◁ F) (length_tensor hw hu) (length_tensor hw hv) := by
  rw [← id_tensorHom, ← forget_tensorHom _ _ hw hw, forget_id]
  rfl

theorem forget_whiskerRight (F : u ⟶ v) (hu : List.length u = X.card)
    (hv : List.length v = Y.card) (hw : List.length w = Z.card) :
    (forget F hu hv : X ⟶ Y) ▷ Z = forget (F ▷ w) (length_tensor hu hw) (length_tensor hv hw) := by
  rw [← tensorHom_id, ← forget_tensorHom _ _ hu hv hw hw, forget_id]
  rfl

theorem forget_associator (hu : List.length u = X.card) (hv : List.length v = Y.card)
    (hw : List.length w = Z.card) :
    forget (α_ u v w).hom (length_tensor (length_tensor hu hv) hw)
      (length_tensor hu (length_tensor hv hw)) = (α_ X Y Z).hom :=
  forget_eqToHom (List.append_assoc u v w) _ _

theorem forget_associator_inv (hu : List.length u = X.card) (hv : List.length v = Y.card)
    (hw : List.length w = Z.card) :
    forget (α_ u v w).inv (length_tensor hu (length_tensor hv hw))
      (length_tensor (length_tensor hu hv) hw) = (α_ X Y Z).inv :=
  forget_eqToHom (List.append_assoc u v w).symm _ _

theorem forget_leftUnitor (hu : List.length u = X.card) :
    forget (λ_ u).hom (length_tensor length_unit hu) hu = (λ_ X).hom :=
  forget_eqToHom rfl _ _

theorem forget_leftUnitor_inv (hu : List.length u = X.card) :
    forget (λ_ u).inv hu (length_tensor length_unit hu) = (λ_ X).inv :=
  forget_eqToHom rfl _ _

theorem forget_rightUnitor (hu : List.length u = X.card) :
    forget (ρ_ u).hom (length_tensor hu length_unit) hu = (ρ_ X).hom :=
  forget_eqToHom (List.append_nil u) _ _

theorem forget_rightUnitor_inv (hu : List.length u = X.card) :
    forget (ρ_ u).inv hu (length_tensor hu length_unit) = (ρ_ X).inv :=
  forget_eqToHom (List.append_nil u).symm _ _

/-- Juxtaposition makes the framed tangles without directions a monoidal category. -/
instance monoidalCategory : MonoidalCategory UndirectedTangleCat where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_forget f
    obtain ⟨u', v', G, hu', hv', rfl⟩ := exists_forget g
    rw [forget_tensorHom, forget_whiskerRight F hu hv hu', whiskerLeft_forget G hu' hv' hv,
      forget_comp, MonoidalCategory.tensorHom_def]
  id_tensorHom_id X Y := by
    have hx := X.length_word
    have hy := Y.length_word
    rw [← forget_id hx hx, ← forget_id hy hy, forget_tensorHom, id_tensorHom_id, forget_id]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    obtain ⟨u, v, w, F, G, hu, hv, hw, rfl, rfl⟩ := exists_forget_comp f₁ g₁
    obtain ⟨u', v', w', F', G', hu', hv', hw', rfl, rfl⟩ := exists_forget_comp f₂ g₂
    simp only [forget_tensorHom, forget_comp, tensorHom_comp_tensorHom]
  whiskerLeft_id X Y := by
    have hy := Y.length_word
    rw [← forget_id hy hy, whiskerLeft_forget _ hy hy X.length_word, whiskerLeft_id, forget_id]
  id_whiskerRight X Y := by
    have hx := X.length_word
    rw [← forget_id hx hx, forget_whiskerRight _ hx hx Y.length_word, id_whiskerRight, forget_id]
  associator_naturality f₁ f₂ f₃ := by
    obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_forget f₁
    obtain ⟨u', v', F', hu', hv', rfl⟩ := exists_forget f₂
    obtain ⟨u'', v'', F'', hu'', hv'', rfl⟩ := exists_forget f₃
    rw [← forget_associator hv hv' hv'', ← forget_associator hu hu' hu'']
    simp only [forget_tensorHom, forget_comp, associator_naturality]
  leftUnitor_naturality f := by
    obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_forget f
    rw [← forget_leftUnitor hv, ← forget_leftUnitor hu, whiskerLeft_forget F hu hv length_unit,
      forget_comp, forget_comp, leftUnitor_naturality]
  rightUnitor_naturality f := by
    obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_forget f
    rw [← forget_rightUnitor hv, ← forget_rightUnitor hu, forget_whiskerRight F hu hv length_unit,
      forget_comp, forget_comp, rightUnitor_naturality]
  pentagon W X Y Z := by
    have hw := W.length_word
    have hx := X.length_word
    have hy := Y.length_word
    have hz := Z.length_word
    rw [← forget_associator hw hx hy, ← forget_associator hx hy hz,
      ← forget_associator hw (length_tensor hx hy) hz,
      ← forget_associator (length_tensor hw hx) hy hz,
      ← forget_associator hw hx (length_tensor hy hz), forget_whiskerRight _ _ _ hz,
      whiskerLeft_forget _ _ _ hw]
    simp only [forget_comp, pentagon]
  triangle X Y := by
    have hx := X.length_word
    have hy := Y.length_word
    rw [← forget_associator hx length_unit hy, ← forget_leftUnitor hy, ← forget_rightUnitor hx,
      forget_whiskerRight _ _ _ hy, whiskerLeft_forget _ _ _ hx, forget_comp, triangle]

/-! ### The braiding -/

/-- The crossing of two bundles of strands, the first one in front. -/
def crossIso (X Y : UndirectedTangleCat) : X ⊗ Y ≅ Y ⊗ X where
  hom := forget (β_ X.word Y.word).hom (length_tensor X.length_word Y.length_word)
    (length_tensor Y.length_word X.length_word)
  inv := forget (β_ X.word Y.word).inv (length_tensor Y.length_word X.length_word)
    (length_tensor X.length_word Y.length_word)
  hom_inv_id := by rw [forget_comp, Iso.hom_inv_id, forget_id]
  inv_hom_id := by rw [forget_comp, Iso.inv_hom_id, forget_id]

/-- The crossing of two bundles of strands does not depend on the directions. -/
theorem crossIso_hom (hu : List.length u = X.card) (hv : List.length v = Y.card) :
    (crossIso X Y).hom = forget (β_ u v).hom (length_tensor hu hv) (length_tensor hv hu) :=
  (ofClass_eq_iff (hv := length_tensor X.length_word Y.length_word)
    (hw := length_tensor Y.length_word X.length_word)).2
      (FT.hasSameFraming_braid true (X.length_word.trans hu.symm) (Y.length_word.trans hv.symm))

/-- The inverse crossing of two bundles of strands does not depend on the directions. -/
theorem crossIso_inv (hu : List.length u = X.card) (hv : List.length v = Y.card) :
    (crossIso X Y).inv = forget (β_ u v).inv (length_tensor hv hu) (length_tensor hu hv) :=
  (ofClass_eq_iff (hv := length_tensor Y.length_word X.length_word)
    (hw := length_tensor X.length_word Y.length_word)).2
      (FT.hasSameFraming_braid false (Y.length_word.trans hv.symm) (X.length_word.trans hu.symm))

/-- The crossings of bundles of strands braid the framed tangles without directions. -/
instance braidedCategory : BraidedCategory UndirectedTangleCat where
  braiding := crossIso
  braiding_naturality_right X Y Z f := by
    obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_forget f
    have hx := X.length_word
    rw [crossIso_hom hx hv, crossIso_hom hx hu, whiskerLeft_forget F hu hv hx,
      forget_whiskerRight F hu hv hx, forget_comp, forget_comp,
      BraidedCategory.braiding_naturality_right]
  braiding_naturality_left f Z := by
    obtain ⟨u, v, F, hu, hv, rfl⟩ := exists_forget f
    have hz := Z.length_word
    rw [crossIso_hom hv hz, crossIso_hom hu hz, whiskerLeft_forget F hu hv hz,
      forget_whiskerRight F hu hv hz, forget_comp, forget_comp,
      BraidedCategory.braiding_naturality_left]
  hexagon_forward X Y Z := by
    have hx := X.length_word
    have hy := Y.length_word
    have hz := Z.length_word
    rw [crossIso_hom hx (length_tensor hy hz), crossIso_hom hx hy, crossIso_hom hx hz,
      ← forget_associator hx hy hz, ← forget_associator hy hz hx, ← forget_associator hy hx hz,
      forget_whiskerRight _ _ _ hz, whiskerLeft_forget _ _ _ hy]
    simp only [forget_comp, BraidedCategory.hexagon_forward]
  hexagon_reverse X Y Z := by
    have hx := X.length_word
    have hy := Y.length_word
    have hz := Z.length_word
    rw [crossIso_hom (length_tensor hx hy) hz, crossIso_hom hy hz, crossIso_hom hx hz,
      ← forget_associator_inv hx hy hz, ← forget_associator_inv hz hx hy,
      ← forget_associator_inv hx hz hy, forget_whiskerRight _ _ _ hy, whiskerLeft_forget _ _ _ hx]
    simp only [forget_comp, BraidedCategory.hexagon_reverse]

/-! ### Duality -/

/-- One point. -/
def point : UndirectedTangleCat := ⟨1⟩

theorem length_letter (s : Bool) : List.length (FT.of [s]) = point.card := rfl

/-- The minimum does not depend on the directions. -/
theorem forget_coevaluation (s : Bool) :
    forget (FT.strandPairing s).coevaluation' length_unit
      (length_tensor (length_letter s) (length_letter !s)) = UndirectedTangle.cup :=
  (ofClass_eq_iff.2 (FramedHom.hasSameFraming_cup s true)).trans
    (ofClass_eq_mk (FramedHom.isClassOf_mk _ _) rfl rfl _)

/-- The maximum does not depend on the directions. -/
theorem forget_evaluation (s : Bool) :
    forget (FT.strandPairing s).evaluation' (length_tensor (length_letter !s) (length_letter s))
      length_unit = UndirectedTangle.cap :=
  (ofClass_eq_iff.2 (FramedHom.hasSameFraming_cap s true)).trans
    (ofClass_eq_mk (FramedHom.isClassOf_mk _ _) rfl rfl _)

/-- A point is dual to itself, by a minimum and a maximum. -/
instance exactPairing : ExactPairing point point where
  coevaluation' := UndirectedTangle.cup
  evaluation' := UndirectedTangle.cap
  coevaluation_evaluation' := by
    have ht := length_letter true
    have hf := length_letter !true
    rw [← forget_coevaluation true, ← forget_evaluation true, ← forget_rightUnitor hf,
      ← forget_leftUnitor_inv hf, ← forget_associator_inv hf ht hf, whiskerLeft_forget _ _ _ hf,
      forget_whiskerRight _ _ _ hf, forget_comp, forget_comp, forget_comp]
    exact congrArg (forget · _ _) (FT.strandPairing true).coevaluation_evaluation'
  evaluation_coevaluation' := by
    have ht := length_letter true
    have hf := length_letter !true
    rw [← forget_coevaluation true, ← forget_evaluation true, ← forget_leftUnitor ht,
      ← forget_rightUnitor_inv ht, ← forget_associator ht hf ht, whiskerLeft_forget _ _ _ ht,
      forget_whiskerRight _ _ _ ht, forget_comp, forget_comp, forget_comp]
    exact congrArg (forget · _ _) (FT.strandPairing true).evaluation_coevaluation'

end UndirectedTangleCat

end FurtherNotions
