/-
Morphisms slide through the nested arcs of a word.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.ArrowComp
import Canon.Lemmas.FurtherNotions.KirbyPair.Dinatural
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelCut

/-!
# Morphisms slide through nested arcs

The colour of a coupon is bent to a morphism from the unit object by nested arcs, one for every
ribbon below the coupon.  So a morphism at one of these ribbons may be put at either end of its arc.

## Main results

* `FurtherNotions.KirbyPair.coevaluation_tensor_comp`: two morphisms slide through nested arcs.
* `FurtherNotions.KirbyPair.exists_slide_wordPairing`: the same for all letters of a word.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous RibbonGraphB TangleB.RibbonCat

noncomputable section

namespace FurtherNotions.KirbyPair

open KirbyPlug

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two morphisms slide through nested arcs. -/
theorem coevaluation_tensor_comp {X₁ X₂ Y₁ Y₂ X₁' X₂' Y₁' Y₂' : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] [ExactPairing X₁' Y₁'] [ExactPairing X₂' Y₂'] {f₁ : Y₁ ⟶ Y₁'}
    {g₁ : X₁' ⟶ X₁} {f₂ : Y₂ ⟶ Y₂'} {g₂ : X₂' ⟶ X₂}
    (h₁ : η_ X₁ Y₁ ≫ X₁ ◁ f₁ = η_ X₁' Y₁' ≫ g₁ ▷ Y₁')
    (h₂ : η_ X₂ Y₂ ≫ X₂ ◁ f₂ = η_ X₂' Y₂' ≫ g₂ ▷ Y₂') :
    η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ≫ (X₁ ⊗ X₂) ◁ (f₂ ⊗ₘ f₁) =
      η_ (X₁' ⊗ X₂') (Y₂' ⊗ Y₁') ≫ (g₁ ⊗ₘ g₂) ▷ (Y₂' ⊗ Y₁') := by
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  calc
    _ = η_ X₁ Y₁ ⊗≫ ((X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ≫ (X₁ ⊗ X₂ ⊗ Y₂) ◁ f₁) ⊗≫ X₁ ◁ X₂ ◁ f₂ ▷ Y₁' ⊗≫ 𝟙 _ := by
      rw [tensorHom_def']
      monoidal
    _ = (η_ X₁ Y₁ ≫ X₁ ◁ f₁) ⊗≫ X₁ ◁ (η_ X₂ Y₂ ≫ X₂ ◁ f₂) ▷ Y₁' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = η_ X₁' Y₁' ⊗≫ (g₁ ▷ (𝟙_ C ⊗ Y₁') ≫ X₁ ◁ η_ X₂' Y₂' ▷ Y₁') ⊗≫
          X₁ ◁ g₂ ▷ Y₂' ▷ Y₁' ⊗≫ 𝟙 _ := by
      rw [h₁, h₂]
      monoidal
    _ = _ := by
      rw [← whisker_exchange, MonoidalCategory.tensorHom_def]
      monoidal

end Pairing

section Equalities

variable {V : Type u} [Category.{v} V]

/-- Isomorphisms that come from equalities of objects have a composite that comes from one. -/
theorem exists_trans_eq {X Y Z : V} {i : X ≅ Y} {j : Y ≅ Z} (hi : ∃ h, i = eqToIso h)
    (hj : ∃ h, j = eqToIso h) : ∃ h, i ≪≫ j = eqToIso h := by
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨rfl, rfl⟩ := hj
  exact ⟨rfl, by simp⟩

/-- A morphism composed on both sides with isomorphisms that come from equalities has the same
arrow. -/
theorem arrow_mk_conj {X Y X' Y' : V} {i : X ≅ X'} {j : Y ≅ Y'} (hi : ∃ h, i = eqToIso h)
    (hj : ∃ h, j = eqToIso h) (f : X' ⟶ Y') : Arrow.mk (i.hom ≫ f ≫ j.inv) = Arrow.mk f := by
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨rfl, rfl⟩ := hj
  simp

variable [MonoidalCategory V]

/-- An isomorphism that comes from an equality of objects still does after tensoring with an object
on the left. -/
theorem exists_whiskerLeftIso_eq (X : V) {Y Z : V} {j : Y ≅ Z} (hj : ∃ h, j = eqToIso h) :
    ∃ h, whiskerLeftIso X j = eqToIso h := by
  obtain ⟨rfl, rfl⟩ := hj
  exact ⟨rfl, by ext; simp⟩

variable [IsStrict V]

/-- In a strict category the comparison of the product of a concatenation is an equality. -/
theorem exists_appIso_eq {L : Type*} (o : L → V) (b : List L) :
    ∀ a : List L, ∃ h, appIso o a b = eqToIso h
  | [] => by
    obtain ⟨h, e⟩ := IsStrict.exists_leftUnitor_eq (listObj o b)
    exact ⟨h.symm, congrArg Iso.symm e⟩
  | x :: a => by
    obtain ⟨h, e⟩ := IsStrict.exists_associator_eq (o x) (listObj o a) (listObj o b)
    exact exists_trans_eq (exists_whiskerLeftIso_eq _ (exists_appIso_eq o b a))
      ⟨h.symm, congrArg Iso.symm e⟩

end Equalities

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [RightRigidCategory V]

section Strict

variable [IsStrict V]

attribute [local instance] arrowMonoid

omit [BraidedCategory V] in
/-- In a strict category the product of a reversed word with a first letter has the letter at its
end. -/
theorem exists_listObjReverseCons_eq (x : V × Bool) (w : List (V × Bool)) :
    ∃ h, listObjReverseCons x w = eqToIso h :=
  exists_trans_eq ⟨_, rfl⟩ (exists_trans_eq (exists_appIso_eq signedObj [x] w.reverse)
    (exists_whiskerLeftIso_eq _ (IsStrict.exists_rightUnitor_eq (signedObj x))))

variable (θ : 𝟭 V ≅ 𝟭 V) {ι : Type*} {g g' : ι → V × Bool}
  (f : ∀ i, signedObj ((g i).1, !(g i).2) ⟶ signedObj ((g' i).1, !(g' i).2))
  (f' : ∀ i, signedObj (g' i) ⟶ signedObj (g i))
  (h : ∀ i, (letterPairing θ (g i)).coevaluation' ≫ signedObj (g i) ◁ f i =
    (letterPairing θ (g' i)).coevaluation' ≫ f' i ▷ signedObj ((g' i).1, !(g' i).2))

include h in
/-- **Morphisms slide through the nested arcs of a word.** -/
theorem exists_slide_wordPairing (l : List ι) :
    ∃ (F : listObj signedObj (flipWord (l.map g)) ⟶ listObj signedObj (flipWord (l.map g')))
      (F' : listObj signedObj (l.map g').reverse ⟶ listObj signedObj (l.map g).reverse),
      Arrow.mk F = (l.map fun i => Arrow.mk (f i)).prod ∧
      Arrow.mk F' = (l.reverse.map fun i => Arrow.mk (f' i)).prod ∧
      (wordPairing θ (l.map g)).coevaluation' ≫ listObj signedObj (l.map g).reverse ◁ F =
        (wordPairing θ (l.map g')).coevaluation' ≫
          F' ▷ listObj signedObj (flipWord (l.map g')) := by
  induction l with
  | nil => exact ⟨𝟙 _, 𝟙 _, rfl, rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨F, F', hF, hF', e⟩ := ih
    refine ⟨f i ⊗ₘ F, (listObjReverseCons (g' i) (l.map g')).hom ≫ (F' ⊗ₘ f' i) ≫
      (listObjReverseCons (g i) (l.map g)).inv, ?_, ?_, ?_⟩
    · exact (congrArg (Arrow.mk (f i) * ·) hF).trans List.prod_cons.symm
    · refine (arrow_mk_conj (exists_listObjReverseCons_eq _ _) (exists_listObjReverseCons_eq _ _)
        _).trans ?_
      rw [List.reverse_cons, List.map_append, List.prod_append, ← hF', List.map_singleton,
        List.prod_singleton]
      rfl
    · let _ := wordPairing θ (l.map g)
      let _ := wordPairing θ (l.map g')
      let _ := letterPairing θ (g i)
      let _ := letterPairing θ (g' i)
      have key := coevaluation_tensor_comp e (h i)
      change (η_ (listObj signedObj (l.map g).reverse ⊗ signedObj (g i)) _ ≫
          (listObjReverseCons (g i) (l.map g)).inv ▷ _) ≫ _ ◁ (f i ⊗ₘ F) =
        (η_ (listObj signedObj (l.map g').reverse ⊗ signedObj (g' i)) _ ≫
          (listObjReverseCons (g' i) (l.map g')).inv ▷ _) ≫ _ ▷ _
      rw [Category.assoc, ← whisker_exchange, ← Category.assoc, key]
      simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]

omit [BraidedCategory V] [RightRigidCategory V] in
/-- The arrow of a row of morphisms is the product of the arrows. -/
theorem arrow_mk_rowMap {L : Type*} (o : L → V) {g g' : ι → L} (f : ∀ i, o (g i) ⟶ o (g' i)) :
    ∀ l : List ι, Arrow.mk (rowMap o f l) = (l.map fun i => Arrow.mk (f i)).prod
  | [] => rfl
  | i :: l => (congrArg (Arrow.mk (f i) * ·) (arrow_mk_rowMap o f l)).trans List.prod_cons.symm

omit [BraidedCategory V] [RightRigidCategory V] in
/-- In a strict category the two products of a list are equal. -/
theorem exists_tensorListIso_eq {L : Type*} (o : L → V) :
    ∀ l : List L, ∃ h, tensorListIso o l = eqToIso h
  | [] => ⟨rfl, rfl⟩
  | x :: l => by
    refine exists_trans_eq ?_ (exists_whiskerLeftIso_eq _ (exists_tensorListIso_eq o l))
    cases l with
    | nil =>
      obtain ⟨h, e⟩ := IsStrict.exists_rightUnitor_eq (o x)
      exact ⟨h.symm, congrArg Iso.symm e⟩
    | cons y l => exact ⟨rfl, rfl⟩

include h in
/-- **The colour of a coupon, bent to a morphism from the unit object**, when the coupon has
morphisms at its legs: they appear at the feet of the legs. -/
theorem exists_arrow_mk_plugOfHom (l₀ l₁ : List ι) {S T P Q : V} {a : S ⟶ P} {m : P ⟶ Q}
    {b : Q ⟶ T} (ha : Arrow.mk a = (l₀.map fun i => Arrow.mk (f i)).prod)
    (hb : Arrow.mk b = (l₁.map fun i => Arrow.mk (f' i)).prod)
    (e₀ : tensorList ((flipWord (l₀.map g)).map signedObj) = S)
    (e₁ : T = tensorList ((l₁.map g).map signedObj)) :
    ∃ m' : listObj signedObj (flipWord (l₀.map g')) ⟶ listObj signedObj (l₁.map g'),
      Arrow.mk m = Arrow.mk m' ∧
      ∃ h, Arrow.mk (plugOfHom θ (l₀.map g) (l₁.map g) (a ≫ m ≫ b) e₀ e₁) =
        comp (Arrow.mk ((wordPairing θ (l₀.map g')).coevaluation' ≫ _ ◁ m'))
          ((l₀.reverse ++ l₁).map fun i => Arrow.mk (f' i)).prod h := by
  obtain ⟨F, F', hF, hF', e⟩ := exists_slide_wordPairing θ f f' h l₀
  obtain ⟨rfl, rfl, rfl⟩ := (Arrow.mk_eq_mk_iff _ _).1 (ha.trans hF.symm)
  obtain ⟨rfl, rfl, rfl⟩ :=
    (Arrow.mk_eq_mk_iff _ _).1 (hb.trans (arrow_mk_rowMap signedObj f' l₁).symm)
  obtain ⟨h₀, h₀'⟩ := exists_tensorListIso_eq signedObj (flipWord (l₀.map g))
  obtain ⟨h₁, h₁'⟩ := exists_tensorListIso_eq signedObj (l₁.map g)
  obtain ⟨h₂, h₂'⟩ := exists_appIso_eq signedObj (l₁.map g) (l₀.map g).reverse
  have key : plugOfHom θ (l₀.map g) (l₁.map g) (F ≫ m ≫ rowMap signedObj f' l₁) e₀ e₁ =
      ((wordPairing θ (l₀.map g')).coevaluation' ≫ _ ◁ m) ≫ (F' ⊗ₘ rowMap signedObj f' l₁) ≫
        (appIso signedObj (l₀.map g).reverse (l₁.map g)).inv := by
    rw [plugOfHom, h₀', h₁']
    simp only [eqToIso.inv, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.assoc, eqToHom_trans, Category.comp_id, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% e, ← whisker_exchange_assoc, MonoidalCategory.tensorHom_def, Category.assoc]
  have hR : Arrow.mk ((F' ⊗ₘ rowMap signedObj f' l₁) ≫
      (appIso signedObj (l₀.map g).reverse (l₁.map g)).inv) =
      ((l₀.reverse ++ l₁).map fun i => Arrow.mk (f' i)).prod := by
    rw [h₂', List.map_append, List.prod_append, ← hF', ← arrow_mk_rowMap]
    exact Arrow.arrow_mk_comp_eqToHom _ h₂.symm
  refine ⟨m, rfl, congrArg Arrow.left hR, Eq.trans ?_ ((congrArg Arrow.mk key).trans
    ((mk_comp _ _).trans (comp_congr rfl hR _)))⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end Strict

section Legs

variable {X Y : V} (h : X ⟶ Y)

/-- The other end of the arc of `toSource`. -/
def fromSource : ∀ s : Bool, signedObj (X, !s) ⟶ signedObj (cond s X Y, !s)
  | true => 𝟙 _
  | false => h

/-- The other end of the arc of `toTarget`. -/
def fromTarget : ∀ s : Bool, signedObj (Y, !s) ⟶ signedObj (cond s X Y, !s)
  | true => rightAdjointMate h
  | false => 𝟙 _

/-- After an arc `fromSource` at its right end is the same as `toSource` at its left end. -/
theorem coevaluation_fromSource (θ : 𝟭 V ≅ 𝟭 V) (s : Bool) :
    (letterPairing θ (X, s)).coevaluation' ≫ signedObj (X, s) ◁ fromSource h s =
      (letterPairing θ (cond s X Y, s)).coevaluation' ≫
        toSource h s ▷ signedObj (cond s X Y, !s) := by
  cases s with
  | true =>
    change _ ≫ _ ◁ 𝟙 _ = _ ≫ 𝟙 _ ▷ _
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight]
  | false =>
    have h₁ := TensorCat.matesAgree_twistedPairing θ h
    let _ := TensorCat.twistedPairing θ X
    let _ := TensorCat.twistedPairing θ Y
    have h₂ := Pivotal.coevaluation_leftMate X Xᘁ Y Yᘁ h
    rw [← show Pivotal.rightMate X Xᘁ Y Yᘁ h = Pivotal.leftMate X Xᘁ Y Yᘁ h from h₁] at h₂
    exact h₂.symm

/-- After an arc `fromTarget` at its right end is the same as `toTarget` at its left end. -/
theorem coevaluation_fromTarget (θ : 𝟭 V ≅ 𝟭 V) (s : Bool) :
    (letterPairing θ (Y, s)).coevaluation' ≫ signedObj (Y, s) ◁ fromTarget h s =
      (letterPairing θ (cond s X Y, s)).coevaluation' ≫
        toTarget h s ▷ signedObj (cond s X Y, !s) := by
  cases s with
  | true => exact coevaluation_comp_rightAdjointMate h
  | false =>
    change _ ≫ _ ◁ 𝟙 _ = _ ≫ 𝟙 _ ▷ _
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight]

end Legs

end FurtherNotions.KirbyPair
