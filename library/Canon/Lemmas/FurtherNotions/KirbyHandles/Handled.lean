/-
The braided category of undotted tangles with standing 1-handles.
-/
import Canon.Lemmas.FurtherNotions.AdjoinedStates.Extended
import Canon.Lemmas.FurtherNotions.KirbyHandles.Bundles
import Canon.Lemmas.FurtherNotions.KirbyHandles.FeetAlgebra
import Canon.Lemmas.FurtherNotions.KirbyHandles.NormalForm

/-!
# Undotted tangles with standing handles

The normal forms of Kirby tangles, up to the moves of the last handles and up to exchanges, are the
morphisms of a braided monoidal category.  A standing handle defines a dotted unknot around a bundle
of strands, and these dotted unknots satisfy the local moves of Kirby tangles.

## Main definitions

* `FurtherNotions.KirbyHandles.Handled`: the category.
* `FurtherNotions.KirbyHandles.Handled.ring`: the dotted unknot around a bundle.

## Main results

* `FurtherNotions.KirbyHandles.Handled.ring_comp_plain`: undotted tangles pass a dotted unknot.
* `FurtherNotions.KirbyHandles.Handled.circle_ring`, `FurtherNotions.KirbyHandles.Handled.ring_slideOff`,
  `FurtherNotions.KirbyHandles.Handled.ring_turn`, `FurtherNotions.KirbyHandles.Handled.ring_comp_curl`,
  `FurtherNotions.KirbyHandles.Handled.ring_pass`: the local moves.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PROB (Presented)

namespace FurtherNotions.KirbyHandles

open AdjoinedStates Undotted NormalForm Extended

/-- Undotted tangles with standing 1-handles: normal forms up to the moves of handles. -/
abbrev Handled : Type :=
  Extended legs Move

namespace Handled

/-- Every object is its own dual. -/
instance selfDual (A : Handled) : ExactPairing A A where
  coevaluation' := plain (minima A.obj.rank)
  evaluation' := plain (maxima A.obj.rank)
  coevaluation_evaluation' := by
    have h := (pairing A.obj.rank).coevaluation_evaluation'
    change left _ (plain _) ≫ plain _ ≫ right (plain _) _ = plain _ ≫ plain _
    rw [left_plain, right_plain]
    exact congrArg plain h
  evaluation_coevaluation' := by
    have h := (pairing A.obj.rank).evaluation_coevaluation'
    change right (plain _) _ ≫ plain _ ≫ left _ (plain _) = plain _ ≫ plain _
    rw [left_plain, right_plain]
    exact congrArg plain h

/-- The standing handle through which the strands of an object run. -/
def foot (A : Handled) : 𝟙_ Handled ⟶ A ⊗ A :=
  homMk (feet A.obj.rank)

/-- The dotted unknot around the strands of an object. -/
def ring (A : Handled) : A ⟶ A :=
  Feet.ringOf (foot A)

/-- Undotted tangles can be pushed from one leg to the other. -/
theorem exists_turned {m n : ℕ} (f : bundle m ⟶ bundle n) :
    ∃ g : bundle n ⟶ bundle m, minima m ≫ bundle m ◁ f = minima n ≫ g ▷ bundle n := by
  let : HasLeftDual (bundle m) := @HasLeftDual.mk _ _ _ (bundle m) (bundle m) (pairing m)
  let : HasLeftDual (bundle n) := @HasLeftDual.mk _ _ _ (bundle n) (bundle n) (pairing n)
  exact ⟨leftAdjointMate f, (coevaluation_comp_leftAdjointMate f).symm⟩

/-- Undotted tangles pass a dotted unknot around them. -/
theorem ring_comp_plain {A B : Undotted} (f : A ⟶ B) :
    ring (.mk A) ≫ plain f = plain f ≫ ring (.mk B) := by
  obtain ⟨g, h⟩ := exists_turned f
  refine Feet.ringOf_comp (foot (.mk A)) (foot (.mk B)) (plain f) (plain g) ?_ ?_
  · change plain _ ≫ left _ (plain f) = plain _ ≫ right (plain g) _
    rw [left_plain, right_plain]
    exact congrArg plain h
  · have e := homMk_eq_of_rel (Move.push f g h)
    rw [homMk_post, homMk_post, ← left_plain, ← right_plain] at e
    exact e

/-- The endomorphism given by a pair of feet, with respect to another dual. -/
theorem ringOf_eq_of_dual {C : Type*} [Category* C] [MonoidalCategory C] {L M X : C}
    [ExactPairing L X] [ExactPairing M X] (F : 𝟙_ C ⟶ L ⊗ X) (i : L ⟶ M)
    (h : ε_ L X = X ◁ i ≫ ε_ M X) : Feet.ringOf F = Feet.ringOf (F ≫ i ▷ X) := by
  rw [Feet.ringOf, Feet.ringOf, h]
  simp

/-- Two bundles side by side have as many strands in either order. -/
def comm (A B : Handled) : A ⊗ B ⟶ B ⊗ A :=
  plain (eqToHom (congrArg Presented.mk (Nat.add_comm A.obj.rank B.obj.rank)))

/-- The nested maxima of two bundles are, up to the order of the bundles, the evaluation between
`B ⊗ A` and `A ⊗ B`. -/
theorem evaluation_comm (A B : Handled) :
    ε_ (A ⊗ B) (A ⊗ B) = (A ⊗ B) ◁ comm A B ≫ ε_ (B ⊗ A) (A ⊗ B) := by
  have e : ε_ (B ⊗ A) (A ⊗ B) = (α_ A B (B ⊗ A)).hom ≫ A ◁ (α_ B B A).inv ≫
      A ◁ (ε_ B B ▷ A ≫ (λ_ A).hom) ≫ ε_ A A := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  rw [e]
  change plain (maxima _) = left _ (plain _) ≫ plain _ ≫ left _ (plain _) ≫
    left _ (right (plain _) _ ≫ plain _) ≫ plain _
  rw [right_plain, left_plain, left_plain, plain_comp_plain, left_plain]
  simp only [plain_comp_plain]
  rw [maxima_add]
  simp [Presented.associator_eq]

/-- Equal bundles have the same standing handle. -/
theorem foot_recast {A B : Undotted} (h : A = B) :
    foot (.mk A) ≫ plain (eqToHom h) ▷ (.mk A : Handled) =
      foot (.mk B) ≫ (.mk B : Handled) ◁ plain (eqToHom h.symm) := by
  subst h
  rw [eqToHom_refl, plain_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id]

/-- The dotted unknot around two bundles comes from the standing handle of the bundles in the other
order. -/
theorem ring_tensor (A B : Handled) :
    ring (A ⊗ B) = Feet.ringOf (L := B ⊗ A) (foot (B ⊗ A) ≫ (B ⊗ A) ◁ comm B A) := by
  refine (ringOf_eq_of_dual _ (comm A B) (evaluation_comm A B)).trans ?_
  exact congrArg _ (foot_recast (congrArg Presented.mk (Nat.add_comm A.obj.rank B.obj.rank)))

/-- A dotted unknot goes away together with a circle which runs once through it. -/
theorem circle_ring (A : Handled) :
    Feet.circle (S := .mk (bundle 1)) (ring ((.mk (bundle 1) : Handled) ⊗ A)) = 𝟙 A := by
  rw [ring_tensor]
  refine Feet.circle_ringOf _ ?_
  have h := homMk_eq_of_rel (Move.erase A.obj.rank)
  rw [homMk_post] at h
  refine Eq.trans ?_ h
  let S : Handled := .mk (bundle 1)
  have e : (foot (A ⊗ S) ≫ (A ⊗ S) ◁ comm A S) ⊗≫ A ◁ ε_ S S ▷ A ⊗≫ 𝟙 (A ⊗ A) =
      foot (A ⊗ S) ≫ (A ⊗ S) ◁ comm A S ≫ (α_ A S (S ⊗ A)).hom ≫ A ◁ (α_ S S A).inv ≫
        A ◁ (ε_ S S ▷ A ≫ (λ_ A).hom) := by
    monoidal
  refine e.trans (congrArg (foot (A ⊗ S) ≫ ·) ?_)
  change left _ (plain _) ≫ plain _ ≫ left _ (plain _) ≫ left _ (right (plain _) _ ≫ plain _) =
    plain _
  rw [right_plain, left_plain, left_plain, plain_comp_plain, left_plain]
  simp only [plain_comp_plain]
  refine congrArg plain ?_
  rw [innerCap, whisker_assoc, ← maxima_one]
  simp [Presented.associator_eq, Presented.leftUnitor_eq]
  rfl

/-- Changing the order of two bundles twice is the identity. -/
theorem comm_comm (A B : Handled) : comm A B ≫ comm B A = 𝟙 (A ⊗ B) := by
  change plain _ ≫ plain _ = _
  rw [plain_comp_plain, eqToHom_trans]
  rfl

/-- A dotted unknot around two bundles slides off the second one when that fills another one. -/
theorem ring_slideOff (A B : Handled) : A ◁ ring B ≫ ring (A ⊗ B) = (ring A ⊗ₘ ring B) := by
  have h := homMk_eq_of_rel (Move.slideOff A.obj.rank B.obj.rank)
  simp only [homMk_post, homMk_attach, plain_comp, plain_whiskerLeft, plain_whiskerRight,
    plain_associator_hom, plain_associator_inv, plain_leftUnitor_hom, plain_braiding_hom] at h
  rw [ring_tensor]
  exact Feet.ringOf_slideOff_of_braiding (foot A) (foot B) (foot (B ⊗ A)) (comm_comm A B) h

/-- The curl on the left, written with associators and unitors. -/
theorem curlLeft_explicit {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {X : C}
    [ExactPairing X X] : Curl.curlLeft X =
      (λ_ X).inv ≫ η_ X X ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
        ε_ X X ▷ X ≫ (λ_ X).hom := by
  rw [Curl.curlLeft]
  monoidal

/-- The full twist of a bundle is the curl of the bundle among tangles with standing handles. -/
theorem plain_curl (n : ℕ) : (plain (curl n) : (.mk _ : Handled) ⟶ .mk _) =
    Curl.curlRight (.mk (bundle n) : Handled) := by
  rw [curl, Curl.curlRight, curl_eq, curl_eq]
  simp only [plain_comp, plain_whiskerLeft, plain_whiskerRight,
    plain_associator_hom, plain_associator_inv, plain_braiding_hom]
  rfl

/-- A curl may change sides. -/
theorem curlRight_eq_curlLeft :
    Curl.curlRight (.mk (bundle 1) : Handled) = Curl.curlLeft (.mk (bundle 1) : Handled) := by
  let := pairing 1
  rw [← plain_curl, show curl 1 = Curl.curlRight (bundle 1) from rfl,
    Undotted.curlRight_eq_curlLeft, curlLeft_explicit, curlLeft_explicit]
  simp only [plain_comp, plain_whiskerLeft, plain_whiskerRight,
    plain_associator_hom, plain_associator_inv, plain_leftUnitor_hom, plain_braiding_hom]
  rfl

/-- Dotted unknots move along nested maxima. -/
theorem ring_turn (A : Handled) : ring A ▷ A ≫ ε_ A A = A ◁ ring A ≫ ε_ A A := by
  refine Feet.ring_turn curlRight_eq_curlLeft ring ring_slideOff ?_ ?_ ?_ ?_ circle_ring
  · exact fun A B => ring_comp_plain (β_ A.obj B.obj).hom
  · have h := ring_comp_plain
      ((α_ (bundle 1) A.obj A.obj).hom ≫ bundle 1 ◁ maxima A.obj.rank ≫ (ρ_ (bundle 1)).hom)
    simp only [plain_comp, plain_whiskerLeft, plain_associator_hom] at h
    exact h
  · exact ring_comp_plain (ρ_ (bundle 1)).hom
  · rw [← plain_curl]
    exact ring_comp_plain _

/-- A full twist of a bundle which fills a dotted unknot disappears. -/
theorem ring_comp_curl (n : ℕ) :
    ring (.mk (bundle n)) ≫ plain (curl n) = ring (.mk (bundle n)) := by
  rw [ring, Feet.ringOf_comp_end]
  have h := homMk_eq_of_rel (Move.turn n)
  rw [homMk_post, plain_whiskerLeft] at h
  exact congrArg _ h

/-- A negative full twist of a bundle which fills a dotted unknot disappears. -/
theorem ring_comp_curlInv (n : ℕ) :
    ring (.mk (bundle n)) ≫ plain (curlInv n) = ring (.mk (bundle n)) := by
  nth_rewrite 1 [← ring_comp_curl]
  rw [Category.assoc, plain_comp_plain, curl_comp_curlInv, plain_id, Category.comp_id]

/-- A strand in front of a bundle which fills a dotted unknot goes behind it. -/
theorem ring_pass (A : Handled) :
    (.mk (bundle 1) : Handled) ◁ ring A ≫ (β_ (.mk (bundle 1)) A).hom =
      (.mk (bundle 1) : Handled) ◁ ring A ≫ (β_ A (.mk (bundle 1))).inv := by
  have h := homMk_eq_of_rel (Move.passRight A.obj.rank)
  simp only [homMk_post, homMk_attach, plain_comp, plain_whiskerLeft, plain_whiskerRight,
    plain_associator_hom, plain_associator_inv, plain_braiding_hom, plain_braiding_inv] at h
  rw [← minima_one] at h
  have h' := Feet.ringOf_whiskerRight_comp (S := .mk (bundle 1)) (foot A) h
  change ring A ▷ _ ≫ (β_ A (.mk (bundle 1))).hom = ring A ▷ _ ≫ (β_ (.mk (bundle 1)) A).inv at h'
  rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_inv_naturality_right,
    Iso.eq_inv_comp, ← BraidedCategory.braiding_naturality_right,
    ← BraidedCategory.braiding_naturality_left_assoc, reassoc_of% h', Iso.inv_hom_id,
    Category.comp_id]

end Handled

end FurtherNotions.KirbyHandles
