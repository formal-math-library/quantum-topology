import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Pivotal.FullTwist
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.TensorCat.ExactPairing

/-!
# Endomorphisms that unwind the double braiding of a pairing

An endomorphism `r` of `X` unwinds an exact pairing `(X, X')` of a braided category when the
evaluation absorbs `r` followed by the double braiding.  The square of a ribbon twist does this.
There is exactly one such endomorphism, it is invertible, and it does not depend on the dual.

## Main definitions

* `HigherFusion.Unwinds X X' r`: `r` unwinds the pairing `(X, X')`.

## Main results

* `HigherFusion.exists_unwinds`, `HigherFusion.Unwinds.unique`: existence and uniqueness.
* `HigherFusion.Unwinds.swap`, `HigherFusion.Unwinds.tensor`, `HigherFusion.unwinds_unit`:
  behaviour under duals and tensor products.
* `HigherFusion.Unwinds.of_splitMono`, `HigherFusion.Unwinds.map`,
  `HigherFusion.Unwinds.of_map`: behaviour under retracts and braided functors.
-/

open CategoryTheory MonoidalCategory

universe v' u' v u

namespace HigherFusion

open Pivotal (monodromy monodromy_naturality_left monodromy_naturality_right)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The evaluation of `(X, X')` absorbs `r` followed by the double braiding. -/
def Unwinds (X X' : C) [ExactPairing X X'] (r : X ⟶ X) : Prop :=
  X' ◁ r ≫ monodromy X' X ≫ ε_ X X' = ε_ X X'

/-- Every exact pairing is unwound by an automorphism. -/
theorem exists_unwinds (X X' : C) [p : ExactPairing X X'] :
    ∃ r : X ≅ X, Unwinds X X' r.hom := by
  refine ⟨leftDualIso p (@BraidedCategory.exactPairing_swap C _ _ _ X' X
      (BraidedCategory.exactPairing_swap X X')), ?_⟩
  have h := @leftAdjointMate_comp_evaluation C _ _ X' X'
    (@HasLeftDual.mk C _ _ X' X (@BraidedCategory.exactPairing_swap C _ _ _ X' X
      (BraidedCategory.exactPairing_swap X X')))
    (@HasLeftDual.mk C _ _ X' X p) (𝟙 X')
  rw [id_whiskerRight, Category.id_comp] at h
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans h

/-- A pairing is unwound by only one endomorphism. -/
theorem Unwinds.unique {X X' : C} [ExactPairing X X'] {r r' : X ⟶ X} (h : Unwinds X X' r)
    (h' : Unwinds X X' r') : r = r' := by
  obtain ⟨s, hs⟩ := exists_unwinds X X'
  have key : ∀ r : X ⟶ X, Unwinds X X' r → r ≫ s.inv = 𝟙 X := fun r hr => by
    refine Pivotal.RigidDuals.eq_of_whiskerLeft_comp_evaluation_eq (B := X') ?_
    have e : X' ◁ s.inv ≫ ε_ X X' = monodromy X' X ≫ ε_ X X' := by
      conv_lhs => rw [← hs]
      rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id]
      simp
    rw [whiskerLeft_comp, Category.assoc, e, hr]
    simp
  rw [← cancel_mono s.inv, key r h, key r' h']

/-- Whether a pairing is unwound does not depend on the dual. -/
theorem Unwinds.congr {X X' X'' : C} [p : ExactPairing X X'] [p' : ExactPairing X X'']
    {r : X ⟶ X} (h : Unwinds X X'' r) : Unwinds X X' r := by
  have e := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation p p'
  unfold Unwinds at h ⊢
  rw [← e, ← reassoc_of% monodromy_naturality_left (rightDualIso p p').hom X,
    whisker_exchange_assoc, h]

/-- The coevaluation absorbs an automorphism that unwinds the pairing. -/
theorem Unwinds.coevaluation {X X' : C} [p : ExactPairing X X'] {r : X ⟶ X}
    (h : Unwinds X X' r) : η_ X X' ≫ r ▷ X' ≫ monodromy X X' = η_ X X' := by
  obtain ⟨s, hs⟩ := exists_unwinds X X'
  obtain rfl : r = s.hom := h.unique hs
  have hc := ExactPairing.coevaluation_eq_of_evaluation_eq
    (@exactPairingCongrLeft C _ _ X X X' (@BraidedCategory.exactPairing_swap C _ _ _ X' X
      (BraidedCategory.exactPairing_swap X X')) s) p ?_
  · change ((η_ X X' ≫ (β_ X' X).inv) ≫ (β_ X X').inv) ≫ s.inv ▷ X' = η_ X X' at hc
    conv_lhs => rw [← hc]
    simp [monodromy]
  · exact (congrArg (X' ◁ s.hom ≫ ·) (Category.assoc _ _ _).symm).trans hs

/-- The dual of an endomorphism that unwinds a pairing unwinds the swapped one. -/
theorem Unwinds.swap {X X' : C} [ExactPairing X X'] {r : X ⟶ X} {r' : X' ⟶ X'}
    (h : Unwinds X X' r) (hr : r' ▷ X ≫ ε_ X X' = X' ◁ r ≫ ε_ X X') :
    letI := BraidedCategory.exactPairing_swap X X'
    Unwinds X' X r' := by
  change X ◁ r' ≫ monodromy X X' ≫ (β_ X X').hom ≫ ε_ X X' = (β_ X X').hom ≫ ε_ X X'
  rw [← reassoc_of% Pivotal.braiding_comp_monodromy X X',
    BraidedCategory.braiding_naturality_right_assoc,
    reassoc_of% monodromy_naturality_left r' X, hr, ← reassoc_of%
      monodromy_naturality_right X' r, h]

/-- The identity unwinds a pairing of the unit. -/
theorem unwinds_unit (Y : C) [ExactPairing (𝟙_ C) Y] : Unwinds (𝟙_ C) Y (𝟙 _) := by
  simp [Unwinds, monodromy]

/-- The nested swapped evaluations of two pairings, crossed the inverse way, are the evaluation
of their tensor product crossed the inverse way after the double braiding. -/
theorem monodromy_comp_braiding_inv_comp_tensor_evaluation (X X' Y Y' : C) [ExactPairing X X']
    [ExactPairing Y Y'] :
    ((β_ Y X).inv ≫ (β_ X Y).inv) ▷ (Y' ⊗ X') ≫ (β_ (Y' ⊗ X') (X ⊗ Y)).inv ≫
        ε_ (X ⊗ Y) (Y' ⊗ X') =
      𝟙 _ ⊗≫ X ◁ ((β_ Y' Y).inv ≫ ε_ Y Y') ▷ X' ⊗≫ ((β_ X' X).inv ≫ ε_ X X') :=
  @CategoryTheory.RibbonCategory.doubleBraiding_braiding_tensor_evaluation C _ _
    (reverseBraiding C) X Y X' Y' _ _

/-- The balanced square of a tensor product unwinds the tensor product of the pairings. -/
theorem Unwinds.tensor {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y'] {r : X ⟶ X}
    {s : Y ⟶ Y} (hr : Unwinds X X' r) (hs : Unwinds Y Y' s) :
    Unwinds (X ⊗ Y) (Y' ⊗ X') (monodromy X Y ≫ monodromy X Y ≫ (r ⊗ₘ s)) := by
  have swapped : ∀ {A A' : C} [ExactPairing A A'] {q : A ⟶ A}, Unwinds A A' q →
      q ▷ A' ≫ (β_ A A').hom ≫ ε_ A A' = (β_ A' A).inv ≫ ε_ A A' := by
    intro A A' _ q hq
    rw [BraidedCategory.braiding_naturality_left_assoc]
    conv_rhs => rw [← hq, reassoc_of% monodromy_naturality_right]
    simp [monodromy]
  have hm : monodromy X Y ≫ (r ⊗ₘ s) = (r ⊗ₘ s) ≫ monodromy X Y := by
    rw [tensorHom_def, Category.assoc, monodromy_naturality_right, ← Category.assoc,
      ← Category.assoc, monodromy_naturality_left]
  let T := Y' ⊗ X'
  -- the nest of the swapped evaluations after `r` and `s` is the one crossed the inverse way
  have hN : (r ⊗ₘ s) ▷ T ≫
      (𝟙 _ ⊗≫ X ◁ ((β_ Y Y').hom ≫ ε_ Y Y') ▷ X' ⊗≫ ((β_ X X').hom ≫ ε_ X X')) =
      𝟙 _ ⊗≫ X ◁ ((β_ Y' Y).inv ≫ ε_ Y Y') ▷ X' ⊗≫ ((β_ X' X).inv ≫ ε_ X X') := by
    calc
      _ = 𝟙 _ ⊗≫ (r ▷ ((Y ⊗ Y') ⊗ X') ≫
            X ◁ (s ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y') ▷ X') ⊗≫
            ((β_ X X').hom ≫ ε_ X X') := by
        rw [tensorHom_def]
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (s ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y') ▷ X' ⊗≫
            (r ▷ X' ≫ (β_ X X').hom ≫ ε_ X X') := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by rw [swapped hr, swapped hs]
  rw [← RibbonCategory.doubleBraiding_braiding_tensor_evaluation,
    ← monodromy_comp_braiding_inv_comp_tensor_evaluation, ← comp_whiskerRight_assoc] at hN
  have hN' : (monodromy X Y ≫ monodromy X Y ≫ (r ⊗ₘ s)) ▷ T ≫ (β_ (X ⊗ Y) T).hom ≫
      ε_ (X ⊗ Y) T = (β_ T (X ⊗ Y)).inv ≫ ε_ (X ⊗ Y) T := by
    have e : monodromy X Y ≫ monodromy X Y ≫ (r ⊗ₘ s) =
        monodromy X Y ≫ ((r ⊗ₘ s) ≫ monodromy X Y) := by rw [hm]
    rw [e, comp_whiskerRight, Category.assoc]
    refine (congrArg (monodromy X Y ▷ T ≫ ·) hN).trans ?_
    rw [← comp_whiskerRight_assoc]
    simp only [monodromy, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
    rfl
  change T ◁ _ ≫ monodromy T (X ⊗ Y) ≫ ε_ (X ⊗ Y) T = _
  rw [reassoc_of% monodromy_naturality_right, monodromy, Category.assoc,
    ← BraidedCategory.braiding_naturality_left_assoc, hN', Iso.hom_inv_id_assoc]

/-- A retract of an object inherits an endomorphism that unwinds its pairing. -/
theorem Unwinds.of_splitMono {X Y : C} [HasRightDual X] [HasRightDual Y] {i : X ⟶ Y}
    {p : Y ⟶ X} (hi : i ≫ p = 𝟙 X) {r : Y ⟶ Y} (h : Unwinds Y Yᘁ r) {s : X ⟶ X}
    (hs : s ≫ i = i ≫ r) : Unwinds X Xᘁ s := by
  have hsplit : pᘁ ≫ iᘁ = 𝟙 (Xᘁ) := by rw [← comp_rightAdjointMate, hi, rightAdjointMate_id]
  have key : iᘁ ▷ X ≫ Xᘁ ◁ s ≫ monodromy Xᘁ X ≫ ε_ X Xᘁ = iᘁ ▷ X ≫ ε_ X Xᘁ := by
    rw [← whisker_exchange_assoc, reassoc_of% monodromy_naturality_left (iᘁ) X,
      rightAdjointMate_comp_evaluation, ← reassoc_of% monodromy_naturality_right Yᘁ i,
      ← whiskerLeft_comp_assoc, hs, whiskerLeft_comp_assoc, h]
  have h' := congrArg (pᘁ ▷ X ≫ ·) key
  simp only [← comp_whiskerRight_assoc, hsplit, id_whiskerRight, Category.id_comp] at h'
  exact h'

section Map

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
  [F.Braided]

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The image of the absorbed evaluation. -/
theorem whiskerLeft_monodromy_map_evaluation (X X' : C) [ExactPairing X X'] (r : X ⟶ X) :
    F.obj X' ◁ F.map r ≫ monodromy (F.obj X') (F.obj X) ≫ μ F X' X ≫ F.map (ε_ X X') ≫ η F =
      μ F X' X ≫ F.map (X' ◁ r ≫ monodromy X' X ≫ ε_ X X') ≫ η F := by
  simp only [monodromy, Category.assoc, Functor.map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxBraided.braided_assoc,
    Functor.LaxBraided.braided_assoc]

/-- A braided functor carries unwound pairings to unwound pairings. -/
theorem Unwinds.map {X X' : C} [ExactPairing X X'] {r : X ⟶ X} (h : Unwinds X X' r) :
    letI := Functor.Monoidal.mapExactPairing F X X'
    Unwinds (F.obj X) (F.obj X') (F.map r) :=
  (whiskerLeft_monodromy_map_evaluation F X X' r).trans (by rw [h]; rfl)

/-- A faithful braided functor reflects unwound pairings. -/
theorem Unwinds.of_map [F.Faithful] {X X' : C} [ExactPairing X X'] {r : X ⟶ X}
    (h : letI := Functor.Monoidal.mapExactPairing F X X'
      Unwinds (F.obj X) (F.obj X') (F.map r)) : Unwinds X X' r := by
  refine F.map_injective ?_
  have e := (whiskerLeft_monodromy_map_evaluation F X X' r).symm.trans h
  change _ = μ F X' X ≫ F.map (ε_ X X') ≫ η F at e
  exact (cancel_mono (η F)).1 ((cancel_epi (μ F X' X)).1 (by simpa only [Category.assoc] using e))

end Map

end HigherFusion
