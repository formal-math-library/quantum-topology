/-
Dotted unknots in the category presented by the local moves.
-/
import Canon.Lemmas.FurtherNotions.KirbyLocal.Moves
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Dotted unknots up to local moves

Minima, maxima and crossings pass through a dotted unknot around the strands, with any further
strands to either side.

## Main definitions

* `FurtherNotions.KirbyLocal.Local.ringAt`: the dotted unknot around a bundle.
* `FurtherNotions.KirbyLocal.Local.IsRingNatural`: morphisms passing through dotted unknots.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyLocal.Local

open Kirby PROB PROB.Presented

/-- Diagrams related by a local move have the same class. -/
theorem classOf_sound {a b : ℕ} {f g : KirbyDiagram a b} (h : LocalMove f g) :
    classOf f = classOf g :=
  homMk_sound (Congr.rel (Relation.of h))

/-- The class of two stacked diagrams is the composite of their classes. -/
theorem classOf_comp {a b c : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c) :
    classOf (f.comp g) = classOf f ≫ classOf g :=
  rfl

/-- The class of straight strands between two equal numbers of ends is the identification of these
numbers. -/
theorem classOf_strands {a b : ℕ} (h : a = b) :
    classOf (KirbyDiagram.strands h) = eqToHom (congrArg mk h) := by
  subst h
  rfl

/-- One strand. -/
abbrev strand : Local :=
  mk 1

/-- The dotted unknot around a bundle. -/
def ringAt (A : Local) : A ⟶ A :=
  classOf (.ring A.rank)

/-- The maximum of one strand. -/
def capOne : strand ⊗ strand ⟶ 𝟙_ Local :=
  classOf .cap

/-- The minimum of one strand. -/
def cupOne : 𝟙_ Local ⟶ strand ⊗ strand :=
  classOf .cup

/-- The pairing of one strand with itself. -/
@[instance_reducible]
def strandPairing : ExactPairing strand strand where
  coevaluation' := cupOne
  evaluation' := capOne
  coevaluation_evaluation' := by
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact classOf_sound .zigzag_right
  evaluation_coevaluation' := by
    simp only [associator_eq, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact classOf_sound .zigzag_left

/-- A morphism passes every dotted unknot around it and further strands. -/
def IsRingNatural {A B : Local} (f : A ⟶ B) : Prop :=
  ∀ L M : Local, ringAt ((L ⊗ A) ⊗ M) ≫ (L ◁ f) ▷ M = (L ◁ f) ▷ M ≫ ringAt ((L ⊗ B) ⊗ M)

/-- The identification of two equal bundles passes through dotted unknots around it and further
strands. -/
theorem isRingNatural_eqToHom {A B : Local} (h : A = B) : IsRingNatural (eqToHom h) := by
  subst h
  intro L M
  simp

/-- A composite of two morphisms which pass through dotted unknots passes through them too. -/
theorem IsRingNatural.comp {A B D : Local} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsRingNatural f) (hg : IsRingNatural g) : IsRingNatural (f ≫ g) := by
  intro L M
  rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, ← Category.assoc, hf L M,
    Category.assoc, hg L M, Category.assoc]

/-- Rebracketing a bundle does not matter to the dotted unknots around it. -/
theorem ringAt_conj {A B : Local} (e : A ≅ B) (h : A = B) (he : e = eqToIso h) :
    ringAt A = e.hom ≫ ringAt B ≫ e.inv := by
  subst he h
  simp

/-- A morphism which passes through dotted unknots still does so with further strands on its
left. -/
theorem IsRingNatural.whiskerLeft {A B : Local} {f : A ⟶ B} (hf : IsRingNatural f) (P : Local) :
    IsRingNatural (P ◁ f) := by
  intro L M
  have h : ∀ D : Local, ringAt ((L ⊗ (P ⊗ D)) ⊗ M) = (α_ L P D).inv ▷ M ≫
      ringAt (((L ⊗ P) ⊗ D) ⊗ M) ≫ (α_ L P D).hom ▷ M := fun D =>
    ringAt_conj (whiskerRightIso (α_ L P D).symm M)
      (congrArg (· ⊗ M) (congrArg mk (Nat.add_assoc _ _ _).symm)) (by
        rw [associator_eq]
        ext
        simp [eqToHom_whiskerRight])
  rw [h, h]
  have h' := hf (L ⊗ P) M
  have e : (L ◁ P ◁ f) ▷ M = (α_ L P A).inv ▷ M ≫ ((L ⊗ P) ◁ f) ▷ M ≫ (α_ L P B).hom ▷ M := by
    simp
  rw [e]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, reassoc_of% h']

/-- A morphism which passes through dotted unknots still does so with further strands on its
right. -/
theorem IsRingNatural.whiskerRight {A B : Local} {f : A ⟶ B} (hf : IsRingNatural f) (P : Local) :
    IsRingNatural (f ▷ P) := by
  intro L M
  let e : ∀ D : Local, (L ⊗ (D ⊗ P)) ⊗ M ≅ (L ⊗ D) ⊗ (P ⊗ M) := fun D =>
    whiskerRightIso (α_ L D P).symm M ≪≫ α_ (L ⊗ D) P M
  have h : ∀ D : Local, ringAt ((L ⊗ (D ⊗ P)) ⊗ M) = (e D).hom ≫
      ringAt ((L ⊗ D) ⊗ (P ⊗ M)) ≫ (e D).inv := fun D =>
    ringAt_conj (e D) (congrArg mk (show L.rank + (D.rank + P.rank) + M.rank =
      L.rank + D.rank + (P.rank + M.rank) by omega)) (by
        ext
        simp [e, associator_eq, eqToHom_whiskerRight])
  rw [h, h]
  have h' := hf L (P ⊗ M)
  have e' : (L ◁ f ▷ P) ▷ M = (e A).hom ≫ (L ◁ f) ▷ (P ⊗ M) ≫ (e B).inv := by
    simp [e]
  rw [e']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h']

/-- The maximum of one strand passes through dotted unknots. -/
theorem isRingNatural_capOne : IsRingNatural capOne := fun L M =>
  classOf_sound (.ring_push_cap L.rank M.rank)

/-- The crossing of two strands passes through dotted unknots. -/
theorem isRingNatural_braiding_strand : IsRingNatural (β_ strand strand).hom := fun L M =>
  classOf_sound (.ring_crossing L.rank M.rank)

/-- Rebracketing three bundles passes through dotted unknots. -/
theorem isRingNatural_associator (A B D : Local) : IsRingNatural (α_ A B D).hom := by
  rw [associator_eq, eqToIso.hom]
  exact isRingNatural_eqToHom _

/-- Rebracketing three bundles in the other direction passes through dotted unknots. -/
theorem isRingNatural_associator_inv (A B D : Local) : IsRingNatural (α_ A B D).inv := by
  rw [associator_eq, eqToIso.inv]
  exact isRingNatural_eqToHom _

/-- Dropping an empty bundle on the left passes through dotted unknots. -/
theorem isRingNatural_leftUnitor (A : Local) : IsRingNatural (λ_ A).hom := by
  rw [leftUnitor_eq, eqToIso.hom]
  exact isRingNatural_eqToHom _

/-- Crossings of bundles with one strand pass dotted unknots. -/
theorem isRingNatural_braiding_bundle_strand (n : ℕ) :
    IsRingNatural (β_ (mk n : Local) strand).hom := by
  induction n with
  | zero =>
    change IsRingNatural (β_ (𝟙_ Local) strand).hom
    rw [braiding_tensorUnit_left, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    exact isRingNatural_eqToHom _
  | succ n ih =>
    change IsRingNatural (β_ ((mk n : Local) ⊗ strand) strand).hom
    rw [BraidedCategory.braiding_tensor_left_hom]
    exact (isRingNatural_associator _ _ _).comp ((isRingNatural_braiding_strand.whiskerLeft _).comp
      ((isRingNatural_associator_inv _ _ _).comp ((ih.whiskerRight _).comp
        (isRingNatural_associator _ _ _))))

/-- Crossings of bundles pass dotted unknots. -/
theorem isRingNatural_braiding (A B : Local) : IsRingNatural (β_ A B).hom := by
  obtain ⟨n⟩ := B
  induction n with
  | zero =>
    change IsRingNatural (β_ A (𝟙_ Local)).hom
    rw [braiding_tensorUnit_right, leftUnitor_eq, rightUnitor_eq, eqToIso.hom, eqToIso.inv,
      eqToHom_trans]
    exact isRingNatural_eqToHom _
  | succ n ih =>
    change IsRingNatural (β_ A ((mk n : Local) ⊗ strand)).hom
    rw [BraidedCategory.braiding_tensor_right_hom]
    exact (isRingNatural_associator_inv _ _ _).comp ((ih.whiskerRight _).comp
      ((isRingNatural_associator _ _ _).comp
        (((isRingNatural_braiding_bundle_strand _).whiskerLeft _).comp
          (isRingNatural_associator_inv _ _ _))))

end FurtherNotions.KirbyLocal.Local
