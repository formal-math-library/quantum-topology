/-
The two sides of the linear Gray category of pairs.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Gray

/-!
# The sides of a relation

The linear Gray category of a relation maps to both sides of the relation.

## Main definitions

* `GrayRelation.fstFunctor R`, `GrayRelation.sndFunctor R`: the strict functors to the two sides.

## Main results

* `GrayRelation.isWeakEquivalence_fstFunctor`, `GrayRelation.isWeakEquivalence_sndFunctor`: when
  they are weak equivalences.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open PairPredicates
open GrayCategories (mkTwoFun heq_functor)

variable {k : Type w} [Field k] {ι : Type} {X Y : LinearGrayCat.{w, u} k ι} {i j : ι}

namespace GrayRelation

variable (R : GrayRelation X Y)

/-- The strict functor to the first side. -/
def fstFunctor : R.gray ⟶ X where
  obj _ _ := Obj.fst
  fn _ _ := fstFun
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

section

variable {R} {a b : R.pairs i j} {f g : a ⟶ b}

/-- The second member of a pair of 2-morphisms. -/
noncomputable def second (θ : f ⟶ g) : Hom.snd f ⟶ Hom.snd g := (R.exists_two f g θ).choose

/-- It belongs to the first member. -/
theorem two_second (θ : f ⟶ g) : R.two (f := Hom.fst f) (f' := Hom.fst g) θ (second θ) :=
  (R.exists_two f g θ).choose_spec

/-- It is determined by the first member. -/
theorem second_eq {θ : f ⟶ g} {κ : Hom.snd f ⟶ Hom.snd g}
    (h : R.two (f := Hom.fst f) (f' := Hom.fst g) θ κ) : second θ = κ :=
  R.eq_of_two (f := f) (g := g) (two_second θ) h

end

variable {R} in
/-- The second members of pairs, as a strict 2-functor. -/
noncomputable def sndFun : LinearTwoFun (R.pairs i j) (Y.hom i j) Obj.snd :=
  mkTwoFun _ (fun _ _ =>
      { obj := Hom.snd
        map := second
        map_id := fun f => second_eq (R.two_id f)
        map_comp := fun {f g h} η θ => second_eq
          (R.two_comp (f := f) (g := g) (h := h) (two_second η) (two_second θ)) })
    (fun _ _ => ⟨⟨fun {f g _ _} => second_eq (R.two_add (f := f) (g := g) (two_second _)
      (two_second _))⟩, ⟨fun {f g} _ c => second_eq (R.two_smul (f := f) (g := g) c
        (two_second _))⟩⟩) (fun _ => rfl) (fun _ _ => rfl)
    (fun f g g' θ => heq_of_eq (second_eq
      (R.two_whiskerLeft f (g := g) (g' := g') (two_second θ))))
    (fun {_ _ _ f f'} η g => heq_of_eq (second_eq
      (R.two_whiskerRight (f := f) (f' := f') (two_second η) g)))

/-- The strict functor to the second side. -/
noncomputable def sndFunctor : R.gray ⟶ Y where
  obj _ _ := Obj.snd
  fn _ _ := sndFun
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left {_ _ l} a _ _ := heq_functor (B := Y.hom _ l) rfl rfl fun {f g} η =>
    congrArg GrayCategories.cell (second_eq (R.two_left a (f := f) (g := g) (two_second η)))
  fn_right {i _ _} a _ _ := heq_functor (B := Y.hom i _) rfl rfl fun {f g} η =>
    congrArg GrayCategories.cell (second_eq (R.two_right a (f := f) (g := g) (two_second η)))
  fn_interchange f g := heq_of_eq (second_eq (R.two_interchange f g))

/-- The functor to the first side is a weak equivalence if the first members of pairs are all
1-morphisms up to isomorphism, and generate. -/
theorem isWeakEquivalence_fstFunctor
    (h₁ : ∀ {i j : ι} {a b : R.P.Obj i j} (f : a.fst ⟶ b.fst),
      ∃ F : PairPredicates.Hom a b, Nonempty (F.fst ≅ f))
    (h₀ : ∀ i j, (X.hom i j).Generates fun a : R.P.Obj i j => a.fst) :
    R.fstFunctor.IsWeakEquivalence where
  isEquivalence _ _ _ _ :=
    { faithful := ⟨fun h => h⟩
      full := ⟨fun η => ⟨η, rfl⟩⟩
      essSurj := ⟨fun f => h₁ f⟩ }
  generates := h₀

/-- The functor to the second side is a weak equivalence if the second members of pairs are all
1-morphisms up to isomorphism, and generate, and every 2-morphism of the second side belongs to
exactly one pair. -/
theorem isWeakEquivalence_sndFunctor
    (h₂ : ∀ {i j : ι} {a b : R.P.Obj i j} (f g : PairPredicates.Hom a b) (κ : f.snd ⟶ g.snd),
      ∃! θ : f.fst ⟶ g.fst, R.two θ κ)
    (h₁ : ∀ {i j : ι} {a b : R.P.Obj i j} (f : a.snd ⟶ b.snd),
      ∃ F : PairPredicates.Hom a b, Nonempty (F.snd ≅ f))
    (h₀ : ∀ i j, (Y.hom i j).Generates fun a : R.P.Obj i j => a.snd) :
    R.sndFunctor.IsWeakEquivalence where
  isEquivalence _ _ _ _ :=
    { faithful := ⟨fun {f g η η'} e => (h₂ f g (second η)).unique (two_second η)
        ((congrArg (R.two (f := Hom.fst f) (f' := Hom.fst g) η') e).mpr (two_second η'))⟩
      full := ⟨fun {f g} κ => (h₂ f g κ).exists.imp fun _ h => second_eq h⟩
      essSurj := ⟨fun f => h₁ f⟩ }
  generates := h₀

end GrayRelation

end FurtherProofs.MultifusionClassification
