import Canon.Lemmas.CategoryTheory.TypeFamilyBaseChange
import Canon.Lemmas.InfinityCat.AdjointableBaseChange
import Canon.Lemmas.InfinityCat.LeftAdjointableSquare
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve

/-!
# A square that is left adjointable for one filling and not for another

The underlying set of a set with an involution, taken twice, gives a square of categories that
commutes on the nose.  The left adjoints of its two sides are the free set with an involution and
the sum of two sets.  Filled by the identity the square is not left adjointable; filled by the
involution on the second of the two sets it is.

## Main results

* `LanglandsSpectral.InvolutiveSet.not_isLeftAdjointable`
* `LanglandsSpectral.InvolutiveSet.exists_isLeftAdjointable`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open CategoryTheory.TypeFamily InfinityCat.OrdinaryMonads

namespace LanglandsSpectral

/-- The sets with an involution. -/
structure InvolutiveSet where
  /-- The underlying set. -/
  carrier : Type
  /-- The involution. -/
  flip : carrier → carrier
  /-- Applied twice the involution is the identity. -/
  flip_flip : ∀ x, flip (flip x) = x

namespace InvolutiveSet

attribute [local instance] TwoCells.homCategoryQCat

/-- The maps that commute with the involutions. -/
instance : Category InvolutiveSet where
  Hom X Y := {f : X.carrier → Y.carrier // ∀ x, f (X.flip x) = Y.flip (f x)}
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun x => (congrArg g.1 (f.2 x)).trans (g.2 (f.1 x))⟩

/-- The underlying set, as a family over the point. -/
def forget : InvolutiveSet ⥤ (PUnit.{1} → Type) where
  obj X _ := X.carrier
  map f _ := ↾f.1

/-- The free set with an involution: two copies of a set, which the involution exchanges. -/
def free : (PUnit.{1} → Type) ⥤ InvolutiveSet where
  obj M := ⟨Bool × M PUnit.unit, fun p => (!p.1, p.2), fun p => by simp⟩
  map φ := ⟨fun p => (p.1, φ PUnit.unit p.2), fun _ => rfl⟩

/-- The free set with an involution is left adjoint to the underlying set. -/
def adjunction : free ⊣ forget :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ X =>
        { toFun := fun f _ => ↾fun m => f.1 (false, m)
          invFun := fun g => ⟨fun p => bif p.1 then X.flip (g PUnit.unit p.2) else g PUnit.unit p.2,
            fun ⟨i, _⟩ => match i with
              | false => rfl
              | true => (X.flip_flip _).symm⟩
          left_inv := fun f => Subtype.ext (funext fun ⟨i, m⟩ => match i with
            | false => rfl
            | true => (f.2 (false, m)).symm)
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- A set taken twice. -/
abbrev twice : (PUnit.{1} → Type) ⥤ (Bool → Type) := pullback fun _ => PUnit.unit

/-- The involution on the second of two copies of the underlying set. -/
def flipSecond : forget ⋙ twice ⟶ forget ⋙ twice where
  app X i := ↾fun x => bif i then X.flip x else x
  naturality _ _ f := by
    ext i x
    cases i
    · rfl
    · exact (f.2 x).symm

/-- A filling of the square at an index, as an endomorphism of the underlying set. -/
def endo (β : forget ⋙ twice ⟶ forget ⋙ twice) (i : Bool) (X : InvolutiveSet) (x : X.carrier) :
    X.carrier :=
  β.app X i x

/-- These endomorphisms commute with all maps of sets with an involution. -/
theorem endo_apply (β : forget ⋙ twice ⟶ forget ⋙ twice) (i : Bool) {X Y : InvolutiveSet}
    (f : X ⟶ Y) (x : X.carrier) : endo β i Y (f.1 x) = f.1 (endo β i X x) :=
  ConcreteCategory.congr_hom (congrFun (β.naturality f) i) x

/-- The mate of a filling of the square. -/
def mate (β : forget ⋙ twice ⟶ forget ⋙ twice) :
    twice ⋙ sum (fun _ : Bool => PUnit.unit.{1}) ⟶ free ⋙ forget where
  app M _ := ↾fun p => endo β p.1 (free.obj M) (false, p.2)
  naturality _ _ φ := by
    ext y p
    exact endo_apply β p.1 (free.map φ) (false, p.2)

/-- The mate has the filling as its exchange map. -/
theorem isExchangeMap_mate (β : forget ⋙ twice ⟶ forget ⋙ twice) :
    IsExchangeMap (nerveQCatAdjunction adjunction)
      (nerveQCatAdjunction (sumAdjunction fun _ : Bool => PUnit.unit.{1})) (nerveQCatMap twice)
      (nerveQCatMap forget) (nerveHomotopy (mate β)) (nerveHomotopy β) := by
  refine ⟨ι₀_nerveHomotopy (mate β), ι₁_nerveHomotopy (mate β), ι₀_nerveHomotopy β,
    ι₁_nerveHomotopy β, nervePrism (Functor.whiskerLeft forget (mate β))
      (Functor.whiskerRight adjunction.counit forget),
    nervePrism (Functor.whiskerRight β (sum fun _ : Bool => PUnit.unit.{1}))
      (Functor.whiskerLeft forget (sumAdjunction fun _ : Bool => PUnit.unit.{1}).counit),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (δ_two_nervePrism _ _).trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
  · exact (δ_zero_nervePrism _ _).trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
  · exact (δ_two_nervePrism _ _).trans (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
  · exact (δ_zero_nervePrism _ _).trans (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
  · refine (δ_one_nervePrism _ _).trans (Eq.trans ?_ (δ_one_nervePrism _ _).symm)
    refine congrArg nerveHomotopy ?_
    ext X y p
    exact (endo_apply β p.1 (adjunction.counit.app X) (false, p.2)).symm

/-- The square of the underlying sets, with some filling, satisfies base change exactly if its mate
is invertible at every set. -/
theorem satisfiesLeftBaseChange_iff (β : forget ⋙ twice ⟶ forget ⋙ twice) :
    SatisfiesLeftBaseChange (nerveQCatAdjunction adjunction)
        (nerveQCatAdjunction (sumAdjunction fun _ : Bool => PUnit.unit.{1})) (nerveQCatMap twice)
        (nerveQCatMap forget) (nerveHomotopy β) ↔
      ∀ M, IsIso ((mate β).app M) :=
  (satisfiesLeftBaseChange_iff_of_isExchangeMap (isExchangeMap_mate β)).trans
    (isInvertibleTransformation_nerveHomotopy_iff _)

/-- **Filled by the identity the square is not left adjointable**: its mate carries both copies of a
set to the first. -/
theorem not_isLeftAdjointable :
    ¬ IsLeftAdjointable (eqToIso (rfl : nerveQCatMap forget ≫ nerveQCatMap twice = _)) := by
  intro H
  have h := (Adjunction.isLeftAdjointable_eqToIso_iff (nerveQCatAdjunction adjunction)
    (nerveQCatAdjunction (sumAdjunction fun _ : Bool => PUnit.unit.{1})) rfl).1 H
  have hβ : fst (nerve InvolutiveSet) Δ[1] ≫ nerveMap (forget ⋙ twice) =
      nerveHomotopy (𝟙 (forget ⋙ twice)) := (nerveHomotopy_id _).symm
  have hi := (isIso_iff_bijective _).1 ((isIso_pi_iff _).1
    ((satisfiesLeftBaseChange_iff _).1 (hβ ▸ h) fun _ => PUnit.{1}) PUnit.unit)
  obtain ⟨p, hp⟩ := hi.2 ((true, PUnit.unit) : Bool × PUnit.{1})
  exact Bool.false_ne_true (congrArg Prod.fst hp)

/-- Applying the involution twice to the second copy does nothing. -/
theorem flipSecond_comp_flipSecond : flipSecond ≫ flipSecond = 𝟙 _ := by
  ext X i x
  cases i
  · rfl
  · exact X.flip_flip x

instance : IsIso flipSecond :=
  ⟨flipSecond, flipSecond_comp_flipSecond, flipSecond_comp_flipSecond⟩

/-- The mate of the involution on the second copy carries the two copies of a set to the two. -/
instance (M : PUnit.{1} → Type) : IsIso ((mate flipSecond).app M) := by
  refine (isIso_pi_iff _).2 fun y => (isIso_iff_bijective _).2 ⟨?_, fun ⟨i, m⟩ => ?_⟩
  · rintro ⟨⟨i, _⟩, m⟩ ⟨⟨j, _⟩, n⟩ h
    cases i <;> cases j <;> cases h <;> rfl
  · exact ⟨⟨⟨i, rfl⟩, m⟩, by cases i <;> rfl⟩

/-- **Filled by the involution on the second copy the square is left adjointable.** -/
theorem exists_isLeftAdjointable :
    ∃ α : nerveQCatMap forget ≫ nerveQCatMap twice ≅ nerveQCatMap forget ≫ nerveQCatMap twice,
      IsLeftAdjointable α := by
  have h := TwoCells.isIso_twoCell (f := nerveQCatMap forget ≫ nerveQCatMap twice)
    (g := nerveQCatMap forget ≫ nerveQCatMap twice) (nerveHomotopy flipSecond)
    (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _)
    ((isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ => inferInstance)
  exact ⟨@asIso _ _ _ _ _ h, (Adjunction.isLeftAdjointable_iff (nerveQCatAdjunction adjunction)
    (nerveQCatAdjunction (sumAdjunction fun _ : Bool => PUnit.unit.{1})) _ _ rfl).2
      ((satisfiesLeftBaseChange_iff flipSecond).2 fun _ => inferInstance)⟩

end InvolutiveSet

end LanglandsSpectral
