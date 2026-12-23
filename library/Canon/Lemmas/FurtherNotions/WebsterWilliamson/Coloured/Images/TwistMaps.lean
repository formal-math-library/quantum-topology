import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Twists
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedClasses

/-!
# Maps between families of objects with twists and shifts

Let `O b` and `O' b` be objects of an abelian category, for all integers `b`. A map from `O b` to
`O' b` gives a map of the shifted objects `O b [2 b]` and `O' b [2 b]`. An exact functor takes maps
to shifted objects to such maps.

## Main definitions

* `FurtherNotions.WebsterWilliamson.toTwist hs x`: an extension as a map to a shifted object.
* `FurtherNotions.WebsterWilliamson.twistPush r`: a map from the image under an exact functor.

## Main results

* `FurtherNotions.WebsterWilliamson.toTwist_extPush`: exact functors on extensions.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {O O' : ℤ → A} {b s : ℤ} {n : ℕ}

/-- An extension of a member of a family of objects, as a map to the shifted object. -/
def toTwist [HasExt.{w} A] {P : A} (hs : s + n = 2 * b) (x : Ext P (O b) n) :
    ((Plus.singleFunctor A 0).obj P)⟦s⟧ ⟶ twist O b :=
  extShift x hs

/-- The sum of two extensions as a map. -/
theorem toTwist_add [HasExt.{w} A] {P : A} (hs : s + n = 2 * b) (x y : Ext P (O b) n) :
    toTwist hs (x + y) = toTwist hs x + toTwist hs y :=
  extShift_add x y hs

variable {V : A ⥤ B} [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  {M M' : ℤ → B}

/-- A map from the image of a member of a family of objects, with the shifts. -/
def twistPush (r : V.obj (O b) ⟶ M b) : V.mapDerivedPlus.obj (twist O b) ⟶ twist M b :=
  (shiftSingleIso V (2 * b) (O b)).hom ≫ ((Plus.singleFunctor B 0).map r)⟦2 * b⟧'

/-- A map from an image, followed by a map between two families. -/
theorem twistPush_comp (r : V.obj (O b) ⟶ M b) (g : M b ⟶ M' b) :
    twistPush (M := M') (r ≫ g) = twistPush r ≫ twistHom g := by
  have h := (Plus.singleFunctor B 0 ⋙ shiftFunctor _ (2 * b)).map_comp r g
  exact (congrArg ((shiftSingleIso V (2 * b) (O b)).hom ≫ ·) h).trans (Category.assoc _ _ _).symm

/-- The image of a map between two families. -/
theorem map_twistHom_comp_twistPush (f : O b ⟶ O' b) (r : V.obj (O' b) ⟶ M b) :
    V.mapDerivedPlus.map (twistHom f) ≫ twistPush r = twistPush (M := M) (V.map f ≫ r) := by
  have h := (Plus.singleFunctor B 0 ⋙ shiftFunctor _ (2 * b)).map_comp (V.map f) r
  have h' := map_comp_shiftSingleIso V (2 * b) f
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans ?_)
  exact (Category.assoc _ _ _).trans
    (congrArg ((shiftSingleIso V (2 * b) (O b)).hom ≫ ·) h.symm)

/-- The action of an exact functor on extensions, as maps between shifted objects. -/
theorem toTwist_extPush [HasExt.{w} A] [HasExt.{w} B] (R : Type*) [CommRing R] [Linear R A]
    [Linear R B] [V.Linear R] {P : A} {P' : B} (e : V.obj P ≅ P') (r : V.obj (O b) ⟶ M b)
    (hs : s + n = 2 * b) (x : Ext P (O b) n) : toTwist hs (extPush R e r n x) =
      (shiftIso V s e).inv ≫ V.mapDerivedPlus.map (toTwist hs x) ≫ twistPush r := by
  have h₁ := extShift_comp (x.mapExactFunctor V) (Ext.mk₀ r) (add_zero n) hs (add_zero (2 * b))
  have h₂ := extShift_comp (Ext.mk₀ e.inv) ((x.mapExactFunctor V).comp (Ext.mk₀ r) (add_zero n))
    (zero_add n) (add_zero s) hs
  rw [extShift_mk₀] at h₁ h₂
  have h₃ := map_extShift V x hs
  have h₄ : (shiftIso V s e).inv ≫ (shiftSingleIso V s P).hom =
      ((Plus.singleFunctor B 0).map e.inv)⟦s⟧' := by simp [shiftIso]
  have h₅ := congrArg (toTwist (O := M) hs) (extPush_apply R e r x)
  refine h₅.trans (h₂.symm.trans ?_)
  rw [← h₁, ← h₄, Category.assoc, ← reassoc_of% h₃]
  rfl

/-- The same, followed by a map. -/
theorem toTwist_extPush_comp [HasExt.{w} A] [HasExt.{w} B] (R : Type*) [CommRing R] [Linear R A]
    [Linear R B] [V.Linear R] {P : A} {P' : B} (e : V.obj P ≅ P') {r : V.obj (O b) ⟶ M b}
    (hs : s + n = 2 * b) (x : Ext P (O b) n) {Z : Plus B} {c : twist M b ⟶ Z}
    {ν : V.mapDerivedPlus.obj (twist O b) ⟶ Z} (hν : twistPush r ≫ c = ν) :
    toTwist hs (extPush R e r n x) ≫ c =
      (shiftIso V s e).inv ≫ V.mapDerivedPlus.map (extShift x hs) ≫ ν := by
  subst hν
  rw [toTwist_extPush]
  exact (Category.assoc _ _ _).trans (congrArg ((shiftIso V s e).inv ≫ ·) (Category.assoc _ _ _))

/-- The image of a member of a family, followed by a map. -/
theorem twistPush_comp_comp {e : ∀ b, V.obj (O b) ≅ M b} {g : M b ⟶ M' b} {Z : Plus B}
    {c : twist M' b ⟶ Z} {t : twist M b ⟶ Z} (h : twistHom g ≫ c = t) :
    twistPush (M := M') ((e b).hom ≫ g) ≫ c = (twistIso e b).hom ≫ t := by
  subst h
  rw [twistPush_comp, Category.assoc]
  rfl

/-- The same for the image of a map between two families. -/
theorem map_comp_twistPush_comp {e : ∀ b, V.obj (O b) ≅ M b} {f : O b ⟶ O' b} {g : M b ⟶ M' b}
    {r : V.obj (O' b) ⟶ M' b} (hr : V.map f ≫ r = (e b).hom ≫ g) {Y : Plus A} {c' : twist O' b ≅ Y}
    {t' : twist O b ⟶ Y} (h' : twistHom f ≫ c'.hom = t') {Z : Plus B} {c : twist M' b ⟶ Z}
    {t : twist M b ⟶ Z} (h : twistHom g ≫ c = t) :
    V.mapDerivedPlus.map t' ≫ V.mapDerivedPlus.map c'.inv ≫ twistPush r ≫ c =
      (twistIso e b).hom ≫ t := by
  subst h'
  rw [← Functor.map_comp_assoc, Category.assoc, c'.hom_inv_id, Category.comp_id, ← Category.assoc,
    map_twistHom_comp_twistPush, hr, twistPush_comp_comp h]

/-- The action of an exact functor on extensions, with isomorphic objects. -/
theorem toTwist_extPush_comp_map [HasExt.{w} A] [HasExt.{w} B] (R : Type*) [CommRing R] [Linear R A]
    [Linear R B] [V.Linear R] {P : A} {P' : B} (e : V.obj P ≅ P') {r : V.obj (O b) ⟶ M b}
    (hs : s + n = 2 * b) (x : Ext P (O b) n) {Y : Plus A} {c' : twist O b ≅ Y} {Z : Plus B}
    {c : twist M b ⟶ Z} {ν : V.mapDerivedPlus.obj Y ⟶ Z}
    (hν : V.mapDerivedPlus.map c'.inv ≫ twistPush r ≫ c = ν) :
    toTwist hs (extPush R e r n x) ≫ c =
      (shiftIso V s e).inv ≫ V.mapDerivedPlus.map (toTwist hs x ≫ c'.hom) ≫ ν := by
  have h : twistPush r ≫ c = V.mapDerivedPlus.map c'.hom ≫ ν := by
    rw [← hν, ← Functor.map_comp_assoc, c'.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [toTwist_extPush_comp R e hs x h, Functor.map_comp, Category.assoc]
  rfl

end FurtherNotions.WebsterWilliamson
