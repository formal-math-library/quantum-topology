/-
Stacking with an invertible complex is bijective on homotopy classes of chain maps.
-/
import Canon.Lemmas.FoamCategories.Kirby.StackUnitNaturality
import Canon.Lemmas.FoamCategories.Kirby.StrandDot
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# Stacking with an invertible complex

When the complex `C` has an inverse for stacking up to homotopy equivalence, chain maps `X ⟶ X'`
and chain maps of the stacks of `X` and `X'` with `C`, on either side, correspond bijectively up
to homotopy.  Maps of complexes with one summand are the maps of the summands.

## Main results

* `FoamCat.stackBelow_bijective`, `FoamCat.stackAbove_bijective`: the bijections.
* `FoamCat.map_oneSummandHom_bijective`: maps between complexes with one summand.
* `FoamCat.eq_zero_of_oneSummand`: no maps between different degrees.
-/

open CategoryTheory Limits BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {a b c : ℕ}

/-- Chain maps of complexes of tangles to their classes up to homotopy. -/
abbrev toHtpy {k : Type} [CommRing k] {n : ℕ} :
    CochainComplex (Mat_ (ShiftedDotted k n)) ℤ ⥤
      HomotopyCategory (Mat_ (ShiftedDotted k n)) (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient _ _

/-- Three squares in a row. -/
theorem comp_three_squares {C : Type*} [Category C] {A A' B B' D D' E E' : C} {x : A ⟶ A'}
    {y : B ⟶ B'} {z : D ⟶ D'} {f : E ⟶ E'} {i : A ⟶ B} {i' : A' ⟶ B'} {j : B ⟶ D}
    {j' : B' ⟶ D'} {l : D ⟶ E} {l' : D' ⟶ E'} (h₁ : x ≫ i' = i ≫ y) (h₂ : y ≫ j' = j ≫ z)
    (h₃ : z ≫ l' = l ≫ f) : x ≫ i' ≫ j' ≫ l' = (i ≫ j ≫ l) ≫ f := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc y, h₂, Category.assoc, h₃]
  simp only [Category.assoc]

/-- A square with two isomorphisms, turned. -/
theorem inv_square {C : Type*} [Category C] {A A' B B' : C} (α : A ≅ B) (α' : A' ≅ B')
    {x : A ⟶ A'} {y : B ⟶ B'} (h : α.hom ≫ y = x ≫ α'.hom) : y ≫ α'.inv = α.inv ≫ x := by
  rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]

/-- A square of chain maps in the homotopy category. -/
theorem map_square {n : ℕ} {A A' B B' : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ} {x : A ⟶ A'}
    {y : B ⟶ B'} {i : A ⟶ B} {i' : A' ⟶ B'} (h : x ≫ i' = i ≫ y) :
    toHtpy.map x ≫ toHtpy.map i' = toHtpy.map i ≫ toHtpy.map y :=
  (toHtpy.map_comp _ _).symm.trans ((congrArg _ h).trans (toHtpy.map_comp _ _))

section Congruence

/-- Homotopic chain maps have stacks with one class. -/
theorem map_stackHom_congr {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)}
    {f f' : X.1 ⟶ X'.1} {g g' : Y.1 ⟶ Y'.1} (hf : toHtpy.map f = toHtpy.map f')
    (hg : toHtpy.map g = toHtpy.map g') : toHtpy.map (stackHom f g) = toHtpy.map (stackHom f' g') :=
  HomotopyCategory.eq_of_homotopy _ _ (nonempty_homotopy_stackHom
    (HomotopyCategory.homotopyOfEq _ _ hf) (HomotopyCategory.homotopyOfEq _ _ hg)).some

/-- Stacking a homotopy equivalence below gives isomorphic classes. -/
def stackBelowEquivIso (X : TangleKom k (b + c)) {Y Y' : TangleKom k (a + b)}
    (e : HomotopyEquiv Y.1 Y'.1) : toHtpy.obj (X.stack Y).1 ≅ toHtpy.obj (X.stack Y').1 where
  hom := toHtpy.map (stackHom (𝟙 X.1) e.hom)
  inv := toHtpy.map (stackHom (𝟙 X.1) e.inv)
  hom_inv_id := by
    rw [← Functor.map_comp, stackHom_comp, ← CategoryTheory.Functor.map_id, ← stackHom_id]
    exact map_stackHom_congr (congrArg _ (Category.id_comp _))
      (HomotopyCategory.eq_of_homotopy _ _ e.homotopyHomInvId)
  inv_hom_id := by
    rw [← Functor.map_comp, stackHom_comp, ← CategoryTheory.Functor.map_id, ← stackHom_id]
    exact map_stackHom_congr (congrArg _ (Category.id_comp _))
      (HomotopyCategory.eq_of_homotopy _ _ e.homotopyInvHomId)

/-- Stacking a homotopy equivalence above gives isomorphic classes. -/
def stackAboveEquivIso {X X' : TangleKom k (b + c)} (e : HomotopyEquiv X.1 X'.1)
    (Y : TangleKom k (a + b)) : toHtpy.obj (X.stack Y).1 ≅ toHtpy.obj (X'.stack Y).1 where
  hom := toHtpy.map (stackHom e.hom (𝟙 Y.1))
  inv := toHtpy.map (stackHom e.inv (𝟙 Y.1))
  hom_inv_id := by
    rw [← Functor.map_comp, stackHom_comp, ← CategoryTheory.Functor.map_id, ← stackHom_id]
    exact map_stackHom_congr (HomotopyCategory.eq_of_homotopy _ _ e.homotopyHomInvId)
      (congrArg _ (Category.id_comp _))
  inv_hom_id := by
    rw [← Functor.map_comp, stackHom_comp, ← CategoryTheory.Functor.map_id, ← stackHom_id]
    exact map_stackHom_congr (HomotopyCategory.eq_of_homotopy _ _ e.homotopyInvHomId)
      (congrArg _ (Category.id_comp _))

end Congruence

/-- Going down through a complex and its inverse. -/
def roundTripBelow (C : TangleKom k (a + b)) (C' : TangleKom k (b + a))
    (e : HomotopyEquiv (C.stack C').1 (straightKom k b).1) (X : TangleKom k (b + c)) :
    toHtpy.obj ((X.stack C).stack C').1 ≅ toHtpy.obj X.1 :=
  toHtpy.mapIso (stackComplexAssocIso (Or.inl rfl) X.2 C.2 C'.2).symm ≪≫
    stackBelowEquivIso X (Y := C.stack C') (Y' := straightKom k b) e ≪≫
      toHtpy.mapIso (stackUnitBelowIso X)

/-- The round trip below is natural. -/
theorem roundTripBelow_naturality (C : TangleKom k (a + b)) (C' : TangleKom k (b + a))
    (e : HomotopyEquiv (C.stack C').1 (straightKom k b).1) {X X' : TangleKom k (b + c)}
    (f : X.1 ⟶ X'.1) :
    toHtpy.map (stackHom (X := X.stack C) (X' := X'.stack C) (stackHom f (𝟙 C.1)) (𝟙 C'.1)) ≫
        (roundTripBelow C C' e X').hom =
      (roundTripBelow C C' e X).hom ≫ toHtpy.map f := by
  refine comp_three_squares (y := toHtpy.map (stackHom (Y := C.stack C') (Y' := C.stack C') f
      (𝟙 (C.stack C').1))) (z := toHtpy.map (stackHom f (𝟙 (straightKom k b).1)))
    (map_square ?_) (map_square ?_) (map_square (stackUnitBelowIso_naturality f).symm)
  · refine inv_square _ _ ((stackComplexAssocIso_naturality f (𝟙 C.1) (𝟙 C'.1)).trans ?_)
    rw [stackHom_id]
    rfl
  · exact (stackHom_comp _ _ _ _).trans ((congrArg₂ stackHom
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans (stackHom_comp _ _ _ _).symm)

/-- Going up through a complex and its inverse. -/
def roundTripAbove (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1) (X : TangleKom k (a + b)) :
    toHtpy.obj (C'.stack (C.stack X)).1 ≅ toHtpy.obj X.1 :=
  toHtpy.mapIso (stackComplexAssocIso (Or.inl rfl) C'.2 C.2 X.2) ≪≫
    stackAboveEquivIso (X := C'.stack C) (X' := straightKom k b) e X ≪≫
      toHtpy.mapIso (stackUnitAboveIso X)

/-- The round trip above is natural. -/
theorem roundTripAbove_naturality (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1) {X X' : TangleKom k (a + b)}
    (f : X.1 ⟶ X'.1) :
    toHtpy.map (stackHom (Y := C.stack X) (Y' := C.stack X') (𝟙 C'.1) (stackHom (𝟙 C.1) f)) ≫
        (roundTripAbove C C' e X').hom =
      (roundTripAbove C C' e X).hom ≫ toHtpy.map f := by
  refine comp_three_squares (y := toHtpy.map (stackHom (X := C'.stack C) (X' := C'.stack C)
      (𝟙 (C'.stack C).1) f)) (z := toHtpy.map (stackHom (𝟙 (straightKom k b).1) f))
    (map_square ?_) (map_square ?_) (map_square (stackUnitAboveIso_naturality f).symm)
  · refine (stackComplexAssocIso_naturality (𝟙 C'.1) (𝟙 C.1) f).symm.trans ?_
    rw [stackHom_id]
    rfl
  · exact (stackHom_comp _ _ _ _).trans ((congrArg₂ stackHom
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).trans (stackHom_comp _ _ _ _).symm)

section Bijective

/-- Stacking below a complex with a right inverse loses no class. -/
theorem stackBelow_injective (C : TangleKom k (a + b)) (C' : TangleKom k (b + a))
    (e : HomotopyEquiv (C.stack C').1 (straightKom k b).1) {X X' : TangleKom k (b + c)}
    {f f' : X.1 ⟶ X'.1}
    (h : toHtpy.map (stackHom f (𝟙 C.1)) = toHtpy.map (stackHom f' (𝟙 C.1))) :
    toHtpy.map f = toHtpy.map f' := by
  rw [← cancel_epi (roundTripBelow C C' e X).hom, ← roundTripBelow_naturality,
    ← roundTripBelow_naturality]
  exact congrArg (· ≫ _) (map_stackHom_congr h rfl)

/-- Stacking above a complex with a left inverse loses no class. -/
theorem stackAbove_injective (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1) {X X' : TangleKom k (a + b)}
    {f f' : X.1 ⟶ X'.1}
    (h : toHtpy.map (stackHom (𝟙 C.1) f) = toHtpy.map (stackHom (𝟙 C.1) f')) :
    toHtpy.map f = toHtpy.map f' := by
  rw [← cancel_epi (roundTripAbove C C' e X).hom, ← roundTripAbove_naturality,
    ← roundTripAbove_naturality]
  exact congrArg (· ≫ _) (map_stackHom_congr rfl h)

/-- **Stacking below an invertible complex is bijective on classes of chain maps.** -/
theorem stackBelow_bijective (C : TangleKom k (a + b)) (C' : TangleKom k (b + a))
    (e : HomotopyEquiv (C.stack C').1 (straightKom k b).1)
    (e' : HomotopyEquiv (C'.stack C).1 (straightKom k a).1) {X X' : TangleKom k (b + c)}
    (g : toHtpy.obj (X.stack C).1 ⟶ toHtpy.obj (X'.stack C).1) :
    ∃ f : X.1 ⟶ X'.1, toHtpy.map (stackHom f (𝟙 C.1)) = g ∧
      ∀ f' : X.1 ⟶ X'.1, toHtpy.map (stackHom f' (𝟙 C.1)) = g → toHtpy.map f' = toHtpy.map f := by
  obtain ⟨g₀, rfl⟩ := toHtpy.map_surjective g
  obtain ⟨f, hf⟩ := toHtpy.map_surjective ((roundTripBelow C C' e X).inv ≫
    toHtpy.map (stackHom g₀ (𝟙 C'.1)) ≫ (roundTripBelow C C' e X').hom)
  refine ⟨f, stackBelow_injective C' C e' ?_, fun f' hf' => stackBelow_injective C C' e (hf'.trans
    (stackBelow_injective C' C e' ?_).symm)⟩ <;>
  · rw [← cancel_mono (roundTripBelow C C' e X').hom, roundTripBelow_naturality, hf,
      Iso.hom_inv_id_assoc]

/-- **Stacking above an invertible complex is bijective on classes of chain maps.** -/
theorem stackAbove_bijective (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1)
    (e' : HomotopyEquiv (C.stack C').1 (straightKom k c).1) {X X' : TangleKom k (a + b)}
    (g : toHtpy.obj (C.stack X).1 ⟶ toHtpy.obj (C.stack X').1) :
    ∃ f : X.1 ⟶ X'.1, toHtpy.map (stackHom (𝟙 C.1) f) = g ∧
      ∀ f' : X.1 ⟶ X'.1, toHtpy.map (stackHom (𝟙 C.1) f') = g → toHtpy.map f' = toHtpy.map f := by
  obtain ⟨g₀, rfl⟩ := toHtpy.map_surjective g
  obtain ⟨f, hf⟩ := toHtpy.map_surjective ((roundTripAbove C C' e X).inv ≫
    toHtpy.map (stackHom (𝟙 C'.1) g₀) ≫ (roundTripAbove C C' e X').hom)
  refine ⟨f, stackAbove_injective C' C e' ?_, fun f' hf' => stackAbove_injective C C' e (hf'.trans
    (stackAbove_injective C' C e' ?_).symm)⟩ <;>
  · rw [← cancel_mono (roundTripAbove C C' e X').hom, roundTripAbove_naturality, hf,
      Iso.hom_inv_id_assoc]

end Bijective

section OneSummand

variable {n : ℕ} {P P' : ShiftedDotted k n}

/-- **Maps between complexes with one summand are the maps of the summands**, also up to
homotopy. -/
theorem map_oneSummandHom_bijective (r : ℤ) :
    Function.Bijective fun φ : P ⟶ P' =>
      toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) r φ) := by
  refine ⟨fun φ φ' h => ?_, fun g => ?_⟩
  · have H := (HomotopyCategory.homotopyOfEq _ _ h).comm r
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (r - 1) r from sub_add_cancel r 1)] at H
    have H' := congrFun (congrFun H ⟨rfl⟩) ⟨rfl⟩
    rw [show (oneSummand (ComplexShape.up ℤ) r P).d r (r + 1) = 0 from rfl,
      show (oneSummand (ComplexShape.up ℤ) r P').d (r - 1) r = 0 from rfl, zero_comp, comp_zero,
      zero_add, zero_add] at H'
    exact H'
  · obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
    refine ⟨g.f r ⟨rfl⟩ ⟨rfl⟩, congrArg _ (HomologicalComplex.hom_ext _ _ fun i => ?_)⟩
    funext x y
    obtain rfl : i = r := x.down
    rfl

/-- Between different degrees there are no maps. -/
theorem eq_zero_of_oneSummand {r r' : ℤ} (hr : r ≠ r')
    (g : toHtpy.obj (oneSummand (ComplexShape.up ℤ) r P) ⟶
      toHtpy.obj (oneSummand (ComplexShape.up ℤ) r' P')) : g = 0 := by
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective g
  rw [show g = 0 from HomologicalComplex.hom_ext _ _ fun i => funext fun x => funext fun y =>
    absurd (x.down.symm.trans y.down) hr, Functor.map_zero]

end OneSummand

end FoamCat

end
