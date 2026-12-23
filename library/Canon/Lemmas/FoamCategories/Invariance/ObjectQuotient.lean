/-
The quotient of a linear category by the maps through given objects.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Canon.Lemmas.CategoryTheory.SumRetract
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The quotient of a linear category by the maps through given objects

The maps that are sums of composites through objects of a class `Z` form an ideal.  The quotient
by it is the universal linear category with an additive functor from the given one that kills
the objects of `Z`.  Isomorphisms proved there hold in every such category.

## Main results

* `FoamCat.throughObjects`: the ideal.
* `FoamCat.ObjectQuotient`, `FoamCat.objectQuotientFunctor`: the quotient and the full functor.
* `FoamCat.liftObjectQuotient`: its universal property.
-/

open CategoryTheory

universe v u v' u' w

namespace FoamCat

variable {C : Type u} [Category.{v} C] [Preadditive C] (Z : ObjectProperty C)

/-- The maps from `X` to `Y` that are sums of composites through objects in `Z`. -/
def throughObjects (X Y : C) : AddSubgroup (X ⟶ Y) :=
  AddSubgroup.closure {f | ∃ z, Z z ∧ ∃ (a : X ⟶ z) (b : z ⟶ Y), a ≫ b = f}

variable {Z}

/-- A composite through an object in `Z`. -/
theorem comp_mem_throughObjects {X Y z : C} (hz : Z z) (a : X ⟶ z) (b : z ⟶ Y) :
    a ≫ b ∈ throughObjects Z X Y :=
  AddSubgroup.subset_closure ⟨z, hz, a, b, rfl⟩

/-- An additive map of groups of maps keeps the ideal if it keeps its generators. -/
theorem map_mem_throughObjects {X Y : C} {D : Type u'} [Category.{v'} D] [Preadditive D]
    {Z' : ObjectProperty D} {X' Y' : D} (φ : (X ⟶ Y) →+ (X' ⟶ Y'))
    (hφ : ∀ (z : C) (a : X ⟶ z) (b : z ⟶ Y), Z z → φ (a ≫ b) ∈ throughObjects Z' X' Y')
    {f : X ⟶ Y} (hf : f ∈ throughObjects Z X Y) : φ f ∈ throughObjects Z' X' Y' := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨z, hz, a, b, rfl⟩ := hf
    exact hφ z a b hz
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add f g _ _ h₁ h₂ =>
    rw [map_add]
    exact add_mem h₁ h₂
  | neg f _ h₁ =>
    rw [map_neg]
    exact neg_mem h₁

/-- The ideal is closed under composition on the left. -/
theorem comp_left_mem_throughObjects {W X Y : C} (g : W ⟶ X) {f : X ⟶ Y}
    (hf : f ∈ throughObjects Z X Y) : g ≫ f ∈ throughObjects Z W Y :=
  map_mem_throughObjects (Preadditive.leftComp Y g) (fun z a b hz => by
    show g ≫ a ≫ b ∈ _
    rw [← Category.assoc]
    exact comp_mem_throughObjects hz _ _) hf

/-- The ideal is closed under composition on the right. -/
theorem comp_right_mem_throughObjects {X Y W : C} (g : Y ⟶ W) {f : X ⟶ Y}
    (hf : f ∈ throughObjects Z X Y) : f ≫ g ∈ throughObjects Z X W :=
  map_mem_throughObjects (Preadditive.rightComp X g) (fun z a b hz => by
    show (a ≫ b) ≫ g ∈ _
    rw [Category.assoc]
    exact comp_mem_throughObjects hz _ _) hf

variable (Z)

/-- Two maps are related when their difference goes through objects in `Z`. -/
def throughRel : HomRel C := fun {X Y} f g => f - g ∈ throughObjects Z X Y

instance : Congruence (throughRel Z) where
  equivalence :=
    { refl := fun f => by simp [throughRel]
      symm := fun {f g} h => by simpa [throughRel] using neg_mem h
      trans := fun {f g l} h h' => by
        simpa [throughRel] using (add_mem h h' : f - g + (g - l) ∈ throughObjects Z _ _) }
  comp_left g _ _ h := by
    simpa [throughRel, Preadditive.comp_sub] using comp_left_mem_throughObjects g h
  comp_right g h := by
    simpa [throughRel, Preadditive.sub_comp] using comp_right_mem_throughObjects g h

/-- The quotient of the category by the maps through objects in `Z`. -/
abbrev ObjectQuotient : Type u := CategoryTheory.Quotient (throughRel Z)

/-- Sums of related maps are related. -/
theorem throughRel_add ⦃X Y : C⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y) (h₁ : throughRel Z f₁ f₂)
    (h₂ : throughRel Z g₁ g₂) : throughRel Z (f₁ + g₁) (f₂ + g₂) := by
  show f₁ + g₁ - (f₂ + g₂) ∈ throughObjects Z X Y
  rw [add_sub_add_comm]
  exact add_mem h₁ h₂

instance : Preadditive (ObjectQuotient Z) := CategoryTheory.Quotient.preadditive _
    (throughRel_add Z)

/-- The functor to the quotient. -/
abbrev objectQuotientFunctor : C ⥤ ObjectQuotient Z := CategoryTheory.Quotient.functor _

instance : (objectQuotientFunctor Z).Additive :=
  CategoryTheory.Quotient.functor_additive _ (throughRel_add Z)

section Linear

variable (k : Type w) [Semiring k] [Linear k C]

/-- Multiples of related maps are related. -/
theorem throughRel_smul (r : k) ⦃X Y : C⦄ (f g : X ⟶ Y) (h : throughRel Z f g) :
    throughRel Z (r • f) (r • g) := by
  show r • f - r • g ∈ throughObjects Z X Y
  rw [← smul_sub]
  exact map_mem_throughObjects (DistribSMul.toAddMonoidHom (X ⟶ Y) r) (fun z a b hz => by
    show r • (a ≫ b) ∈ _
    rw [← Linear.smul_comp]
    exact comp_mem_throughObjects hz _ _) h

instance : Linear k (ObjectQuotient Z) := CategoryTheory.Quotient.linear k _ (throughRel_smul Z k)

instance : Functor.Linear k (objectQuotientFunctor Z) :=
  CategoryTheory.Quotient.linear_functor k _ (throughRel_smul Z k)

end Linear

variable {Z}

/-- The objects in `Z` become zero in the quotient. -/
theorem id_objectQuotient_eq_zero {z : C} (hz : Z z) :
    𝟙 ((objectQuotientFunctor Z).obj z) = 0 := by
  rw [← CategoryTheory.Functor.map_id, ← (objectQuotientFunctor Z).map_zero z z]
  refine CategoryTheory.Quotient.sound _ ?_
  show 𝟙 z - 0 ∈ throughObjects Z z z
  simpa using comp_mem_throughObjects hz (𝟙 z) (𝟙 z)

variable {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- An additive functor that kills the objects in `Z` kills the maps through them. -/
theorem map_eq_zero_of_mem_throughObjects (hF : ∀ z, Z z → 𝟙 (F.obj z) = 0) {X Y : C}
    {f : X ⟶ Y} (hf : f ∈ throughObjects Z X Y) : F.map f = 0 := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨z, hz, a, b, rfl⟩ := hf
    rw [F.map_comp, ← Category.id_comp (F.map b), hF z hz, Limits.zero_comp, Limits.comp_zero]
  | zero => rw [F.map_zero]
  | add f g _ _ h₁ h₂ => rw [F.map_add, h₁, h₂, add_zero]
  | neg f _ h₁ => rw [F.map_neg, h₁, neg_zero]

variable (hF : ∀ z, Z z → 𝟙 (F.obj z) = 0)

/-- The functor on the quotient induced by an additive functor that kills the objects in `Z`. -/
def liftObjectQuotient : ObjectQuotient Z ⥤ D :=
  CategoryTheory.Quotient.lift _ F fun _ _ f g h => by
    have := map_eq_zero_of_mem_throughObjects F hF h
    rwa [F.map_sub, sub_eq_zero] at this

instance liftObjectQuotient_additive : (liftObjectQuotient F hF).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (objectQuotientFunctor Z).map_surjective f
    obtain ⟨g, rfl⟩ := (objectQuotientFunctor Z).map_surjective g
    rw [← (objectQuotientFunctor Z).map_add]
    exact F.map_add

/-- An additive functor kills a retract of a sum of objects that it kills. -/
theorem id_map_eq_zero_of_isSumRetract {E : Type u} [Category.{v} E] [Preadditive E] (G : E ⥤ D)
    [G.Additive] {ι : Type*} {Y : ι → E} {P : E} (hP : IsSumRetract Y P)
    (hY : ∀ i, 𝟙 (G.obj (Y i)) = 0) : 𝟙 (G.obj P) = 0 := by
  obtain ⟨τ, _, σ, a, b, hab⟩ := hP
  rw [← G.map_id, ← hab, G.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [G.map_comp, ← Category.id_comp (G.map (b j)), hY, Limits.zero_comp, Limits.comp_zero]

/-- A functor that kills an object kills the objects isomorphic to it. -/
theorem id_map_eq_zero_of_iso {E : Type u} [Category.{v} E] (G : E ⥤ D) {P P' : E} (e : P ≅ P')
    (h : 𝟙 (G.obj P') = 0) : 𝟙 (G.obj P) = 0 := by
  rw [← (G.mapIso e).hom_inv_id, ← Category.comp_id (G.mapIso e).hom, h, Limits.comp_zero,
    Limits.zero_comp]

end FoamCat
