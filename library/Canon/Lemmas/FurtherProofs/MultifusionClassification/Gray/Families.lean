/-
Products of linear 2-categories.
-/
import Canon.Lemmas.CategoryTheory.Abelian.Pi
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Quotient

/-!
# Products of linear 2-categories

## Main definitions

* `FurtherProofs.GrayCategories.families B`: the product of finitely many linear strict
  2-categories.
* `FurtherProofs.GrayCategories.familiesMap`: strict 2-functors between products.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι κ : Type} [Finite ι] [Finite κ] (B : ι → LinearTwoCat.{w, u} k)
  (C : κ → LinearTwoCat.{w, u} k)

attribute [local instance] PiAbelian.preadditive

instance (X Y : ∀ i, B i) : Linear k (∀ i, (X i ⟶ Y i)) where
  homModule F G := inferInstanceAs (Module k (∀ i, F i ⟶ G i))
  smul_comp _ _ _ c θ η := funext fun i => Linear.smul_comp _ _ _ c (θ i) (η i)
  comp_smul _ _ _ θ c η := funext fun i => Linear.comp_smul _ _ _ (θ i) c (η i)

/-- The product, in terms of whiskerings. -/
def familiesCore : TwoCatCore.{w, u} k where
  Obj := ∀ i, B i
  Hom X Y := ∀ i, (X i ⟶ Y i)
  homFinite X Y := ⟨fun F G => by
    have (i : ι) : Module.Finite k (F i ⟶ G i) := ((B i).locallyLinear.homFinite _ _).1 _ _
    exact inferInstanceAs (Module.Finite k (∀ i, F i ⟶ G i))⟩
  one X i := 𝟙 (X i)
  mul F G i := F i ≫ G i
  one_mul F := funext fun i => Strict.id_comp (F i)
  mul_one F := funext fun i => Strict.comp_id (F i)
  mul_assoc F G H := funext fun i => Strict.assoc (F i) (G i) (H i)
  left F _ _ η i := F i ◁ η i
  right θ G i := θ i ▷ G i
  left_id F G := funext fun i => whiskerLeft_id (F i) (G i)
  left_comp F _ _ _ η η' := funext fun i => whiskerLeft_comp (F i) (η i) (η' i)
  right_id F G := funext fun i => id_whiskerRight (F i) (G i)
  right_comp θ θ' G := funext fun i => comp_whiskerRight (θ i) (θ' i) (G i)
  left_add F _ _ η η' := funext fun i => LocallyLinear.whiskerLeft_add (k := k) (F i) (η i) (η' i)
  left_smul F _ _ c η := funext fun i => LocallyLinear.whiskerLeft_smul (F i) c (η i)
  right_add θ θ' G := funext fun i => LocallyLinear.add_whiskerRight (k := k) (θ i) (θ' i) (G i)
  right_smul c θ G := funext fun i => LocallyLinear.smul_whiskerRight c (θ i) (G i)
  exchange θ η := funext fun i => whisker_exchange (θ i) (η i)
  one_left θ := Function.hfunext rfl fun i _ h => by
    cases h
    exact (cell_eq_iff.1 ((cell_whiskerLeft _ _).trans (arr_id_horiz (θ i)))).2.2.2.2
  right_one θ := Function.hfunext rfl fun i _ h => by
    cases h
    exact (cell_eq_iff.1 ((cell_whiskerRight _ _).trans (horiz_arr_id (θ i)))).2.2.2.2
  mul_left F G _ _ η := Function.hfunext rfl fun i _ h => by
    cases h
    exact (cell_eq_iff.1 (cell_comp_whiskerLeft (F i) (G i) (η i))).2.2.2.2
  right_mul θ G H := Function.hfunext rfl fun i _ h => by
    cases h
    exact (cell_eq_iff.1 (cell_whiskerRight_comp (θ i) (G i) (H i))).2.2.2.2
  left_right F _ _ η H := Function.hfunext rfl fun i _ h => by
    cases h
    exact (cell_eq_iff.1 (cell_whisker_assoc (F i) (η i) (H i))).2.2.2.2

/-- The product. -/
abbrev families : LinearTwoCat.{w, u} k := (familiesCore B).toTwoCat

variable {B}

/-- Families of equal 2-morphisms are equal. -/
theorem cell_families {X Y X' Y' : families B} {F G : X ⟶ Y} {F' G' : X' ⟶ Y'} {θ : F ⟶ G}
    {θ' : F' ⟶ G'}
    (h : ∀ i, cell (B := B i) (f := F i) (g := G i) (θ i) =
      cell (B := B i) (f := F' i) (g := G' i) (θ' i)) : cell θ = cell θ' := by
  obtain rfl : X = X' := funext fun i => (cell_eq_iff.1 (h i)).1
  obtain rfl : Y = Y' := funext fun i => (cell_eq_iff.1 (h i)).2.1
  obtain rfl : F = F' := funext fun i => eq_of_heq (cell_eq_iff.1 (h i)).2.2.1
  obtain rfl : G = G' := funext fun i => eq_of_heq (cell_eq_iff.1 (h i)).2.2.2.1
  obtain rfl : θ = θ' := funext fun i => eq_of_heq (cell_eq_iff.1 (h i)).2.2.2.2
  rfl

/-- A family of composites is the composite of the families. -/
theorem cell_families_comp {X Y : families B} {F G G' H F' H' : X ⟶ Y} {θ : F ⟶ G} {η : G' ⟶ H}
    {ρ : F' ⟶ H'} (e : G = G')
    (h : ∀ i, cell (B := B i) (f := F' i) (g := H' i) (ρ i) =
      cell (B := B i) (f := F i) (g := G i) (θ i) ++
        cell (B := B i) (f := G' i) (g := H i) (η i)) : cell ρ = cell (θ ≫ eqToHom e ≫ η) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact cell_families fun i => (h i).trans
    (cell_comp (B := B i) (f := F i) (g := G i) (h := H i) (θ i) (η i)).symm

/-- A family of isomorphisms as an isomorphism of families. -/
def familiesIso {X Y : families B} {F G : X ⟶ Y} (e : ∀ i, @Iso (X i ⟶ Y i) _ (F i) (G i)) :
    F ≅ G where
  hom i := (e i).hom
  inv i := (e i).inv
  hom_inv_id := funext fun i => (e i).hom_inv_id
  inv_hom_id := funext fun i => (e i).inv_hom_id

variable {C} (r : κ → ι) {φ : ∀ j, B (r j) → C j} (Φ : ∀ j, LinearTwoFun (B (r j)) (C j) (φ j))

variable (φ) in
/-- The map of families of objects given by maps of their members. -/
abbrev familiesObj (X : families B) : families C := fun j => φ j (X (r j))

/-- The functor on 1-morphisms of products given by strict 2-functors of the factors. -/
def familiesFunctor (X Y : families B) :
    (X ⟶ Y) ⥤ (familiesObj (C := C) r φ X ⟶ familiesObj r φ Y) where
  obj F j := ((Φ j).map _ _).obj (F (r j))
  map θ j := ((Φ j).map _ _).map (θ (r j))
  map_id F := funext fun j => ((Φ j).map _ _).map_id (F (r j))
  map_comp θ η := funext fun j => ((Φ j).map _ _).map_comp (θ (r j)) (η (r j))

/-- The strict 2-functor of products given by strict 2-functors of the factors. -/
def familiesMap : LinearTwoFun (families B) (families C) (familiesObj r φ) :=
  mkTwoFun _ (familiesFunctor r Φ)
    (fun X Y => by
      refine ⟨⟨fun {F G θ η} => funext fun j => ?_⟩, ⟨fun {F G} θ c => funext fun j => ?_⟩⟩
      · have := ((Φ j).linear (X (r j)) (Y (r j))).1
        exact ((Φ j).map _ _).map_add
      · have := ((Φ j).linear (X (r j)) (Y (r j))).2
        exact ((Φ j).map _ _).map_smul c (θ (r j)))
    (fun X => funext fun j => (Φ j).map_id (X (r j)))
    (fun F G => funext fun j => (Φ j).map_comp (F (r j)) (G (r j)))
    (fun F _ _ η => (cell_eq_iff.1 (cell_families fun j =>
      (congrArg cell ((Φ j).map_whiskerLeft (F (r j)) (η (r j)))).trans
        ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _)))).2.2.2.2)
    (fun θ G => (cell_eq_iff.1 (cell_families fun j =>
      (congrArg cell ((Φ j).map_whiskerRight (θ (r j)) (G (r j)))).trans
        ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _)))).2.2.2.2)

end FurtherProofs.GrayCategories
