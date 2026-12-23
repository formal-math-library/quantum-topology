import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Bicategory.LinearisationLinear
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The monoidal linearisation of a symmetric monoidal category

For a commutative ring `R` a monoidal category `C` makes `Linearisation R C` a monoidal bicategory,
the tensor product multiplying scalars, and a symmetry of `C` makes it symmetric.  All constraint
2-cells have scalar `1`, so that every axiom compares two pastings of scalar `1`.

When `R` has a single unit, such as the field of two elements, any two parallel invertible 2-cells
are equal.

* `HigherFusion.Linearisation.eq_of_isIso`: parallel invertible 2-cells are equal.
* `HigherFusion.Linearisation.monoidalBicategory`, `symmetricMonoidalBicategory`: the two
  structures.
-/

universe u v w

open CategoryTheory Bicategory MonoidalCategory CategoryTheory.Linearisation
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace HigherFusion.Linearisation

variable {R : Type u} [CommRing R] {C : Type w} [Category.{v} C]

section OneUnit

variable [Subsingleton Rˣ]

/-- An invertible 2-cell has scalar `1`, the only unit. -/
theorem scalar_eq_one_of_isIso {a b : Linearisation R C} {f g : a ⟶ b} (η : f ⟶ g) [IsIso η] :
    scalar η = 1 :=
  let u : Rˣ := ⟨scalar η, scalar (inv η), congrArg scalar (IsIso.hom_inv_id η),
    congrArg scalar (IsIso.inv_hom_id η)⟩
  congrArg Units.val (Subsingleton.elim u 1)

/-- Two parallel invertible 2-cells are equal. -/
theorem eq_of_isIso {a b : Linearisation R C} {f g : a ⟶ b} (η θ : f ⟶ g) [IsIso η] [IsIso θ] :
    η = θ :=
  hom_ext ((scalar_eq_one_of_isIso η).trans (scalar_eq_one_of_isIso θ).symm)

/-- A composite of invertible 2-cells through a coherence isomorphism is invertible. -/
theorem isIso_bicategoricalComp {B : Type*} [Bicategory B] {a b : B} {f g h i : a ⟶ b}
    [BicategoricalCoherence g h] (η : f ⟶ g) (θ : h ⟶ i) [IsIso η] [IsIso θ] :
    IsIso (η ⊗≫ θ) := by
  unfold bicategoricalComp
  infer_instance

end OneUnit

/-- Two equations with the right-hand side `1` multiply. -/
theorem mul_eq_one_of_eq_one {r s : R} (hr : r = 1) (hs : s = 1) : r * s = 1 := by
  rw [hr, hs, mul_one]

/-- Two scalars that unfold to products of the scalar `1` are equal. -/
theorem eq_of_eq_one {r s : R}
    (hr : r = 1 := by
      repeat (first | exact rfl | refine HigherFusion.Linearisation.mul_eq_one_of_eq_one ?_ ?_))
    (hs : s = 1 := by
      repeat (first | exact rfl | refine HigherFusion.Linearisation.mul_eq_one_of_eq_one ?_ ?_)) :
    r = s :=
  hr.trans hs.symm

/-- The invertible 2-cell with scalar `1` between two 1-cells over one morphism. -/
def cellOfEq {a b : Linearisation R C} {f g : a ⟶ b} (h : f.as = g.as) : f ≅ g :=
  oneIso h

section Cells

variable {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Linearisation R C}

/-- A strong transformation: components in `C` with commuting squares, between homomorphisms
with equal scalars. -/
def transOfNat (app : ∀ a : B, (F.obj a).as ⟶ (G.obj a).as)
    (h : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ app b = app a ≫ (G.map f).as)
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), scalar (F.map₂ η) = scalar (G.map₂ η))
    (hi : ∀ a : B, scalar (F.mapId a).hom = scalar (G.mapId a).hom := by
      intros
      first
      | exact (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).trans
          (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).symm
      | exact HigherFusion.Linearisation.eq_of_eq_one)
    (hc : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      scalar (F.mapComp f g).hom = scalar (G.mapComp f g).hom := by
      intros
      first
      | exact (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).trans
          (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).symm
      | exact HigherFusion.Linearisation.eq_of_eq_one) :
    F ⟶ G where
  app a := ⟨app a⟩
  naturality f := cellOfEq (h f)
  naturality_naturality η := hom_ext (by
    show scalar (F.map₂ η) * 1 = 1 * scalar (G.map₂ η)
    rw [mul_one, one_mul, hv η])
  naturality_id a := hom_ext (by
    show 1 * scalar (G.mapId a).hom = scalar (F.mapId a).hom * (1 * 1)
    rw [hi a, one_mul, mul_one, mul_one])
  naturality_comp f g := hom_ext (by
    show 1 * scalar (G.mapComp f g).hom =
      scalar (F.mapComp f g).hom * (1 * (1 * (1 * (1 * 1))))
    simp only [hc f g, one_mul, mul_one])

/-- An invertible modification between transformations with equal components. -/
def modIsoOfEq {η θ : F ⟶ G} (h : ∀ a : B, (η.app a).as = (θ.app a).as)
    (hn : ∀ {a b : B} (f : a ⟶ b),
      scalar (η.naturality f).hom = scalar (θ.naturality f).hom := by
      intros
      first
      | exact (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).trans
          (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).symm
      | exact HigherFusion.Linearisation.eq_of_eq_one) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => cellOfEq (h a)) fun f => hom_ext (by
    show 1 * scalar (θ.naturality f).hom = scalar (η.naturality f).hom * 1
    rw [one_mul, mul_one, hn f])

/-- An adjoint equivalence of homomorphisms with equal scalars, from natural isomorphisms of
`C`. -/
def equivOfNatIso (e : ∀ a : B, (F.obj a).as ≅ (G.obj a).as)
    (h : ∀ {a b : B} (f : a ⟶ b), (F.map f).as ≫ (e b).hom = (e a).hom ≫ (G.map f).as)
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), scalar (F.map₂ η) = scalar (G.map₂ η))
    (hi : ∀ a : B, scalar (F.mapId a).hom = scalar (G.mapId a).hom := by
      intros
      first
      | exact (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).trans
          (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).symm
      | exact HigherFusion.Linearisation.eq_of_eq_one)
    (hc : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      scalar (F.mapComp f g).hom = scalar (G.mapComp f g).hom := by
      intros
      first
      | exact (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).trans
          (HigherFusion.Linearisation.scalar_eq_one_of_isIso _).symm
      | exact HigherFusion.Linearisation.eq_of_eq_one) :
    F ≌ G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := transOfNat (fun a => (e a).hom) h hv hi hc)
    (g := transOfNat (fun a => (e a).inv) (fun {a b} f => by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← h f, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]) (fun η => (hv η).symm) (fun a => (hi a).symm) fun f g => (hc f g).symm)
    (modIsoOfEq fun a => (e a).hom_inv_id.symm) (modIsoOfEq fun a => (e a).inv_hom_id)

end Cells

variable [MonoidalCategory C]

variable (R C) in
/-- The tensor product: that of `C`, multiplying scalars. -/
def tensorPseudofunctor : Linearisation R C × Linearisation R C ⥤ᵖ Linearisation R C where
  obj X := ⟨X.1.as ⊗ X.2.as⟩
  map f := ⟨f.1.as ⊗ₘ f.2.as⟩
  map₂ η := ⟨scalar η.1 * scalar η.2, by
    rcases η.1.2 with h | h
    · exact Or.inl (by rw [show scalar η.1 = 0 from h, zero_mul])
    · rcases η.2.2 with h' | h'
      · exact Or.inl (by rw [show scalar η.2 = 0 from h', mul_zero])
      · exact Or.inr (by rw [h, h'])⟩
  map₂_id _ := hom_ext (one_mul 1)
  map₂_comp _ _ := hom_ext (mul_mul_mul_comm _ _ _ _)
  mapId X := cellOfEq (by
    show 𝟙 X.1.as ⊗ₘ 𝟙 X.2.as = 𝟙 (X.1.as ⊗ X.2.as)
    rw [id_tensorHom_id])
  mapComp f g := cellOfEq (by
    show (f.1.as ≫ g.1.as) ⊗ₘ (f.2.as ≫ g.2.as) = _
    rw [← tensorHom_comp_tensorHom]
    rfl)
  map₂_whisker_left _ _ _ η := hom_ext (by
    show scalar η.1 * scalar η.2 = 1 * ((scalar η.1 * scalar η.2) * 1)
    rw [one_mul, mul_one])
  map₂_whisker_right η _ := hom_ext (by
    show scalar η.1 * scalar η.2 = 1 * ((scalar η.1 * scalar η.2) * 1)
    rw [one_mul, mul_one])
  map₂_associator _ _ _ := hom_ext (by
    show (1 : R) * 1 = 1 * (1 * (1 * (1 * 1)))
    simp)
  map₂_left_unitor _ := hom_ext (by
    show (1 : R) * 1 = 1 * (1 * 1)
    simp)
  map₂_right_unitor _ := hom_ext (by
    show (1 : R) * 1 = 1 * (1 * 1)
    simp)

variable (R C) in
/-- The tensor product and associator. -/
def tensorAssociator : TensorAssociator (Linearisation R C) where
  tensor := tensorPseudofunctor R C
  associator := equivOfNatIso (fun X => α_ X.1.1.as X.1.2.as X.2.as)
    (fun f => associator_naturality f.1.1.as f.1.2.as f.2.as) (fun _ => mul_assoc _ _ _)

variable (R C) in
/-- The pentagonator. -/
def pentagonator : Pentagonator (tensorAssociator R C) where
  app A B D E := cellOfEq (by
    show ((α_ A.as B.as D.as).hom ⊗ₘ 𝟙 E.as) ≫ (α_ A.as (B.as ⊗ D.as) E.as).hom ≫
      (𝟙 A.as ⊗ₘ (α_ B.as D.as E.as).hom) = (α_ (A.as ⊗ B.as) D.as E.as).hom ≫
        (α_ A.as B.as (D.as ⊗ E.as)).hom
    rw [tensorHom_id, id_tensorHom, MonoidalCategory.pentagon])
  naturality := by intros; exact hom_ext eq_of_eq_one

/-- The associahedron axiom. -/
theorem pentagonator_associahedron : (pentagonator R C).Associahedron := 
  fun _ _ _ _ _ => hom_ext eq_of_eq_one

variable (R C) in
/-- The unit and the unitors. -/
def tensorUnit : TensorUnit (tensorAssociator R C) where
  unit := ⟨𝟙_ C⟩
  leftUnitor := equivOfNatIso (fun X => λ_ X.as) (fun {a b} f => by
    show (𝟙 (𝟙_ C) ⊗ₘ f.as) ≫ (λ_ b.as).hom = (λ_ a.as).hom ≫ f.as
    rw [id_tensorHom, MonoidalCategory.leftUnitor_naturality]) (fun _ => one_mul _)
  rightUnitor := equivOfNatIso (fun X => ρ_ X.as) (fun {a b} f => by
    show (f.as ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ b.as).hom = (ρ_ a.as).hom ≫ f.as
    rw [tensorHom_id, MonoidalCategory.rightUnitor_naturality]) (fun _ => mul_one _)

variable (R C) in
/-- The 2-unitors. -/
def twoUnitors : TwoUnitors (tensorUnit R C) :=
  TwoUnitors.ofInverse
    (leftApp := fun A B => cellOfEq (by
      show (α_ (𝟙_ C) A.as B.as).hom ≫ (λ_ (A.as ⊗ B.as)).hom = (λ_ A.as).hom ⊗ₘ 𝟙 B.as
      rw [tensorHom_id, MonoidalCategory.leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]))
    (left_naturality := by intros; exact hom_ext eq_of_eq_one)
    (middleApp := fun A B => cellOfEq (by
      show (α_ A.as (𝟙_ C) B.as).hom ≫ (𝟙 A.as ⊗ₘ (λ_ B.as).hom) = (ρ_ A.as).hom ⊗ₘ 𝟙 B.as
      rw [tensorHom_id, id_tensorHom, MonoidalCategory.triangle]))
    (middle_naturality := by intros; exact hom_ext eq_of_eq_one)
    (rightApp := fun A B => cellOfEq (by
      show (α_ A.as B.as (𝟙_ C)).hom ≫ (𝟙 A.as ⊗ₘ (ρ_ B.as).hom) = (ρ_ (A.as ⊗ B.as)).hom
      rw [id_tensorHom, MonoidalCategory.rightUnitor_tensor_hom]))
    (right_naturality := by intros; exact hom_ext eq_of_eq_one)

variable (R C) in
/-- The linearisation of a monoidal category as a monoidal bicategory. -/
def monoidalBicategory : MonoidalBicategory (Linearisation R C) where
  toTensorAssociator := tensorAssociator R C
  pentagonator := pentagonator R C
  associahedron := pentagonator_associahedron
  tensorUnit := tensorUnit R C
  twoUnitors := twoUnitors R C
  unitPrism₂ _ _ _ := hom_ext eq_of_eq_one
  unitPrism₃ _ _ _ := hom_ext eq_of_eq_one

variable [SymmetricCategory C]

variable (R C) in
/-- The braiding. -/
def braiding : Braiding (tensorAssociator R C) :=
  equivOfNatIso (fun X => β_ X.1.as X.2.as)
    (fun f => BraidedCategory.braiding_naturality f.1.as f.2.as) (fun _ => mul_comm _ _)

variable (R C) in
/-- The hexagonators. -/
def hexagonators : Hexagonators (braiding R C) where
  hexR A B D := cellOfEq (by
    show (α_ A.as B.as D.as).hom ≫ (β_ A.as (B.as ⊗ D.as)).hom ≫ (α_ B.as D.as A.as).hom =
      ((β_ A.as B.as).hom ⊗ₘ 𝟙 D.as) ≫ (α_ B.as A.as D.as).hom ≫ (𝟙 B.as ⊗ₘ (β_ A.as D.as).hom)
    rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_forward])
  hexR_naturality := by intros; exact hom_ext eq_of_eq_one
  hexS A B D := cellOfEq (by
    show (α_ A.as B.as D.as).inv ≫ (β_ (A.as ⊗ B.as) D.as).hom ≫ (α_ D.as A.as B.as).inv =
      (𝟙 A.as ⊗ₘ (β_ B.as D.as).hom) ≫ (α_ A.as D.as B.as).inv ≫ ((β_ A.as D.as).hom ⊗ₘ 𝟙 B.as)
    rw [tensorHom_id, id_tensorHom, BraidedCategory.hexagon_reverse])
  hexS_naturality := by intros; exact hom_ext eq_of_eq_one

variable (R C) in
/-- The syllepsis. -/
def syllepsis : Syllepsis (braiding R C) where
  app A B := cellOfEq (by
    show (β_ A.as B.as).hom = (β_ B.as A.as).inv
    rw [SymmetricCategory.braiding_swap_eq_inv_braiding])
  naturality := by intros; exact hom_ext eq_of_eq_one

variable (R C) in
/-- The linearisation of a symmetric monoidal category as a symmetric monoidal bicategory. -/
def symmetricMonoidalBicategory : SymmetricMonoidalBicategory (tensorAssociator R C)
    (pentagonator R C) pentagonator_associahedron (tensorUnit R C) (twoUnitors R C) where
  unitLaws := ⟨rfl, (monoidalBicategory R C).unitPrism₂, (monoidalBicategory R C).unitPrism₃⟩
  braiding := braiding R C
  hexagonators := hexagonators R C
  shuffleOneThree _ _ _ _ := hom_ext eq_of_eq_one
  shuffleThreeOne _ _ _ _ := hom_ext eq_of_eq_one
  shuffleTwoTwo _ _ _ _ := hom_ext eq_of_eq_one
  breenPolytope _ _ _ := hom_ext eq_of_eq_one
  syllepsis := syllepsis R C
  compatR _ _ _ := hom_ext eq_of_eq_one
  compatS _ _ _ := hom_ext eq_of_eq_one
  symmetric _ _ := hom_ext eq_of_eq_one

end HigherFusion.Linearisation
