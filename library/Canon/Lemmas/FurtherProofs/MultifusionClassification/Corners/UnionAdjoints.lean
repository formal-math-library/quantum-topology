import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Universal
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Families
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Free
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Unions

/-!
# Adjoints in products and disjoint unions of linear 2-categories

## Main definitions

* `FurtherProofs.GrayCategories.inclusionFun`: the inclusion of a member of a disjoint union.

## Main results

* `FurtherProofs.GrayCategories.hasAdjoints_families`: families of 1-morphisms with adjoints.
* `FurtherProofs.GrayCategories.hasAdjoints_union`: 1-morphisms of a disjoint union.
-/

universe w u

open CategoryTheory Bicategory HigherFusion Limits

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

section

variable {C : Type*} [Bicategory C] [Strict C] {a b : C} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g)
  (ε : g ≫ f ⟶ 𝟙 b)

/-- The left triangle identity without coherence. -/
theorem leftZigzag_eq_iff : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv ↔
    cell (η ▷ f) ++ cell (f ◁ ε) = arr f := by
  have h₁ : cell (leftZigzag η ε) = cell (η ▷ f) ++ cell (f ◁ ε) := by
    rw [Splitting.leftZigzag_eq, Strict.associator_eqToIso, eqToIso.hom, cell_comp_eqToHom_comp]
  have h₂ : cell ((λ_ f).hom ≫ (ρ_ f).inv) = arr f := by
    rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      cell_eqToHom_comp, ← Category.id_comp (eqToHom _), cell_comp_eqToHom]
  rw [← h₁, ← h₂]
  exact ⟨congrArg cell, cell_injective⟩

/-- The right triangle identity without coherence. -/
theorem rightZigzag_eq_iff : rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv ↔
    cell (g ◁ η) ++ cell (ε ▷ g) = arr g := by
  have h₁ : cell (rightZigzag η ε) = cell (g ◁ η) ++ cell (ε ▷ g) := by
    rw [Splitting.rightZigzag_eq, Strict.associator_eqToIso, eqToIso.inv, cell_comp_eqToHom_comp]
  have h₂ : cell ((ρ_ g).hom ≫ (λ_ g).inv) = arr g := by
    rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      cell_eqToHom_comp, ← Category.id_comp (eqToHom _), cell_comp_eqToHom]
  rw [← h₁, ← h₂]
  exact ⟨congrArg cell, cell_injective⟩

end

section

variable {ι : Type} [Finite ι] {B : ι → LinearTwoCat.{w, u} k} {X Y : families B} {F : X ⟶ Y}
  {G : Y ⟶ X}

/-- A family of adjunctions as an adjunction. -/
def familiesAdjunction (adj : ∀ i, Bicategory.Adjunction (B := B i) (F i) (G i)) :
    Bicategory.Adjunction F G where
  unit i := (adj i).unit
  counit i := (adj i).counit
  left_triangle := (leftZigzag_eq_iff _ _).2
    ((cell_comp_eqToHom_comp _ (Strict.assoc F G F) _).symm.trans
      (cell_families_comp (ρ := 𝟙 F) _ fun i =>
        ((leftZigzag_eq_iff _ _).1 (adj i).left_triangle).symm).symm)
  right_triangle := (rightZigzag_eq_iff _ _).2
    ((cell_comp_eqToHom_comp _ (Strict.assoc G F G).symm _).symm.trans
      (cell_families_comp (ρ := 𝟙 G) _ fun i =>
        ((rightZigzag_eq_iff _ _).1 (adj i).right_triangle).symm).symm)

/-- Families of 1-morphisms with adjoints have adjoints. -/
theorem hasAdjoints_families (h : ∀ i {x y : B i} (f : x ⟶ y), HasAdjoints f) (F : X ⟶ Y) :
    HasAdjoints F := by
  choose G hG using fun i => (h i (F i)).1
  choose G' hG' using fun i => (h i (F i)).2
  exact ⟨⟨G, ⟨familiesAdjunction fun i => (hG i).some⟩⟩,
    ⟨G', ⟨familiesAdjunction fun i => (hG' i).some⟩⟩⟩

end

/-- Zero 1-morphisms are adjoint. -/
def zeroAdjunction {B : LinearTwoCat.{w, u} k} {a b : B} {f : a ⟶ b} {g : b ⟶ a} (hf : IsZero f)
    (hg : IsZero g) : f ⊣ g where
  unit := 0
  counit := 0
  left_triangle := (LinearTwoCat.isZero_comp_left (𝟙 a) hf).eq_of_src _ _
  right_triangle := (LinearTwoCat.isZero_comp_right (𝟙 a) hg).eq_of_src _ _

section

variable {J : Type} (B : J → LinearTwoCat.{w, u} k)

/-- The inclusion of a member of a disjoint union. -/
def inclusionFun (j : J) : LinearTwoFun (B j) (union B) (inObj B j) :=
  mkTwoFun _ (inclusion B j) (fun _ _ => ⟨{ }, { }⟩) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => HEq.rfl) (fun _ _ => HEq.rfl)

variable {B}

/-- The zero 1-morphisms are zero. -/
theorem isZero_zeroHom (a b : union B) : IsZero (zeroHom a b) :=
  (IsZero.iff_id_eq_zero _).2 rfl

/-- The 1-morphisms of a disjoint union have adjoints if those of its members have them. -/
theorem hasAdjoints_union (h : ∀ j {x y : B j} (f : x ⟶ y), HasAdjoints f) {a b : union B}
    (F : a ⟶ b) : HasAdjoints F := by
  cases F with
  | zero => exact ⟨⟨_, ⟨zeroAdjunction (isZero_zeroHom a b) (isZero_zeroHom b a)⟩⟩,
      ⟨_, ⟨zeroAdjunction (isZero_zeroHom b a) (isZero_zeroHom a b)⟩⟩⟩
  | of f =>
    obtain ⟨⟨g, ⟨adj⟩⟩, g', ⟨adj'⟩⟩ := h _ f
    exact ⟨⟨_, ⟨MultifusionClassification.mapAdjunction (inclusionFun B _) adj⟩⟩,
      ⟨_, ⟨MultifusionClassification.mapAdjunction (inclusionFun B _) adj'⟩⟩⟩

end

end FurtherProofs.GrayCategories
