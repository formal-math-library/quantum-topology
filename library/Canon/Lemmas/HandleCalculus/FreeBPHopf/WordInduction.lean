/-
Induction on the morphisms of a presented braided category by whiskered generators.
-/
import Canon.CategoryTheory.Monoidal.Presented

/-!
# Induction by layers

Every morphism of a presented braided category on one generator is a composite of layers, each
of which is an operation, or a crossing of two strands or its inverse, between identity strands.
So a property of morphisms that holds for identities and layers and is stable under composition
holds for all morphisms.
-/

universe u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory PROB PROB.Presented

variable {G : ℕ → ℕ → Type u} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}
  (P : ∀ ⦃X Y : Presented R⦄, (X ⟶ Y) → Prop)

/-- A property holds for a morphism in all whiskered positions. -/
def HoldsPlaced ⦃X Y : Presented R⦄ (f : X ⟶ Y) : Prop :=
  ∀ L M : Presented R, P ((L ◁ f) ▷ M)

variable {P} (hid : ∀ X : Presented R, P (𝟙 X))
  (hcomp : ∀ ⦃X Y Z : Presented R⦄ (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))

/-- Juxtaposition of objects is associative. -/
theorem tensorObj_assoc (X Y Z : Presented R) : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) :=
  Presented.ext (Nat.add_assoc _ _ _)

include hid in
/-- Identifications of equal objects hold in all positions. -/
theorem holdsPlaced_eqToHom {X Y : Presented R} (h : X = Y) :
    HoldsPlaced P (eqToHom h) := by
  subst h
  intro L M
  rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
  exact hid _

include hcomp in
/-- Composites of placed morphisms hold in all positions. -/
theorem holdsPlaced_comp {X Y Z : Presented R} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : HoldsPlaced P f)
    (hg : HoldsPlaced P g) : HoldsPlaced P (f ≫ g) := by
  intro L M
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  exact hcomp _ _ (hf L M) (hg L M)

/-- Conjugation by identifications keeps the property. -/
theorem holds_conj {X X' Y Y' : Presented R} (h : X = X') (h' : Y' = Y) {f : X' ⟶ Y'} (hf : P f) :
    P (eqToHom h ≫ f ≫ eqToHom h') := by
  subst h h'
  simpa using hf

/-- Whiskering on the left keeps the property in all positions. -/
theorem holdsPlaced_whiskerLeft (Z : Presented R) {X Y : Presented R} {f : X ⟶ Y}
    (hf : HoldsPlaced P f) : HoldsPlaced P (Z ◁ f) := by
  intro L M
  have h : (L ◁ (Z ◁ f)) ▷ M =
      eqToHom (by rw [tensorObj_assoc L Z X]) ≫ ((L ⊗ Z) ◁ f) ▷ M ≫
        eqToHom (by rw [tensorObj_assoc L Z Y]) := by
    simp [MonoidalCategory.tensor_whiskerLeft, associator_eq]
  rw [h]
  exact holds_conj _ _ (hf _ _)

/-- Whiskering on the right keeps the property in all positions. -/
theorem holdsPlaced_whiskerRight {X Y : Presented R} {f : X ⟶ Y} (Z : Presented R)
    (hf : HoldsPlaced P f) : HoldsPlaced P (f ▷ Z) := by
  intro L M
  have h : (L ◁ (f ▷ Z)) ▷ M =
      eqToHom (by simp only [tensorObj_assoc]) ≫
        (L ◁ f) ▷ (Z ⊗ M) ≫
        eqToHom (by simp only [tensorObj_assoc]) := by
    simp [MonoidalCategory.whiskerRight_tensor, MonoidalCategory.whisker_assoc, associator_eq]
  rw [h]
  exact holds_conj _ _ (hf _ _)

include hid hcomp in
/-- Crossings of a block with one strand hold in all positions. -/
theorem holdsPlaced_braiding_one
    (hbraid : HoldsPlaced P (β_ (⟨1⟩ : Presented R) ⟨1⟩).hom) :
    ∀ n : ℕ, HoldsPlaced P (β_ (⟨n⟩ : Presented R) ⟨1⟩).hom
  | 0 => by
    change HoldsPlaced P (β_ (𝟙_ (Presented R)) (⟨1⟩ : Presented R)).hom
    rw [braiding_tensorUnit_left, leftUnitor_eq, rightUnitor_eq]
    simp only [eqToIso.hom, eqToIso.inv]
    exact holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _) (holdsPlaced_eqToHom hid _)
  | n + 1 => by
    change HoldsPlaced P (β_ ((mk n : Presented R) ⊗ mk 1) (mk 1 : Presented R)).hom
    rw [BraidedCategory.braiding_tensor_left_hom]
    simp only [associator_eq, eqToIso.hom, eqToIso.inv]
    exact holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _)
      (holdsPlaced_comp hcomp (holdsPlaced_whiskerLeft _ hbraid)
      (holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _)
      (holdsPlaced_comp hcomp
        (holdsPlaced_whiskerRight _ (holdsPlaced_braiding_one hbraid n))
        (holdsPlaced_eqToHom hid _))))

include hid hcomp in
/-- Crossings of two blocks hold in all positions. -/
theorem holdsPlaced_braiding (hbraid : HoldsPlaced P (β_ (⟨1⟩ : Presented R) ⟨1⟩).hom) (m : ℕ) :
    ∀ n : ℕ, HoldsPlaced P (β_ (⟨m⟩ : Presented R) ⟨n⟩).hom
  | 0 => by
    change HoldsPlaced P (β_ (⟨m⟩ : Presented R) (𝟙_ (Presented R))).hom
    rw [braiding_tensorUnit_right, leftUnitor_eq, rightUnitor_eq]
    simp only [eqToIso.hom, eqToIso.inv]
    exact holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _) (holdsPlaced_eqToHom hid _)
  | n + 1 => by
    change HoldsPlaced P (β_ (mk m : Presented R) ((mk n : Presented R) ⊗ mk 1)).hom
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp only [associator_eq, eqToIso.hom, eqToIso.inv]
    exact holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _)
      (holdsPlaced_comp hcomp
        (holdsPlaced_whiskerRight _ (holdsPlaced_braiding hbraid m n))
      (holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _)
      (holdsPlaced_comp hcomp
        (holdsPlaced_whiskerLeft _ (holdsPlaced_braiding_one hid hcomp hbraid m))
        (holdsPlaced_eqToHom hid _))))

include hid hcomp in
/-- Inverse crossings of a block with one strand hold in all positions. -/
theorem holdsPlaced_braidingInv_one
    (hbraid : HoldsPlaced P (β_ (⟨1⟩ : Presented R) ⟨1⟩).inv) :
    ∀ n : ℕ, HoldsPlaced P (β_ (⟨n⟩ : Presented R) ⟨1⟩).inv
  | 0 => by
    change HoldsPlaced P (β_ (𝟙_ (Presented R)) (⟨1⟩ : Presented R)).inv
    rw [braiding_inv_tensorUnit_left, leftUnitor_eq, rightUnitor_eq]
    simp only [eqToIso.hom, eqToIso.inv]
    exact holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _) (holdsPlaced_eqToHom hid _)
  | n + 1 => by
    change HoldsPlaced P (β_ ((mk n : Presented R) ⊗ mk 1) (mk 1 : Presented R)).inv
    rw [BraidedCategory.braiding_tensor_left_inv]
    simp only [associator_eq, eqToIso.hom, eqToIso.inv]
    exact holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _)
      (holdsPlaced_comp hcomp
        (holdsPlaced_whiskerRight _ (holdsPlaced_braidingInv_one hbraid n))
      (holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _)
      (holdsPlaced_comp hcomp (holdsPlaced_whiskerLeft _ hbraid)
        (holdsPlaced_eqToHom hid _))))

include hid hcomp in
/-- Inverse crossings of two blocks hold in all positions. -/
theorem holdsPlaced_braidingInv (hbraid : HoldsPlaced P (β_ (⟨1⟩ : Presented R) ⟨1⟩).inv) (m : ℕ) :
    ∀ n : ℕ, HoldsPlaced P (β_ (⟨m⟩ : Presented R) ⟨n⟩).inv
  | 0 => by
    change HoldsPlaced P (β_ (⟨m⟩ : Presented R) (𝟙_ (Presented R))).inv
    rw [braiding_inv_tensorUnit_right, leftUnitor_eq, rightUnitor_eq]
    simp only [eqToIso.hom, eqToIso.inv]
    exact holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _) (holdsPlaced_eqToHom hid _)
  | n + 1 => by
    change HoldsPlaced P (β_ (mk m : Presented R) ((mk n : Presented R) ⊗ mk 1)).inv
    rw [BraidedCategory.braiding_tensor_right_inv]
    simp only [associator_eq, eqToIso.hom, eqToIso.inv]
    exact holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _)
      (holdsPlaced_comp hcomp
        (holdsPlaced_whiskerLeft _ (holdsPlaced_braidingInv_one hid hcomp hbraid m))
      (holdsPlaced_comp hcomp (holdsPlaced_eqToHom hid _)
      (holdsPlaced_comp hcomp
        (holdsPlaced_whiskerRight _ (holdsPlaced_braidingInv hbraid m n))
        (holdsPlaced_eqToHom hid _))))

include hid hcomp in
/-- A property of morphisms that holds for identities and placed generators and is stable under
composition holds for every morphism. -/
theorem presented_induction
    (hop : ∀ {a b : ℕ} (g : G a b),
      HoldsPlaced P (homMk (Word.op g) : (⟨a⟩ : Presented R) ⟶ ⟨b⟩))
    (hbraid : HoldsPlaced P (β_ (⟨1⟩ : Presented R) ⟨1⟩).hom)
    (hbraidInv : HoldsPlaced P (β_ (⟨1⟩ : Presented R) ⟨1⟩).inv)
    {X Y : Presented R} (f : X ⟶ Y) : P f := by
  have key : ∀ {a b : ℕ} (w : Word G a b),
      HoldsPlaced P (homMk w : (⟨a⟩ : Presented R) ⟶ ⟨b⟩) := by
    intro a b w
    induction w with
    | op g => exact hop g
    | id a => exact holdsPlaced_eqToHom hid rfl
    | comp f g hf hg => exact holdsPlaced_comp hcomp hf hg
    | @tensor a b c d f g hf hg =>
      rw [← tensorHom_homMk, MonoidalCategory.tensorHom_def]
      exact holdsPlaced_comp hcomp (holdsPlaced_whiskerRight _ hf)
        (holdsPlaced_whiskerLeft _ hg)
    | braid a b => exact holdsPlaced_braiding hid hcomp hbraid a b
    | braidInv a b => exact holdsPlaced_braidingInv hid hcomp hbraidInv a b
  obtain ⟨w, rfl⟩ := homMk_surjective f
  have h := key w (𝟙_ _) (𝟙_ _)
  rw [MonoidalCategory.id_whiskerLeft, MonoidalCategory.whiskerRight_id, leftUnitor_eq,
    leftUnitor_eq, rightUnitor_eq, rightUnitor_eq] at h
  simp only [eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc] at h
  have h' := holds_conj (P := P)
    (show X = (𝟙_ (Presented R) ⊗ X) ⊗ 𝟙_ (Presented R) from Presented.ext (Nat.zero_add _).symm)
    (show (𝟙_ (Presented R) ⊗ Y) ⊗ 𝟙_ (Presented R) = Y from Presented.ext (Nat.zero_add _)) h
  simpa using h'

end HandleCalculus.FreeBP
