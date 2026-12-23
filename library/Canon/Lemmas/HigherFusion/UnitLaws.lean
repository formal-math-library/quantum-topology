import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Unit laws of products on objects of a monoidal category

Units of a product are the only idempotents among the isomorphisms out of the unit, which makes
a left unit a right one and the units of two interchanging products agree.

## Main results

* `HigherFusion.right_unit_of_left`: a left unit of an associative product is a right one.
* `HigherFusion.units_eq_of_interchange`: the units of two products that interchange agree.
-/

universe v w

open CategoryTheory MonoidalCategory

noncomputable section

namespace HigherFusion

variable {E : Type w} [Category.{v} E] [MonoidalCategory E]

/-- An object isomorphic to the unit can be cancelled on the right. -/
theorem whiskerRight_cancel {c : E} (u : 𝟙_ E ≅ c) {a b : E} {f g : a ⟶ b}
    (h : f ▷ c = g ▷ c) : f = g := by
  have h' : f ▷ 𝟙_ E = g ▷ 𝟙_ E := by
    rw [← cancel_mono (b ◁ u.hom), ← whisker_exchange, ← whisker_exchange, h]
  rwa [whiskerRight_id, whiskerRight_id, cancel_epi, cancel_mono] at h'

/-- An associative product with a left unit on an object isomorphic to the unit has a right
unit. -/
theorem right_unit_of_left {a c : E} {M : a ⊗ c ⟶ a} [Mono M] {m : c ⊗ c ⟶ c} (u : 𝟙_ E ≅ c)
    (hl : u.hom ▷ c ≫ m = (λ_ c).hom) (h : M ▷ c ≫ M = (α_ a c c).hom ≫ a ◁ m ≫ M) :
    a ◁ u.hom ≫ M = (ρ_ a).hom := by
  refine whiskerRight_cancel u ((cancel_mono M).1 ?_)
  rw [comp_whiskerRight, Category.assoc, h, whisker_assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hl, triangle_assoc]

/-- An idempotent isomorphism out of the unit is the unit. -/
theorem eq_of_idem {X : E} {m : X ⊗ X ⟶ X} (U v : 𝟙_ E ≅ X)
    (hU : (U.hom ⊗ₘ U.hom) ≫ m = (λ_ (𝟙_ E)).hom ≫ U.hom)
    (hv : (v.hom ⊗ₘ v.hom) ≫ m = (λ_ (𝟙_ E)).hom ≫ v.hom) : v = U := by
  let s : 𝟙_ E ≅ 𝟙_ E := v ≪≫ U.symm
  have hs : v.hom = s.hom ≫ U.hom := by simp [s]
  rw [hs, ← tensorHom_comp_tensorHom, Category.assoc, hU, tensorHom_def, Category.assoc,
    leftUnitor_naturality_assoc, unitors_equal, rightUnitor_naturality_assoc,
    cancel_epi, cancel_epi] at hv
  refine Iso.ext ?_
  rw [hs]
  exact hv

/-- The left unit is idempotent. -/
theorem idem_of_left_unit {X : E} {m : X ⊗ X ⟶ X} (U : 𝟙_ E ≅ X)
    (h : U.hom ▷ X ≫ m = (λ_ X).hom) :
    (U.hom ⊗ₘ U.hom) ≫ m = (λ_ (𝟙_ E)).hom ≫ U.hom := by
  rw [tensorHom_def', Category.assoc, h, leftUnitor_naturality]

/-- A product of two idempotents is one, when the exchange of the middle factors is trivial on
them. -/
theorem idem_product {A B X : E} {t : A ⊗ B ⟶ X} {s : X ⊗ X ⟶ X} {sA : A ⊗ A ⟶ A}
    {sB : B ⊗ B ⟶ B} {M : (A ⊗ B) ⊗ (A ⊗ B) ⟶ (A ⊗ A) ⊗ (B ⊗ B)} {a : 𝟙_ E ⟶ A} {b : 𝟙_ E ⟶ B}
    (ha : (a ⊗ₘ a) ≫ sA = (λ_ (𝟙_ E)).hom ≫ a) (hb : (b ⊗ₘ b) ≫ sB = (λ_ (𝟙_ E)).hom ≫ b)
    (hM : ((a ⊗ₘ b) ⊗ₘ (a ⊗ₘ b)) ≫ M = (a ⊗ₘ a) ⊗ₘ (b ⊗ₘ b))
    (h : (t ⊗ₘ t) ≫ s = M ≫ (sA ⊗ₘ sB) ≫ t) :
    (((λ_ (𝟙_ E)).inv ≫ (a ⊗ₘ b) ≫ t) ⊗ₘ ((λ_ (𝟙_ E)).inv ≫ (a ⊗ₘ b) ≫ t)) ≫ s =
      (λ_ (𝟙_ E)).hom ≫ (λ_ (𝟙_ E)).inv ≫ (a ⊗ₘ b) ≫ t := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, h,
    reassoc_of% hM, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, ha, hb, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc]

variable [BraidedCategory E]

/-- The exchange of units is trivial. -/
theorem tensorμ_unit :
    tensorμ (𝟙_ E) (𝟙_ E) (𝟙_ E) (𝟙_ E) = 𝟙 _ := by
  simp only [tensorμ, braiding_tensorUnit_left, unitors_equal]
  monoidal

/-- The inverse exchange of units is trivial. -/
theorem tensorδ_unit :
    tensorδ (𝟙_ E) (𝟙_ E) (𝟙_ E) (𝟙_ E) = 𝟙 _ :=
  ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) tensorμ_unit.symm)).trans
    (tensorδ_tensorμ _ _ _ _)

/-- The exchange is trivial on arrows out of the unit. -/
theorem tensorμ_of_units {A B C D : E} (a : 𝟙_ E ⟶ A) (b : 𝟙_ E ⟶ B) (c : 𝟙_ E ⟶ C)
    (d : 𝟙_ E ⟶ D) :
    ((a ⊗ₘ b) ⊗ₘ (c ⊗ₘ d)) ≫ tensorμ A B C D = (a ⊗ₘ c) ⊗ₘ (b ⊗ₘ d) := by
  rw [tensorμ_natural, tensorμ_unit, Category.id_comp]

/-- The inverse exchange is trivial on arrows out of the unit. -/
theorem tensorδ_of_units {A B C D : E} (a : 𝟙_ E ⟶ A) (b : 𝟙_ E ⟶ B) (c : 𝟙_ E ⟶ C)
    (d : 𝟙_ E ⟶ D) :
    ((a ⊗ₘ c) ⊗ₘ (b ⊗ₘ d)) ≫ tensorδ A B C D = (a ⊗ₘ b) ⊗ₘ (c ⊗ₘ d) := by
  rw [← tensorμ_of_units a b c d, Category.assoc, tensorμ_tensorδ, Category.comp_id]

/-- The units of two products that interchange agree. -/
theorem units_eq_of_interchange {X : E} {m s : X ⊗ X ⟶ X} (U V : 𝟙_ E ≅ X) [IsIso m]
    (hU : (U.hom ⊗ₘ U.hom) ≫ m = (λ_ (𝟙_ E)).hom ≫ U.hom)
    (hV : (V.hom ⊗ₘ V.hom) ≫ s = (λ_ (𝟙_ E)).hom ≫ V.hom)
    (h : (m ⊗ₘ m) ≫ s = tensorμ X X X X ≫ (s ⊗ₘ s) ≫ m) : V = U := by
  have hv := eq_of_idem V ((λ_ (𝟙_ E)).symm ≪≫ (V ⊗ᵢ V) ≪≫ asIso m) hV
    (idem_product hV hV (tensorμ_of_units _ _ _ _) h)
  refine eq_of_idem U V hU ?_
  exact ((congrArg ((λ_ (𝟙_ E)).hom ≫ ·) (congrArg Iso.hom hv).symm).trans
    (Iso.hom_inv_id_assoc _ _)).symm

end HigherFusion

end
