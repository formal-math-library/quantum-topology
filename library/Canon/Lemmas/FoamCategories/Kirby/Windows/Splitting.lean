/-
An object split by a birth, a dotted birth and the two deaths.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Canon.Lemmas.FoamCategories.Kirby.Windows.UnitMultiple
import Mathlib.Algebra.Field.Basic

/-!
# Split objects

A circle splits the object it is added to into two copies: the birth and the dotted birth map
into it, the dotted death and the death out of it, with one circle value `θ`.  A map out of a
split object is known by its composites with the two births.

## Main definitions

* `FoamCat.IsSplitting`: the splitting.

## Main results

* `FoamCat.IsSplitting.eq_smul_comp`: a map that kills the birth passes through the death.
* `FoamCat.IsSplitting.eqUpToUnit_death_comp`: the same, up to a unit.
* `FoamCat.IsSplitting.of_iso`: splittings are carried along isomorphisms.
-/

open CategoryTheory

namespace FoamCat

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  {X X₀ Z : C}

/-- The birth `A`, the dotted birth `D`, the dotted death `E` and the death `B` split `Z` with the
circle value `θ`. -/
structure IsSplitting (θ : k) (A : X ⟶ Z) (D : X₀ ⟶ Z) (E : Z ⟶ X) (B : Z ⟶ X₀) : Prop where
  ne_zero : θ ≠ 0
  birth_dot : A ≫ E = θ • 𝟙 X
  dot_death : D ≫ B = θ • 𝟙 X₀
  birth_death : A ≫ B = 0
  split : θ • 𝟙 Z = E ≫ A + B ≫ D

namespace IsSplitting

variable {θ : k} {A : X ⟶ Z} {D : X₀ ⟶ Z} {E : Z ⟶ X} {B : Z ⟶ X₀} (h : IsSplitting θ A D E B)

include h

/-- A map out of a split object is known on the births. -/
theorem hom_ext {Y : C} {f g : Z ⟶ Y} (hA : A ≫ f = A ≫ g) (hD : D ≫ f = D ≫ g) : f = g := by
  have key : ∀ u : Z ⟶ Y, θ • u = E ≫ A ≫ u + B ≫ D ≫ u := fun u => by
    rw [← Category.id_comp u, ← Linear.smul_comp, h.split]
    simp
  refine (IsUnit.smul_left_cancel (Ne.isUnit h.ne_zero)).1 ?_
  rw [key, key, hA, hD]

/-- A map that kills the birth passes through the death. -/
theorem eq_smul_comp {Y : C} {f : Z ⟶ Y} {g : X₀ ⟶ Y} {c : k} (hA : A ≫ f = 0)
    (hD : D ≫ f = c • g) : f = (c / θ) • (B ≫ g) := by
  refine h.hom_ext ?_ ?_
  · rw [hA, Linear.comp_smul, reassoc_of% h.birth_death, Limits.zero_comp, smul_zero]
  · rw [hD, Linear.comp_smul, ← Category.assoc, h.dot_death, Linear.smul_comp, Category.id_comp,
      smul_smul, div_mul_cancel₀ _ h.ne_zero]

/-- A map that kills the birth and takes the dotted birth to a unit times `g` is the death
followed by `g`, up to a unit. -/
theorem eqUpToUnit_death_comp {Y : C} {f : Z ⟶ Y} {g : X₀ ⟶ Y} (hA : A ≫ f = 0)
    (hD : EqUpToUnit k (D ≫ f) g) : EqUpToUnit k f (B ≫ g) := by
  obtain ⟨c, hc⟩ := hD
  exact ⟨c / Units.mk0 θ h.ne_zero, by rw [h.eq_smul_comp hA hc]; simp⟩

/-- **Splittings are carried along isomorphisms.** -/
theorem of_iso {X' X₀' Z' : C} (e : Z ≅ Z') (a : X ≅ X') (a₀ : X₀ ≅ X₀') :
    IsSplitting θ (a.inv ≫ A ≫ e.hom) (a₀.inv ≫ D ≫ e.hom) (e.inv ≫ E ≫ a.hom)
      (e.inv ≫ B ≫ a₀.hom) where
  ne_zero := h.ne_zero
  birth_dot := by simp [reassoc_of% h.birth_dot]
  dot_death := by simp [reassoc_of% h.dot_death]
  birth_death := by simp [reassoc_of% h.birth_death]
  split := by
    have e' := congrArg (fun f => e.inv ≫ f ≫ e.hom) h.split
    simpa [Linear.comp_smul, Linear.smul_comp] using e'

end IsSplitting

end FoamCat
