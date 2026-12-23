/-
Partners of a regular morphism in a line.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Partners of a regular morphism in a line

A non-zero von Neumann regular morphism `θ` of a linear category, with a line of morphisms back,
has exactly one `e` there with `θ e θ = θ`, and exactly one with `e θ e = e` but not `θ e θ = θ`.

* `FusionFieldTheory.Dualizable.existsUnique_regular_of_line`.
-/

open CategoryTheory

namespace FusionFieldTheory.Dualizable

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A non-zero regular morphism has one inverse and one degenerate partner in a line. -/
theorem existsUnique_regular_of_line {x y : C} {θ : x ⟶ y} (hθ : θ ≠ 0)
    (hline : ∀ a b : y ⟶ x, a ≠ 0 → ∃ c : k, b = c • a) (h : ∃ g, θ ≫ g ≫ θ = θ) :
    (∃! e : y ⟶ x, θ ≫ e ≫ θ = θ) ∧
      ∃! e : y ⟶ x, e ≫ θ ≫ e = e ∧ θ ≫ e ≫ θ ≠ θ := by
  obtain ⟨g, hg⟩ := h
  have hg₀ : g ≠ 0 := fun h0 => hθ (by rw [← hg, h0, Limits.zero_comp, Limits.comp_zero])
  have act : ∀ c : k, θ ≫ (c • g) ≫ θ = c • θ := fun c => by
    rw [Linear.smul_comp, Linear.comp_smul, hg]
  have one : ∀ c : k, c • θ = θ → c = 1 := fun c hc => smul_left_injective k hθ (by simpa using hc)
  refine ⟨⟨g, hg, fun e he => ?_⟩, 0, ⟨by simp, by simpa using hθ.symm⟩, fun e he => ?_⟩
  · obtain ⟨c, rfl⟩ := hline g e hg₀
    rw [act] at he
    rw [one c he, one_smul]
  · obtain ⟨c, rfl⟩ := hline g e hg₀
    rcases eq_or_ne c 0 with rfl | hc
    · exact zero_smul k g
    refine absurd ?_ he.2
    have h₁ : θ ≫ ((c • g) ≫ θ ≫ (c • g)) ≫ θ = θ ≫ (c • g) ≫ θ := by rw [he.1]
    simp only [Category.assoc] at h₁
    rw [act c] at h₁
    have h₂ : (c • c • θ : x ⟶ y) = c • θ := by
      refine Eq.trans ?_ h₁
      simp [Linear.smul_comp, Linear.comp_smul, hg]
    exact (act c).trans (smul_right_injective _ hc h₂)

end FusionFieldTheory.Dualizable
