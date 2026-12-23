/-
The images of the classes of the fibres under the transport of a family.
-/
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The images of the classes of the fibres

When a space of classes of a family restricts into the images of the classes of two fibres, the
restrictions are injective and the space is as large as those of the fibres, the two images
correspond under the transport and the maps of both fibres are injective.

## Main results

* `LanglandsSatake.transport_conditions`: injectivity and the correspondence of images.
-/


noncomputable section

namespace LanglandsSatake

section Linear

variable {K : Type*} [Field K] {Γ P₀ P₁ V₀ V₁ W : Type*} [AddCommGroup Γ] [Module K Γ]
  [AddCommGroup P₀] [Module K P₀] [AddCommGroup P₁] [Module K P₁] [AddCommGroup V₀] [Module K V₀]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V₀] [FiniteDimensional K V₁]
  {R₀ : Γ →ₗ[K] P₀} {R₁ : Γ →ₗ[K] P₁} {j₀ : V₀ →ₗ[K] P₀} {j₁ : V₁ →ₗ[K] P₁} {jS : W →ₗ[K] Γ}

/-- A map whose composite with an injection lands in the image of a map from a space no larger
has that image, and that map is injective. -/
theorem range_comp_eq_of_le_of_finrank {R : Γ →ₗ[K] P₀} (hR : Function.Injective R)
    (hS : Function.Injective jS) (h : ∀ x, R (jS x) ∈ j₀.range)
    (hd : Module.finrank K V₀ ≤ Module.finrank K W) :
    Function.Injective j₀ ∧ (R ∘ₗ jS).range = j₀.range := by
  have hle : (R ∘ₗ jS).range ≤ j₀.range := by
    rintro _ ⟨x, rfl⟩
    exact h x
  have hW : Module.finrank K (R ∘ₗ jS).range = Module.finrank K W :=
    LinearMap.finrank_range_of_inj (hR.comp hS)
  have hj := j₀.finrank_range_add_finrank_ker
  have hmono := Submodule.finrank_mono hle
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega)),
    Submodule.eq_of_le_of_finrank_le hle (by omega)⟩

/-- **The images correspond.** A space of classes of the family, no smaller than those of the
fibres, whose restrictions lie in the images of both fibres, gives the conditions of the
transport. -/
theorem transport_conditions (h₀ : Function.Injective R₀) (h₁ : Function.Injective R₁)
    (hS : Function.Injective jS) (him₀ : ∀ x, R₀ (jS x) ∈ j₀.range)
    (him₁ : ∀ x, R₁ (jS x) ∈ j₁.range) (hd₀ : Module.finrank K V₀ ≤ Module.finrank K W)
    (hd₁ : Module.finrank K V₁ ≤ Module.finrank K W) :
    Function.Injective j₀ ∧ Function.Injective j₁ ∧
      (j₁.range.comap R₁).map R₀ = j₀.range ∧ Disjoint (j₁.range.comap R₁) R₀.ker := by
  obtain ⟨hj₀, e₀⟩ := range_comp_eq_of_le_of_finrank h₀ hS him₀ hd₀
  obtain ⟨hj₁, e₁⟩ := range_comp_eq_of_le_of_finrank h₁ hS him₁ hd₁
  refine ⟨hj₀, hj₁, ?_, ?_⟩
  · rw [← e₁, LinearMap.range_comp, Submodule.comap_map_eq_of_injective h₁, ← LinearMap.range_comp,
      e₀]
  · rw [LinearMap.ker_eq_bot.2 h₀]
    exact disjoint_bot_right

end Linear

end LanglandsSatake

end
