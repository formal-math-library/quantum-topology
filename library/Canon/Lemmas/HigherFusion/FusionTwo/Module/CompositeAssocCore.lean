import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The pasting behind the associativity equation of a composite of module 2-functors

The associativity equation of a composite of two module 2-functors is deduced from those of the
factors, stated over plain cells of a bicategory: `assoc_left` carries the first side of the
equation and `assoc_right` the second side to the same pasting.

In both statements `hF` is the image of the equation of the first factor, `hG` is the equation of
the second factor, and the other hypotheses say that the cells of the second factor are natural at
the cells of the first.
-/

universe w v u

open CategoryTheory Bicategory

namespace HigherFusion.CompositeAssoc

variable {C : Type u} [Bicategory.{w, v} C]
  {d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ e₁ e₂ e₃ e₄ o₀ o₁ o₂ o₃ o₄ o₅ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ : C}
  {x₀ : d₀ ⟶ o₀} {p : o₀ ⟶ o₁} {q₁ : o₁ ⟶ o₂} {q₂ : o₂ ⟶ o₃} {q₃ : o₃ ⟶ o₄}
  {a₁ : o₁ ⟶ o₅} {a₂ : o₅ ⟶ o₄}
  {r₀ : o₀ ⟶ n₁} {y₁ : n₁ ⟶ o₂} {s₁ : n₁ ⟶ n₂} {s₂ : n₂ ⟶ n₃} {y₂ : n₃ ⟶ o₃}
  {s₃ : n₃ ⟶ n₄} {y₃ : n₄ ⟶ o₄} {s₄ : n₂ ⟶ n₅} {s₅ : n₅ ⟶ n₆} {s₆ : n₆ ⟶ n₄}
  {b₁ : o₀ ⟶ n₇} {u₁ : n₇ ⟶ n₈} {y₄ : n₈ ⟶ o₅} {b₂ : n₇ ⟶ n₅} {b₂' : n₈ ⟶ n₆}
  {R : d₀ ⟶ d₁} {x₁ : d₁ ⟶ n₁} {D₁ : d₁ ⟶ d₂} {D₂ : d₂ ⟶ d₃} {x₂ : d₃ ⟶ n₂}
  {D₄ : d₂ ⟶ d₅} {D₃ : d₃ ⟶ d₄} {x₃ : d₄ ⟶ n₅} {D₅ : d₅ ⟶ d₆} {D₆ : d₆ ⟶ d₄}
  {c₁ : d₀ ⟶ d₇} {D₇ : d₇ ⟶ d₈} {x₄ : d₈ ⟶ n₇} {c₂ : d₇ ⟶ d₅} {c₂' : d₈ ⟶ d₆}
  {U : d₈ ⟶ d₉} {x₅ : d₉ ⟶ n₈} {c₂'' : d₉ ⟶ e₁} {V₆ : e₁ ⟶ e₂} {x₆ : e₂ ⟶ n₆}
  {S₆ : e₂ ⟶ e₃} {x₇ : e₃ ⟶ n₄} {S₅ : d₆ ⟶ e₁} {W₅ : d₄ ⟶ e₂} {t₁' : d₇ ⟶ d₉}
  {t₁ : d₅ ⟶ e₁} {t₂ : e₁ ⟶ e₃} {S₂ : d₃ ⟶ e₄} {x₈ : e₄ ⟶ n₃} {T₂ : d₂ ⟶ e₄}
  {S₃ : e₄ ⟶ e₃}

/-- The common value of the two sides. -/
abbrev normalForm (πA : q₁ ≫ q₂ ≫ q₃ ⟶ a₁ ≫ a₂) (ω₂ : p ≫ a₁ ⟶ b₁ ≫ u₁ ≫ y₄)
    (ω₃ : y₄ ≫ a₂ ⟶ b₂' ≫ s₆ ≫ y₃) (ν : u₁ ≫ b₂' ⟶ b₂ ≫ s₅)
    (g₅ : x₀ ≫ b₁ ⟶ c₁ ≫ D₇ ≫ x₄) (g₆ : x₄ ≫ b₂ ⟶ c₂' ≫ D₆ ≫ x₃)
    (νX : D₇ ≫ c₂' ⟶ c₂ ≫ D₅) (ny₅ : x₃ ≫ s₅ ⟶ W₅ ≫ x₆) (ny₂ : x₆ ≫ s₆ ⟶ S₆ ≫ x₇)
    (ny₄ : D₆ ≫ W₅ ⟶ S₅ ≫ V₆) (M₃ : D₅ ≫ S₅ ⟶ t₁) (M₂ : V₆ ≫ S₆ ⟶ t₂) :
    x₀ ≫ p ≫ q₁ ≫ q₂ ≫ q₃ ⟶ c₁ ≫ c₂ ≫ t₁ ≫ t₂ ≫ x₇ ≫ y₃ :=
  𝟙 _ ⊗≫ x₀ ◁ (𝟙 (p ≫ q₁ ≫ q₂ ≫ q₃) ⊗≫ p ◁ πA ⊗≫ ω₂ ▷ a₂ ⊗≫ (b₁ ≫ u₁) ◁ ω₃ ⊗≫
      b₁ ◁ ν ▷ (s₆ ≫ y₃) ⊗≫ 𝟙 (b₁ ≫ b₂ ≫ s₅ ≫ s₆ ≫ y₃)) ⊗≫
    g₅ ▷ (b₂ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫ (c₁ ≫ D₇) ◁ g₆ ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
    c₁ ◁ νX ▷ (D₆ ≫ x₃ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫
    (c₁ ≫ c₂ ≫ D₅ ≫ D₆) ◁ ny₅ ▷ (s₆ ≫ y₃) ⊗≫ (c₁ ≫ c₂ ≫ D₅ ≫ D₆ ≫ W₅) ◁ ny₂ ▷ y₃ ⊗≫
    (c₁ ≫ c₂ ≫ D₅) ◁ ny₄ ▷ (S₆ ≫ x₇ ≫ y₃) ⊗≫ (c₁ ≫ c₂) ◁ M₃ ▷ (V₆ ≫ S₆ ≫ x₇ ≫ y₃) ⊗≫
    (c₁ ≫ c₂ ≫ t₁) ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫ 𝟙 _

/-- The first side. -/
theorem assoc_left (σ₁ : p ≫ q₁ ⟶ r₀ ≫ y₁) (ω₁ : y₁ ≫ q₂ ⟶ s₁ ≫ s₂ ≫ y₂)
    (σ₂ : y₂ ≫ q₃ ⟶ s₃ ≫ y₃) (μ : s₂ ≫ s₃ ⟶ s₄ ≫ s₅ ≫ s₆) (πB : r₀ ≫ s₁ ≫ s₄ ⟶ b₁ ≫ b₂)
    (πA : q₁ ≫ q₂ ≫ q₃ ⟶ a₁ ≫ a₂) (ω₂ : p ≫ a₁ ⟶ b₁ ≫ u₁ ≫ y₄)
    (ω₃ : y₄ ≫ a₂ ⟶ b₂' ≫ s₆ ≫ y₃) (ν : u₁ ≫ b₂' ⟶ b₂ ≫ s₅)
    (g₁ : x₀ ≫ r₀ ⟶ R ≫ x₁) (g₂ : x₁ ≫ s₁ ⟶ D₁ ≫ D₂ ≫ x₂) (g₃ : x₂ ≫ s₄ ⟶ D₃ ≫ x₃)
    (g₄ : D₂ ≫ D₃ ⟶ D₄ ≫ D₅ ≫ D₆) (πD : R ≫ D₁ ≫ D₄ ⟶ c₁ ≫ c₂)
    (g₅ : x₀ ≫ b₁ ⟶ c₁ ≫ D₇ ≫ x₄) (g₆ : x₄ ≫ b₂ ⟶ c₂' ≫ D₆ ≫ x₃)
    (νX : D₇ ≫ c₂' ⟶ c₂ ≫ D₅) (ny₅ : x₃ ≫ s₅ ⟶ W₅ ≫ x₆) (ny₂ : x₆ ≫ s₆ ⟶ S₆ ≫ x₇)
    (ny₄ : D₆ ≫ W₅ ⟶ S₅ ≫ V₆) (ny₆ : x₂ ≫ s₂ ⟶ S₂ ≫ x₈) (ny₇ : x₈ ≫ s₃ ⟶ S₃ ≫ x₇)
    (μ' : S₂ ≫ S₃ ⟶ D₃ ≫ W₅ ≫ S₆) (M₄ : D₂ ≫ S₂ ⟶ T₂) (C₄ : T₂ ≫ S₃ ⟶ D₄ ≫ t₁ ≫ t₂)
    (M₃ : D₅ ≫ S₅ ⟶ t₁) (M₂ : V₆ ≫ S₆ ⟶ t₂)
    (hF : 𝟙 (p ≫ q₁ ≫ q₂ ≫ q₃) ⊗≫ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ r₀ ◁ ω₁ ▷ q₃ ⊗≫
        (r₀ ≫ s₁ ≫ s₂) ◁ σ₂ ⊗≫ (r₀ ≫ s₁) ◁ μ ▷ y₃ ⊗≫ πB ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
        𝟙 (b₁ ≫ b₂ ≫ s₅ ≫ s₆ ≫ y₃) =
      𝟙 _ ⊗≫ p ◁ πA ⊗≫ ω₂ ▷ a₂ ⊗≫ (b₁ ≫ u₁) ◁ ω₃ ⊗≫ b₁ ◁ ν ▷ (s₆ ≫ y₃) ⊗≫ 𝟙 _)
    (hG : 𝟙 (x₀ ≫ r₀ ≫ s₁ ≫ s₄) ⊗≫ g₁ ▷ (s₁ ≫ s₄) ⊗≫ R ◁ g₂ ▷ s₄ ⊗≫
        (R ≫ D₁ ≫ D₂) ◁ g₃ ⊗≫ (R ≫ D₁) ◁ g₄ ▷ x₃ ⊗≫ πD ▷ (D₅ ≫ D₆ ≫ x₃) ⊗≫
        𝟙 (c₁ ≫ c₂ ≫ D₅ ≫ D₆ ≫ x₃) =
      𝟙 _ ⊗≫ x₀ ◁ πB ⊗≫ g₅ ▷ b₂ ⊗≫ (c₁ ≫ D₇) ◁ g₆ ⊗≫ c₁ ◁ νX ▷ (D₆ ≫ x₃) ⊗≫ 𝟙 _)
    (hN : 𝟙 (x₂ ≫ s₂ ≫ s₃) ⊗≫ ny₆ ▷ s₃ ⊗≫ S₂ ◁ ny₇ ⊗≫ μ' ▷ x₇ ⊗≫
        𝟙 (D₃ ≫ W₅ ≫ S₆ ≫ x₇) =
      𝟙 _ ⊗≫ x₂ ◁ μ ⊗≫ g₃ ▷ (s₅ ≫ s₆) ⊗≫ D₃ ◁ ny₅ ▷ s₆ ⊗≫ (D₃ ≫ W₅) ◁ ny₂ ⊗≫ 𝟙 _)
    (hC : 𝟙 (D₂ ≫ S₂ ≫ S₃) ⊗≫ M₄ ▷ S₃ ⊗≫ C₄ =
      𝟙 _ ⊗≫ D₂ ◁ μ' ⊗≫ g₄ ▷ (W₅ ≫ S₆) ⊗≫ (D₄ ≫ D₅) ◁ ny₄ ▷ S₆ ⊗≫
        D₄ ◁ M₃ ▷ (V₆ ≫ S₆) ⊗≫ (D₄ ≫ t₁) ◁ M₂ ⊗≫ 𝟙 _) :
    𝟙 _ ⊗≫ x₀ ◁ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ g₁ ▷ (y₁ ≫ q₂ ≫ q₃) ⊗≫ (R ≫ x₁) ◁ ω₁ ▷ q₃ ⊗≫
        R ◁ g₂ ▷ (s₂ ≫ y₂ ≫ q₃) ⊗≫ (R ≫ D₁ ≫ D₂) ◁ ny₆ ▷ (y₂ ≫ q₃) ⊗≫
        (R ≫ D₁) ◁ M₄ ▷ (x₈ ≫ y₂ ≫ q₃) ⊗≫ (R ≫ D₁ ≫ T₂ ≫ x₈) ◁ σ₂ ⊗≫
        (R ≫ D₁ ≫ T₂) ◁ ny₇ ▷ y₃ ⊗≫ (R ≫ D₁) ◁ C₄ ▷ (x₇ ≫ y₃) ⊗≫
        πD ▷ (t₁ ≫ t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ =
      normalForm (S₅ := S₅) πA ω₂ ω₃ ν g₅ g₆ νX ny₅ ny₂ ny₄ M₃ M₂ := by
  calc _ = 𝟙 _ ⊗≫ x₀ ◁ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ g₁ ▷ (y₁ ≫ q₂ ≫ q₃) ⊗≫ (R ≫ x₁) ◁ ω₁ ▷ q₃ ⊗≫
        R ◁ g₂ ▷ (s₂ ≫ y₂ ≫ q₃) ⊗≫ (R ≫ D₁ ≫ D₂) ◁ ny₆ ▷ (y₂ ≫ q₃) ⊗≫
        (R ≫ D₁) ◁ (M₄ ▷ (x₈ ≫ y₂ ≫ q₃) ≫ T₂ ◁ (x₈ ◁ σ₂)) ⊗≫
        (R ≫ D₁ ≫ T₂) ◁ ny₇ ▷ y₃ ⊗≫ (R ≫ D₁) ◁ C₄ ▷ (x₇ ≫ y₃) ⊗≫
        πD ▷ (t₁ ≫ t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ g₁ ▷ (y₁ ≫ q₂ ≫ q₃) ⊗≫ (R ≫ x₁) ◁ ω₁ ▷ q₃ ⊗≫
        R ◁ g₂ ▷ (s₂ ≫ y₂ ≫ q₃) ⊗≫
        (R ≫ D₁ ≫ D₂) ◁ (ny₆ ▷ (y₂ ≫ q₃) ≫ (S₂ ≫ x₈) ◁ σ₂) ⊗≫
        (R ≫ D₁) ◁ (M₄ ▷ (x₈ ≫ s₃) ≫ T₂ ◁ ny₇) ▷ y₃ ⊗≫ (R ≫ D₁) ◁ C₄ ▷ (x₇ ≫ y₃) ⊗≫
        πD ▷ (t₁ ≫ t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange M₄ (x₈ ◁ σ₂)]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ g₁ ▷ (y₁ ≫ q₂ ≫ q₃) ⊗≫ (R ≫ x₁) ◁ ω₁ ▷ q₃ ⊗≫
        R ◁ (g₂ ▷ (s₂ ≫ y₂ ≫ q₃) ≫ (D₁ ≫ D₂ ≫ x₂) ◁ (s₂ ◁ σ₂)) ⊗≫
        (R ≫ D₁ ≫ D₂) ◁ ny₆ ▷ (s₃ ≫ y₃) ⊗≫ (R ≫ D₁ ≫ D₂ ≫ S₂) ◁ ny₇ ▷ y₃ ⊗≫
        (R ≫ D₁) ◁ (𝟙 (D₂ ≫ S₂ ≫ S₃) ⊗≫ M₄ ▷ S₃ ⊗≫ C₄) ▷ (x₇ ≫ y₃) ⊗≫
        πD ▷ (t₁ ≫ t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange ny₆ σ₂, ← whisker_exchange M₄ ny₇]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ σ₁ ▷ (q₂ ≫ q₃) ⊗≫
        (g₁ ▷ (y₁ ≫ q₂ ≫ q₃) ≫
          (R ≫ x₁) ◁ (𝟙 (y₁ ≫ q₂ ≫ q₃) ⊗≫ ω₁ ▷ q₃ ⊗≫ (s₁ ≫ s₂) ◁ σ₂ ⊗≫
            𝟙 (s₁ ≫ s₂ ≫ s₃ ≫ y₃))) ⊗≫
        R ◁ g₂ ▷ (s₂ ≫ s₃ ≫ y₃) ⊗≫
        (R ≫ D₁ ≫ D₂) ◁ (𝟙 (x₂ ≫ s₂ ≫ s₃) ⊗≫ ny₆ ▷ s₃ ⊗≫ S₂ ◁ ny₇ ⊗≫ μ' ▷ x₇ ⊗≫
          𝟙 (D₃ ≫ W₅ ≫ S₆ ≫ x₇)) ▷ y₃ ⊗≫
        (R ≫ D₁) ◁ (g₄ ▷ (W₅ ≫ S₆) ⊗≫ (D₄ ≫ D₅) ◁ ny₄ ▷ S₆ ⊗≫
          D₄ ◁ M₃ ▷ (V₆ ≫ S₆) ⊗≫ (D₄ ≫ t₁) ◁ M₂) ▷ (x₇ ≫ y₃) ⊗≫
        πD ▷ (t₁ ≫ t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [hC, ← whisker_exchange g₂ (s₂ ◁ σ₂)]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ (x₀ ≫ r₀) ◁ ω₁ ▷ q₃ ⊗≫
        (x₀ ≫ r₀ ≫ s₁ ≫ s₂) ◁ σ₂ ⊗≫ g₁ ▷ (s₁ ≫ s₂ ≫ s₃ ≫ y₃) ⊗≫
        R ◁ (g₂ ▷ (s₂ ≫ s₃ ≫ y₃) ≫ (D₁ ≫ D₂ ≫ x₂) ◁ ((α_ s₂ s₃ y₃).inv ≫ μ ▷ y₃)) ⊗≫
        (R ≫ D₁ ≫ D₂) ◁ g₃ ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
        (R ≫ D₁) ◁ ((D₂ ≫ D₃) ◁ (𝟙 (x₃ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫ ny₅ ▷ (s₆ ≫ y₃) ⊗≫
            W₅ ◁ ny₂ ▷ y₃ ⊗≫ 𝟙 (W₅ ≫ S₆ ≫ x₇ ≫ y₃)) ≫
          g₄ ▷ (W₅ ≫ S₆ ≫ x₇ ≫ y₃)) ⊗≫
        (R ≫ D₁ ≫ D₄ ≫ D₅) ◁ ny₄ ▷ (S₆ ≫ x₇ ≫ y₃) ⊗≫
        (R ≫ D₁ ≫ D₄) ◁ M₃ ▷ (V₆ ≫ S₆ ≫ x₇ ≫ y₃) ⊗≫
        (R ≫ D₁ ≫ D₄ ≫ t₁) ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫
        πD ▷ (t₁ ≫ t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [hN, ← whisker_exchange g₁]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ (x₀ ≫ r₀) ◁ ω₁ ▷ q₃ ⊗≫
        (x₀ ≫ r₀ ≫ s₁ ≫ s₂) ◁ σ₂ ⊗≫
        (g₁ ▷ (s₁ ≫ s₂ ≫ s₃ ≫ y₃) ≫
          (R ≫ x₁) ◁ (s₁ ◁ ((α_ s₂ s₃ y₃).inv ≫ μ ▷ y₃))) ⊗≫
        R ◁ g₂ ▷ (s₄ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫ (R ≫ D₁ ≫ D₂) ◁ g₃ ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
        (R ≫ D₁) ◁ g₄ ▷ (x₃ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫
        ((R ≫ D₁ ≫ D₄) ◁ (𝟙 (D₅ ≫ D₆ ≫ x₃ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫
            (D₅ ≫ D₆) ◁ ny₅ ▷ (s₆ ≫ y₃) ⊗≫ (D₅ ≫ D₆ ≫ W₅) ◁ ny₂ ▷ y₃ ⊗≫
            D₅ ◁ ny₄ ▷ (S₆ ≫ x₇ ≫ y₃) ⊗≫ M₃ ▷ (V₆ ≫ S₆ ≫ x₇ ≫ y₃) ⊗≫
            t₁ ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ x₇ ≫ y₃)) ≫
          πD ▷ (t₁ ≫ t₂ ≫ x₇ ≫ y₃)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange g₂, whisker_exchange g₄]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ (x₀ ≫ r₀) ◁ ω₁ ▷ q₃ ⊗≫
        (x₀ ≫ r₀ ≫ s₁ ≫ s₂) ◁ σ₂ ⊗≫ (x₀ ≫ r₀ ≫ s₁) ◁ μ ▷ y₃ ⊗≫
        (𝟙 (x₀ ≫ r₀ ≫ s₁ ≫ s₄) ⊗≫ g₁ ▷ (s₁ ≫ s₄) ⊗≫ R ◁ g₂ ▷ s₄ ⊗≫
          (R ≫ D₁ ≫ D₂) ◁ g₃ ⊗≫ (R ≫ D₁) ◁ g₄ ▷ x₃ ⊗≫ πD ▷ (D₅ ≫ D₆ ≫ x₃) ⊗≫
          𝟙 (c₁ ≫ c₂ ≫ D₅ ≫ D₆ ≫ x₃)) ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
        (c₁ ≫ c₂) ◁ (𝟙 (D₅ ≫ D₆ ≫ x₃ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫
            (D₅ ≫ D₆) ◁ ny₅ ▷ (s₆ ≫ y₃) ⊗≫ (D₅ ≫ D₆ ≫ W₅) ◁ ny₂ ▷ y₃ ⊗≫
            D₅ ◁ ny₄ ▷ (S₆ ≫ x₇ ≫ y₃) ⊗≫ M₃ ▷ (V₆ ≫ S₆ ≫ x₇ ≫ y₃) ⊗≫
            t₁ ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫ 𝟙 (t₁ ≫ t₂ ≫ x₇ ≫ y₃)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange g₁, whisker_exchange πD]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ (𝟙 (p ≫ q₁ ≫ q₂ ≫ q₃) ⊗≫ σ₁ ▷ (q₂ ≫ q₃) ⊗≫ r₀ ◁ ω₁ ▷ q₃ ⊗≫
          (r₀ ≫ s₁ ≫ s₂) ◁ σ₂ ⊗≫ (r₀ ≫ s₁) ◁ μ ▷ y₃ ⊗≫ πB ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
          𝟙 (b₁ ≫ b₂ ≫ s₅ ≫ s₆ ≫ y₃)) ⊗≫
        g₅ ▷ (b₂ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫ (c₁ ≫ D₇) ◁ g₆ ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
        c₁ ◁ νX ▷ (D₆ ≫ x₃ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫
        (c₁ ≫ c₂ ≫ D₅ ≫ D₆) ◁ ny₅ ▷ (s₆ ≫ y₃) ⊗≫ (c₁ ≫ c₂ ≫ D₅ ≫ D₆ ≫ W₅) ◁ ny₂ ▷ y₃ ⊗≫
        (c₁ ≫ c₂ ≫ D₅) ◁ ny₄ ▷ (S₆ ≫ x₇ ≫ y₃) ⊗≫
        (c₁ ≫ c₂) ◁ M₃ ▷ (V₆ ≫ S₆ ≫ x₇ ≫ y₃) ⊗≫
        (c₁ ≫ c₂ ≫ t₁) ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [hG]
        bicategory
    _ = _ := by
        rw [hF]

/-- The second side. -/
theorem assoc_right (πA : q₁ ≫ q₂ ≫ q₃ ⟶ a₁ ≫ a₂) (ω₂ : p ≫ a₁ ⟶ b₁ ≫ u₁ ≫ y₄)
    (ω₃ : y₄ ≫ a₂ ⟶ b₂' ≫ s₆ ≫ y₃) (ν : u₁ ≫ b₂' ⟶ b₂ ≫ s₅)
    (g₅ : x₀ ≫ b₁ ⟶ c₁ ≫ D₇ ≫ x₄) (g₆ : x₄ ≫ b₂ ⟶ c₂' ≫ D₆ ≫ x₃)
    (νX : D₇ ≫ c₂' ⟶ c₂ ≫ D₅) (ny₅ : x₃ ≫ s₅ ⟶ W₅ ≫ x₆) (ny₂ : x₆ ≫ s₆ ⟶ S₆ ≫ x₇)
    (ny₄ : D₆ ≫ W₅ ⟶ S₅ ≫ V₆) (ny₁ : x₄ ≫ u₁ ⟶ U ≫ x₅)
    (g₆' : x₅ ≫ b₂' ⟶ c₂'' ≫ V₆ ≫ x₆) (νY : U ≫ c₂'' ⟶ c₂' ≫ S₅)
    (νC : t₁' ≫ c₂'' ⟶ c₂ ≫ t₁) (M₁ : D₇ ≫ U ⟶ t₁') (M₃ : D₅ ≫ S₅ ⟶ t₁)
    (M₂ : V₆ ≫ S₆ ⟶ t₂)
    (hω : 𝟙 (x₄ ≫ u₁ ≫ b₂') ⊗≫ ny₁ ▷ b₂' ⊗≫ U ◁ g₆' ⊗≫ νY ▷ (V₆ ≫ x₆) ⊗≫
        𝟙 (c₂' ≫ S₅ ≫ V₆ ≫ x₆) =
      𝟙 _ ⊗≫ x₄ ◁ ν ⊗≫ g₆ ▷ s₅ ⊗≫ (c₂' ≫ D₆) ◁ ny₅ ⊗≫ c₂' ◁ ny₄ ▷ x₆ ⊗≫ 𝟙 _)
    (hν : 𝟙 (D₇ ≫ U ≫ c₂'') ⊗≫ M₁ ▷ c₂'' ⊗≫ νC =
      𝟙 _ ⊗≫ D₇ ◁ νY ⊗≫ νX ▷ S₅ ⊗≫ c₂ ◁ M₃) :
    𝟙 _ ⊗≫ x₀ ◁ p ◁ πA ⊗≫ x₀ ◁ ω₂ ▷ a₂ ⊗≫ g₅ ▷ (u₁ ≫ y₄ ≫ a₂) ⊗≫
        (c₁ ≫ D₇) ◁ ny₁ ▷ (y₄ ≫ a₂) ⊗≫ c₁ ◁ M₁ ▷ (x₅ ≫ y₄ ≫ a₂) ⊗≫
        (c₁ ≫ t₁' ≫ x₅) ◁ ω₃ ⊗≫ (c₁ ≫ t₁') ◁ g₆' ▷ (s₆ ≫ y₃) ⊗≫
        (c₁ ≫ t₁' ≫ c₂'' ≫ V₆) ◁ ny₂ ▷ y₃ ⊗≫ (c₁ ≫ t₁' ≫ c₂'') ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫
        c₁ ◁ νC ▷ (t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ =
      normalForm (S₅ := S₅) πA ω₂ ω₃ ν g₅ g₆ νX ny₅ ny₂ ny₄ M₃ M₂ := by
  calc _ = 𝟙 _ ⊗≫ x₀ ◁ p ◁ πA ⊗≫ x₀ ◁ ω₂ ▷ a₂ ⊗≫ g₅ ▷ (u₁ ≫ y₄ ≫ a₂) ⊗≫
        (c₁ ≫ D₇) ◁ ny₁ ▷ (y₄ ≫ a₂) ⊗≫
        c₁ ◁ (M₁ ▷ (x₅ ≫ y₄ ≫ a₂) ≫ t₁' ◁ (x₅ ◁ ω₃)) ⊗≫
        (c₁ ≫ t₁') ◁ g₆' ▷ (s₆ ≫ y₃) ⊗≫
        (c₁ ≫ t₁' ≫ c₂'' ≫ V₆) ◁ ny₂ ▷ y₃ ⊗≫ (c₁ ≫ t₁' ≫ c₂'') ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫
        c₁ ◁ νC ▷ (t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ p ◁ πA ⊗≫ x₀ ◁ ω₂ ▷ a₂ ⊗≫ g₅ ▷ (u₁ ≫ y₄ ≫ a₂) ⊗≫
        (c₁ ≫ D₇) ◁ (ny₁ ▷ (y₄ ≫ a₂) ≫ (U ≫ x₅) ◁ ω₃) ⊗≫
        c₁ ◁ (M₁ ▷ (x₅ ≫ b₂' ≫ s₆ ≫ y₃) ≫ t₁' ◁ (𝟙 (x₅ ≫ b₂' ≫ s₆ ≫ y₃) ⊗≫
          g₆' ▷ (s₆ ≫ y₃) ⊗≫ (c₂'' ≫ V₆) ◁ ny₂ ▷ y₃ ⊗≫ c₂'' ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫
          𝟙 (c₂'' ≫ t₂ ≫ x₇ ≫ y₃))) ⊗≫
        c₁ ◁ νC ▷ (t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange M₁ (x₅ ◁ ω₃)]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ p ◁ πA ⊗≫ x₀ ◁ ω₂ ▷ a₂ ⊗≫
        (g₅ ▷ (u₁ ≫ y₄ ≫ a₂) ≫ (c₁ ≫ D₇ ≫ x₄) ◁ (u₁ ◁ ω₃)) ⊗≫
        (c₁ ≫ D₇) ◁ ny₁ ▷ (b₂' ≫ s₆ ≫ y₃) ⊗≫ (c₁ ≫ D₇ ≫ U) ◁ g₆' ▷ (s₆ ≫ y₃) ⊗≫
        (c₁ ≫ D₇ ≫ U ≫ c₂'' ≫ V₆) ◁ ny₂ ▷ y₃ ⊗≫
        (c₁ ≫ D₇ ≫ U ≫ c₂'') ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫
        c₁ ◁ (𝟙 (D₇ ≫ U ≫ c₂'') ⊗≫ M₁ ▷ c₂'' ⊗≫ νC) ▷ (t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange ny₁, ← whisker_exchange M₁]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ p ◁ πA ⊗≫ x₀ ◁ ω₂ ▷ a₂ ⊗≫ (x₀ ≫ b₁ ≫ u₁) ◁ ω₃ ⊗≫
        g₅ ▷ (u₁ ≫ b₂' ≫ s₆ ≫ y₃) ⊗≫
        (c₁ ≫ D₇) ◁ ny₁ ▷ (b₂' ≫ s₆ ≫ y₃) ⊗≫ (c₁ ≫ D₇ ≫ U) ◁ g₆' ▷ (s₆ ≫ y₃) ⊗≫
        (c₁ ≫ D₇) ◁ ((U ≫ c₂'') ◁ (𝟙 (V₆ ≫ x₆ ≫ s₆ ≫ y₃) ⊗≫ V₆ ◁ ny₂ ▷ y₃ ⊗≫
            M₂ ▷ (x₇ ≫ y₃) ⊗≫ 𝟙 (t₂ ≫ x₇ ≫ y₃)) ≫ νY ▷ (t₂ ≫ x₇ ≫ y₃)) ⊗≫
        c₁ ◁ νX ▷ (S₅ ≫ t₂ ≫ x₇ ≫ y₃) ⊗≫ (c₁ ≫ c₂) ◁ M₃ ▷ (t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [hν, ← whisker_exchange g₅]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ p ◁ πA ⊗≫ x₀ ◁ ω₂ ▷ a₂ ⊗≫ (x₀ ≫ b₁ ≫ u₁) ◁ ω₃ ⊗≫
        g₅ ▷ (u₁ ≫ b₂' ≫ s₆ ≫ y₃) ⊗≫
        (c₁ ≫ D₇) ◁ (𝟙 (x₄ ≫ u₁ ≫ b₂') ⊗≫ ny₁ ▷ b₂' ⊗≫ U ◁ g₆' ⊗≫ νY ▷ (V₆ ≫ x₆) ⊗≫
          𝟙 (c₂' ≫ S₅ ≫ V₆ ≫ x₆)) ▷ (s₆ ≫ y₃) ⊗≫
        (c₁ ≫ D₇ ≫ c₂' ≫ S₅ ≫ V₆) ◁ ny₂ ▷ y₃ ⊗≫
        (c₁ ≫ D₇ ≫ c₂' ≫ S₅) ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫
        c₁ ◁ νX ▷ (S₅ ≫ t₂ ≫ x₇ ≫ y₃) ⊗≫ (c₁ ≫ c₂) ◁ M₃ ▷ (t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange νY]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ p ◁ πA ⊗≫ x₀ ◁ ω₂ ▷ a₂ ⊗≫ (x₀ ≫ b₁ ≫ u₁) ◁ ω₃ ⊗≫
        (g₅ ▷ (u₁ ≫ b₂' ≫ s₆ ≫ y₃) ≫
          (c₁ ≫ D₇ ≫ x₄) ◁ ((α_ u₁ b₂' (s₆ ≫ y₃)).inv ≫ ν ▷ (s₆ ≫ y₃))) ⊗≫
        (c₁ ≫ D₇) ◁ g₆ ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
        c₁ ◁ ((D₇ ≫ c₂') ◁ (𝟙 (D₆ ≫ x₃ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫ D₆ ◁ ny₅ ▷ (s₆ ≫ y₃) ⊗≫
            (ny₄ ▷ (x₆ ≫ s₆) ≫ (S₅ ≫ V₆) ◁ ny₂) ▷ y₃ ⊗≫ S₅ ◁ M₂ ▷ (x₇ ≫ y₃) ⊗≫
            𝟙 (S₅ ≫ t₂ ≫ x₇ ≫ y₃)) ≫ νX ▷ (S₅ ≫ t₂ ≫ x₇ ≫ y₃)) ⊗≫
        (c₁ ≫ c₂) ◁ M₃ ▷ (t₂ ≫ x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [hω]
        bicategory
    _ = 𝟙 _ ⊗≫ x₀ ◁ p ◁ πA ⊗≫ x₀ ◁ ω₂ ▷ a₂ ⊗≫ (x₀ ≫ b₁ ≫ u₁) ◁ ω₃ ⊗≫
        (x₀ ≫ b₁) ◁ ν ▷ (s₆ ≫ y₃) ⊗≫ g₅ ▷ (b₂ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫
        (c₁ ≫ D₇) ◁ g₆ ▷ (s₅ ≫ s₆ ≫ y₃) ⊗≫
        c₁ ◁ νX ▷ (D₆ ≫ x₃ ≫ s₅ ≫ s₆ ≫ y₃) ⊗≫
        (c₁ ≫ c₂ ≫ D₅ ≫ D₆) ◁ ny₅ ▷ (s₆ ≫ y₃) ⊗≫ (c₁ ≫ c₂ ≫ D₅ ≫ D₆ ≫ W₅) ◁ ny₂ ▷ y₃ ⊗≫
        (c₁ ≫ c₂ ≫ D₅) ◁ ny₄ ▷ (S₆ ≫ x₇ ≫ y₃) ⊗≫
        (c₁ ≫ c₂) ◁ ((D₅ ≫ S₅) ◁ M₂ ≫ M₃ ▷ t₂) ▷ (x₇ ≫ y₃) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange g₅, whisker_exchange νX, ← whisker_exchange ny₄]
        bicategory
    _ = _ := by
        rw [whisker_exchange M₃]
        bicategory

end HigherFusion.CompositeAssoc
