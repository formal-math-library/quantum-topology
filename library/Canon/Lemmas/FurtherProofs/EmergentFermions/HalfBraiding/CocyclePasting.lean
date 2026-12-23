import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Triangles

/-!
# The cocycle law over an object

Each side of the cocycle law of a half-braiding is pasted from six faces. If each edge has a
triangle over an object and the six faces respect these triangles, then so does the pasting.

## Main results

* `FurtherProofs.EmergentFermions.respects_cocycleA`
* `FurtherProofs.EmergentFermions.respects_cocycleB`
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

open Checks.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] {t : B}

section First

variable {v₀ v₁ v₂ v₃ v₄ v₅ w₁ w₂ o y₁ z₁ z₂ g₁ g₂ g₃ : B} {s₁ : v₀ ⟶ v₁} {s₂ : v₁ ⟶ v₂}
  {s₃ : v₂ ⟶ v₃} {s₄ : v₃ ⟶ v₄} {s₅ : v₄ ⟶ v₅} {a₁ : v₃ ⟶ w₁} {a₂ : w₁ ⟶ w₂} {t₆ : w₂ ⟶ v₅}
  {a₃ : v₂ ⟶ o} {a₄ : o ⟶ w₁} {a₅ : v₀ ⟶ y₁} {a₆ : y₁ ⟶ o} {a₇ : y₁ ⟶ z₁} {a₈ : z₁ ⟶ z₂}
  {t₅ : z₂ ⟶ w₂} {t₁ : v₀ ⟶ g₁} {a₉ : g₁ ⟶ z₁} {t₂ : g₁ ⟶ g₂} {t₃ : g₂ ⟶ g₃} {t₄ : g₃ ⟶ z₂}
  {F₁ : a₁ ≫ a₂ ≫ t₆ ≅ s₄ ≫ s₅} {N : a₃ ≫ a₄ ≅ s₃ ≫ a₁} {F₂ : s₁ ≫ s₂ ≫ a₃ ≅ a₅ ≫ a₆}
  {R : a₆ ≫ a₄ ≫ a₂ ≅ a₇ ≫ a₈ ≫ t₅} {N' : t₁ ≫ a₉ ≅ a₅ ≫ a₇} {F₃ : t₂ ≫ t₃ ≫ t₄ ≅ a₉ ≫ a₈}
  {p₀ : v₀ ⟶ t} {p₁ : v₁ ⟶ t} {p₂ : v₂ ⟶ t} {p₃ : v₃ ⟶ t} {p₄ : v₄ ⟶ t} {p₅ : v₅ ⟶ t}
  {q₁ : w₁ ⟶ t} {q₂ : w₂ ⟶ t} {q₃ : o ⟶ t} {q₄ : y₁ ⟶ t} {q₅ : z₁ ⟶ t} {q₆ : z₂ ⟶ t}
  {q₇ : g₁ ⟶ t} {q₈ : g₂ ⟶ t} {q₉ : g₃ ⟶ t}
  {σ₁ : s₁ ≫ p₁ ≅ p₀} {σ₂ : s₂ ≫ p₂ ≅ p₁} {σ₃ : s₃ ≫ p₃ ≅ p₂} {σ₄ : s₄ ≫ p₄ ≅ p₃}
  {σ₅ : s₅ ≫ p₅ ≅ p₄} {α₁ : a₁ ≫ q₁ ≅ p₃} {α₂ : a₂ ≫ q₂ ≅ q₁} {τ₆ : t₆ ≫ p₅ ≅ q₂}
  {α₃ : a₃ ≫ q₃ ≅ p₂} {α₄ : a₄ ≫ q₁ ≅ q₃} {α₅ : a₅ ≫ q₄ ≅ p₀} {α₆ : a₆ ≫ q₃ ≅ q₄}
  {α₇ : a₇ ≫ q₅ ≅ q₄} {α₈ : a₈ ≫ q₆ ≅ q₅} {τ₅ : t₅ ≫ q₂ ≅ q₆} {τ₁ : t₁ ≫ q₇ ≅ p₀}
  {α₉ : a₉ ≫ q₅ ≅ q₇} {τ₂ : t₂ ≫ q₈ ≅ q₇} {τ₃ : t₃ ≫ q₉ ≅ q₈} {τ₄ : t₄ ≫ q₆ ≅ q₉}

/-- The first side of the cocycle law respects triangles if its six faces do. -/
theorem respects_cocycleA (h₁ : Respects (triComp α₁ (triComp α₂ τ₆)) (triComp σ₄ σ₅) F₁.hom)
    (h₂ : Respects (triComp α₃ α₄) (triComp σ₃ α₁) N.hom)
    (h₃ : Respects (triComp σ₁ (triComp σ₂ α₃)) (triComp α₅ α₆) F₂.hom)
    (h₄ : Respects (triComp α₆ (triComp α₄ α₂)) (triComp α₇ (triComp α₈ τ₅)) R.hom)
    (h₅ : Respects (triComp τ₁ α₉) (triComp α₅ α₇) N'.hom)
    (h₆ : Respects (triComp τ₂ (triComp τ₃ τ₄)) (triComp α₉ α₈) F₃.hom) :
    Respects (triComp σ₁ (triComp σ₂ (triComp σ₃ (triComp σ₄ σ₅))))
      (triComp τ₁ (triComp τ₂ (triComp τ₃ (triComp τ₄ (triComp τ₅ τ₆)))))
      (𝟙 _ ⊗≫ (s₁ ≫ s₂ ≫ s₃) ◁ F₁.inv ⊗≫ ((s₁ ≫ s₂) ◁ N.inv) ▷ (a₂ ≫ t₆) ⊗≫
        F₂.hom ▷ (a₄ ≫ a₂ ≫ t₆) ⊗≫ (a₅ ◁ R.hom) ▷ t₆ ⊗≫ N'.inv ▷ (a₈ ≫ t₅ ≫ t₆) ⊗≫
          (t₁ ◁ F₃.inv) ▷ (t₅ ≫ t₆) ⊗≫ 𝟙 _) := by
  refine (Respects.refl _).seq (((h₁.inverse).whiskerLeft (triComp σ₁ (triComp σ₂ σ₃))).seq
    (((h₂.inverse.whiskerLeft (triComp σ₁ σ₂)).whiskerRight (triComp α₂ τ₆)).seq
      ((h₃.whiskerRight (triComp α₄ (triComp α₂ τ₆))).seq
        (((h₄.whiskerLeft α₅).whiskerRight τ₆).seq
          ((h₅.inverse.whiskerRight (triComp α₈ (triComp τ₅ τ₆))).seq
            (((h₆.inverse.whiskerLeft τ₁).whiskerRight (triComp τ₅ τ₆)).seq
              (Respects.refl _) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory

end First

section Second

variable {v₀ v₁ v₂ v₃ v₄ v₅ g₁ g₂ g₃ g₄ g₅ u₁ u₂ u₃ u₄ u₅ : B} {s₁ : v₀ ⟶ v₁} {s₂ : v₁ ⟶ v₂}
  {s₃ : v₂ ⟶ v₃} {s₄ : v₃ ⟶ v₄} {s₅ : v₄ ⟶ v₅} {b₁ : v₁ ⟶ u₁} {b₂ : u₁ ⟶ u₂} {b₃ : u₂ ⟶ v₄}
  {b₄ : u₂ ⟶ u₃} {b₅ : u₃ ⟶ v₅} {b₆ : u₁ ⟶ u₄} {b₇ : u₄ ⟶ u₅} {b₈ : u₅ ⟶ u₃} {b₉ : g₂ ⟶ u₄}
  {b₁₀ : g₃ ⟶ u₅} {t₁ : v₀ ⟶ g₁} {t₂ : g₁ ⟶ g₂} {t₃ : g₂ ⟶ g₃} {t₄ : g₃ ⟶ g₄} {t₅ : g₄ ⟶ g₅}
  {t₆ : g₅ ⟶ v₅} {R₁ : s₂ ≫ s₃ ≫ s₄ ≅ b₁ ≫ b₂ ≫ b₃} {L : b₃ ≫ s₅ ≅ b₄ ≫ b₅}
  {P : b₆ ≫ b₇ ≫ b₈ ≅ b₂ ≫ b₄} {R₂ : s₁ ≫ b₁ ≫ b₆ ≅ t₁ ≫ t₂ ≫ b₉} {N : b₉ ≫ b₇ ≅ t₃ ≫ b₁₀}
  {R₃ : b₁₀ ≫ b₈ ≫ b₅ ≅ t₄ ≫ t₅ ≫ t₆}
  {p₀ : v₀ ⟶ t} {p₁ : v₁ ⟶ t} {p₂ : v₂ ⟶ t} {p₃ : v₃ ⟶ t} {p₄ : v₄ ⟶ t} {p₅ : v₅ ⟶ t}
  {q₁ : g₁ ⟶ t} {q₂ : g₂ ⟶ t} {q₃ : g₃ ⟶ t} {q₄ : g₄ ⟶ t} {q₅ : g₅ ⟶ t} {r₁ : u₁ ⟶ t}
  {r₂ : u₂ ⟶ t} {r₃ : u₃ ⟶ t} {r₄ : u₄ ⟶ t} {r₅ : u₅ ⟶ t}
  {σ₁ : s₁ ≫ p₁ ≅ p₀} {σ₂ : s₂ ≫ p₂ ≅ p₁} {σ₃ : s₃ ≫ p₃ ≅ p₂} {σ₄ : s₄ ≫ p₄ ≅ p₃}
  {σ₅ : s₅ ≫ p₅ ≅ p₄} {β₁ : b₁ ≫ r₁ ≅ p₁} {β₂ : b₂ ≫ r₂ ≅ r₁} {β₃ : b₃ ≫ p₄ ≅ r₂}
  {β₄ : b₄ ≫ r₃ ≅ r₂} {β₅ : b₅ ≫ p₅ ≅ r₃} {β₆ : b₆ ≫ r₄ ≅ r₁} {β₇ : b₇ ≫ r₅ ≅ r₄}
  {β₈ : b₈ ≫ r₃ ≅ r₅} {β₉ : b₉ ≫ r₄ ≅ q₂} {β₁₀ : b₁₀ ≫ r₅ ≅ q₃} {τ₁ : t₁ ≫ q₁ ≅ p₀}
  {τ₂ : t₂ ≫ q₂ ≅ q₁} {τ₃ : t₃ ≫ q₃ ≅ q₂} {τ₄ : t₄ ≫ q₄ ≅ q₃} {τ₅ : t₅ ≫ q₅ ≅ q₄}
  {τ₆ : t₆ ≫ p₅ ≅ q₅}

/-- The second side of the cocycle law respects triangles if its six faces do. -/
theorem respects_cocycleB
    (h₁ : Respects (triComp σ₂ (triComp σ₃ σ₄)) (triComp β₁ (triComp β₂ β₃)) R₁.hom)
    (h₂ : Respects (triComp β₃ σ₅) (triComp β₄ β₅) L.hom)
    (h₃ : Respects (triComp β₆ (triComp β₇ β₈)) (triComp β₂ β₄) P.hom)
    (h₄ : Respects (triComp σ₁ (triComp β₁ β₆)) (triComp τ₁ (triComp τ₂ β₉)) R₂.hom)
    (h₅ : Respects (triComp β₉ β₇) (triComp τ₃ β₁₀) N.hom)
    (h₆ : Respects (triComp β₁₀ (triComp β₈ β₅)) (triComp τ₄ (triComp τ₅ τ₆)) R₃.hom) :
    Respects (triComp σ₁ (triComp σ₂ (triComp σ₃ (triComp σ₄ σ₅))))
      (triComp τ₁ (triComp τ₂ (triComp τ₃ (triComp τ₄ (triComp τ₅ τ₆)))))
      (𝟙 _ ⊗≫ (s₁ ◁ R₁.hom) ▷ s₅ ⊗≫ (s₁ ≫ b₁ ≫ b₂) ◁ L.hom ⊗≫ ((s₁ ≫ b₁) ◁ P.inv) ▷ b₅ ⊗≫
        R₂.hom ▷ (b₇ ≫ b₈ ≫ b₅) ⊗≫ ((t₁ ≫ t₂) ◁ N.hom) ▷ (b₈ ≫ b₅) ⊗≫
          (t₁ ≫ t₂ ≫ t₃) ◁ R₃.hom ⊗≫ 𝟙 _) := by
  refine (Respects.refl _).seq (((h₁.whiskerLeft σ₁).whiskerRight σ₅).seq
    ((h₂.whiskerLeft (triComp σ₁ (triComp β₁ β₂))).seq
      (((h₃.inverse.whiskerLeft (triComp σ₁ β₁)).whiskerRight β₅).seq
        ((h₄.whiskerRight (triComp β₇ (triComp β₈ β₅))).seq
          (((h₅.whiskerLeft (triComp τ₁ τ₂)).whiskerRight (triComp β₈ β₅)).seq
            ((h₆.whiskerLeft (triComp τ₁ (triComp τ₂ τ₃))).seq
              (Respects.refl _) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals
    simp only [Respects, triComp, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory

end Second

end FurtherProofs.EmergentFermions
