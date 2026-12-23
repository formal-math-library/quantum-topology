/-
The pasting law behind the shuffle polytope of three objects past one.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# A pasting of pentagons and hexagonators

Three half-braided objects `a`, `b`, `c` pass an object `x` one after the other. Over plain cells
of a bicategory the two pastings of this polytope agree: its pentagons `c₁`, …, `c₄` and its
naturality squares `n₂`, `n₄`, `n₆` occur on both sides, once as they are and once as mates `m₁`,
`m₃`, `m₅`, `m₇` of the pentagons inside the cell of the associator of `a`, `b` and `c`.

## Main results

* `FurtherProofs.EmergentFermions.ThreeOne.core_polytope`: the two pastings agree.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions.ThreeOne

variable {B : Type u} [Bicategory.{w, v} B]
  {x₁ x₂ x₃ x₄ x₅ w₁ w₂ w₃ w₄ w₅ : B}
  {e₁' : x₂ ⟶ x₁} {e₂ : x₂ ⟶ x₃} {e₂' : x₃ ⟶ x₂} {e₃ : x₃ ⟶ x₄} {e₃' : x₄ ⟶ x₃}
  {e₄ : x₁ ⟶ x₅} {e₄' : x₅ ⟶ x₁} {e₅' : x₄ ⟶ x₅} {U : x₄ ⟶ w₅} {V : x₅ ⟶ w₁}
  {h₁ : w₁ ⟶ w₂} {h₁' : w₂ ⟶ w₁} {h₂ : w₂ ⟶ w₃} {h₂' : w₃ ⟶ w₂} {h₃' : w₄ ⟶ w₃}
  {h₄' : w₅ ⟶ w₁} {h₅ : w₅ ⟶ w₄} {h₅' : w₄ ⟶ w₅} {Q : x₂ ⟶ w₄} {P : x₁ ⟶ w₃}

/-- The outer mates `m₁`, `m₇` and the pentagons `c₁`, `c₄` cancel around a 2-cell `Ω`. -/
theorem core_polytopeLeft (m₁ : e₁' ≫ e₄ ≅ (e₂ ≫ e₃) ≫ e₅') (Ω : U ≫ h₄' ⟶ e₅' ≫ V)
    (m₇ : h₄' ≫ h₁ ≫ h₂ ≅ h₅ ≫ h₃') (c₁ : (e₃' ≫ e₂') ≫ e₁' ≅ e₅' ≫ e₄')
    (c₄ : (h₃' ≫ h₂') ≫ h₁' ≅ h₅' ≫ h₄') (κ₂ : e₂' ≫ e₂ ≅ 𝟙 x₃) (κ₃ : e₃' ≫ e₃ ≅ 𝟙 x₄)
    (κ₄ : e₄' ≫ e₄ ≅ 𝟙 x₅) (η₁ : 𝟙 w₁ ≅ h₁ ≫ h₁') (η₂ : 𝟙 w₂ ≅ h₂ ≫ h₂')
    (η₅ : 𝟙 w₅ ≅ h₅ ≫ h₅') (q : Q ≅ (e₂ ≫ e₃) ≫ U ≫ h₅) (p : P ≅ e₄ ≫ V ≫ h₁ ≫ h₂)
    {δ : e₁' ≫ P ≅ Q ≫ h₃'}
    (D₁ : 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ m₁.inv ⊗≫ c₁.hom ▷ e₄ ⊗≫ e₅' ◁ κ₄.hom ⊗≫ 𝟙 e₅' =
      𝟙 ((e₃' ≫ e₂') ≫ (e₂ ≫ e₃) ≫ e₅') ⊗≫ (e₃' ◁ κ₂.hom) ▷ (e₃ ≫ e₅') ⊗≫ κ₃.hom ▷ e₅' ⊗≫
        𝟙 e₅')
    (D₇ : h₅ ◁ c₄.inv ⊗≫ m₇.inv ▷ (h₂' ≫ h₁') ⊗≫ (h₄' ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫
        𝟙 (h₄' ≫ h₁ ≫ h₁') =
      𝟙 (h₅ ≫ h₅' ≫ h₄') ⊗≫ η₅.inv ▷ h₄' ⊗≫ h₄' ◁ η₁.hom ⊗≫ 𝟙 (h₄' ≫ h₁ ≫ h₁'))
    (hδ : δ.inv = q.hom ▷ h₃' ⊗≫ ((e₂ ≫ e₃) ≫ U) ◁ m₇.inv ⊗≫ (e₂ ≫ e₃) ◁ Ω ▷ (h₁ ≫ h₂) ⊗≫
      m₁.inv ▷ (V ≫ h₁ ≫ h₂) ⊗≫ e₁' ◁ p.inv) :
    𝟙 (e₃' ≫ e₂' ≫ Q ≫ h₅' ≫ h₄') ⊗≫ (e₃' ≫ e₂' ≫ Q) ◁ c₄.inv ⊗≫
        ((e₃' ≫ e₂') ◁ δ.inv) ▷ (h₂' ≫ h₁') ⊗≫ c₁.hom ▷ (P ≫ h₂' ≫ h₁') ⊗≫
        (e₅' ≫ e₄') ◁ p.hom ▷ (h₂' ≫ h₁') ⊗≫ e₅' ◁ κ₄.hom ▷ (V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
        (e₅' ≫ V ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 (e₅' ≫ V ≫ h₁ ≫ h₁') =
      𝟙 (e₃' ≫ e₂' ≫ Q ≫ h₅' ≫ h₄') ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫
        (e₃' ◁ κ₂.hom) ▷ (e₃ ≫ U ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫ κ₃.hom ▷ (U ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
        U ◁ η₅.inv ▷ h₄' ⊗≫ Ω ⊗≫ (e₅' ≫ V) ◁ η₁.hom ⊗≫ 𝟙 (e₅' ≫ V ≫ h₁ ≫ h₁') := by
  rw [hδ]
  let K : (e₃' ≫ e₂') ≫ e₂ ≫ e₃ ⟶ 𝟙 x₄ := 𝟙 _ ⊗≫ (e₃' ◁ κ₂.hom) ▷ e₃ ⊗≫ κ₃.hom
  have hK : 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ m₁.inv ⊗≫ c₁.hom ▷ e₄ ⊗≫ e₅' ◁ κ₄.hom ⊗≫ 𝟙 e₅' =
      𝟙 ((e₃' ≫ e₂') ≫ (e₂ ≫ e₃) ≫ e₅') ⊗≫ K ▷ e₅' ⊗≫ 𝟙 e₅' := by
    rw [D₁]; dsimp only [K]; bicategory
  let Λ : U ≫ h₅ ≫ h₅' ≫ h₄' ⟶ e₅' ≫ V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁' :=
    𝟙 _ ⊗≫ U ◁ (h₅ ◁ c₄.inv ⊗≫ m₇.inv ▷ (h₂' ≫ h₁')) ⊗≫ Ω ▷ (h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ ((e₃' ≫ e₂') ◁ (Q ◁ c₄.inv ≫ q.hom ▷ ((h₃' ≫ h₂') ≫ h₁'))) ⊗≫
          (e₃' ≫ e₂' ≫ (e₂ ≫ e₃) ≫ U) ◁ m₇.inv ▷ (h₂' ≫ h₁') ⊗≫
          (e₃' ≫ e₂' ≫ e₂ ≫ e₃) ◁ Ω ▷ (h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          (e₃' ≫ e₂') ◁ m₁.inv ▷ (V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          (((e₃' ≫ e₂') ≫ e₁') ◁ (p.inv ▷ (h₂' ≫ h₁')) ≫ c₁.hom ▷ (P ≫ h₂' ≫ h₁')) ⊗≫
          (e₅' ≫ e₄') ◁ p.hom ▷ (h₂' ≫ h₁') ⊗≫ e₅' ◁ κ₄.hom ▷ (V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          (e₅' ≫ V ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫
          (e₃' ≫ e₂' ≫ (e₂ ≫ e₃) ≫ U ≫ h₅) ◁ c₄.inv ⊗≫
          (e₃' ≫ e₂' ≫ (e₂ ≫ e₃) ≫ U) ◁ m₇.inv ▷ (h₂' ≫ h₁') ⊗≫
          (e₃' ≫ e₂' ≫ e₂ ≫ e₃) ◁ Ω ▷ (h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          (e₃' ≫ e₂') ◁ m₁.inv ▷ (V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          c₁.hom ▷ (e₄ ≫ V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          (e₅' ≫ e₄') ◁ (p.inv ≫ p.hom) ▷ (h₂' ≫ h₁') ⊗≫
          e₅' ◁ κ₄.hom ▷ (V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          (e₅' ≫ V ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫
          (e₃' ≫ e₂' ≫ (e₂ ≫ e₃) ≫ U ≫ h₅) ◁ c₄.inv ⊗≫
          (e₃' ≫ e₂' ≫ (e₂ ≫ e₃) ≫ U) ◁ m₇.inv ▷ (h₂' ≫ h₁') ⊗≫
          (e₃' ≫ e₂' ≫ e₂ ≫ e₃) ◁ Ω ▷ (h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          (𝟙 ((e₃' ≫ e₂') ≫ (e₂ ≫ e₃) ≫ e₅') ⊗≫ (e₃' ≫ e₂') ◁ m₁.inv ⊗≫ c₁.hom ▷ e₄ ⊗≫
            e₅' ◁ κ₄.hom ⊗≫ 𝟙 e₅') ▷ (V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁') ⊗≫
          (e₅' ≫ V ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫
          (((e₃' ≫ e₂') ≫ e₂ ≫ e₃) ◁ Λ ≫ K ▷ (e₅' ≫ V ≫ h₁ ≫ h₂ ≫ h₂' ≫ h₁')) ⊗≫
          (e₅' ≫ V ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫ 𝟙 _ := by
      rw [hK]; dsimp only [Λ]; bicategory
    _ = 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫ K ▷ (U ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
          U ◁ (h₅ ◁ c₄.inv ⊗≫ m₇.inv ▷ (h₂' ≫ h₁')) ⊗≫
          (Ω ▷ (h₁ ≫ (h₂ ≫ h₂') ≫ h₁') ≫ (e₅' ≫ V) ◁ (h₁ ◁ η₂.inv ▷ h₁')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp only [Λ]; bicategory
    _ = 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫ K ▷ (U ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
          U ◁ (h₅ ◁ c₄.inv ⊗≫ m₇.inv ▷ (h₂' ≫ h₁') ⊗≫ (h₄' ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫
            𝟙 (h₄' ≫ h₁ ≫ h₁')) ⊗≫ Ω ▷ (h₁ ≫ h₁') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫ K ▷ (U ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
          U ◁ η₅.inv ▷ h₄' ⊗≫ ((U ≫ h₄') ◁ η₁.hom ≫ Ω ▷ (h₁ ≫ h₁')) ⊗≫ 𝟙 _ := by
      rw [D₇]; bicategory
    _ = _ := by rw [whisker_exchange]; dsimp only [K]; bicategory

section

variable {y₁ y₂ y₃ y₄ y₅ z : B} {R : x₄ ⟶ y₄} {R' : x₅ ⟶ y₅} {f₁ : y₁ ⟶ y₂} {f₁' : y₂ ⟶ y₁}
  {f₂' : y₃ ⟶ y₂} {f₃' : y₄ ⟶ y₃} {f₄' : y₅ ⟶ y₁} {f₅' : y₄ ⟶ y₅} {N : y₂ ⟶ z} {Z : y₁ ⟶ z}

/-- The mate `m₃`, the pentagon `c₂` and the square `n₂` cancel around a 2-cell `W`. -/
theorem core_polytopeMiddle (n₂ : R ≫ f₅' ≅ e₅' ≫ R') (m₃ : f₅' ≫ f₄' ≫ f₁ ≅ f₃' ≫ f₂')
    (c₂ : (f₃' ≫ f₂') ≫ f₁' ≅ f₅' ≫ f₄') (κ : f₁' ≫ f₁ ≅ 𝟙 y₂) (W : f₁ ≫ N ⟶ Z)
    (D₃ : m₃.inv ⊗≫ c₂.inv ▷ f₁ = 𝟙 (f₃' ≫ f₂') ⊗≫ (f₃' ≫ f₂') ◁ κ.inv ⊗≫
      𝟙 (((f₃' ≫ f₂') ≫ f₁') ≫ f₁)) :
    𝟙 (R ≫ f₃' ≫ f₂' ≫ N) ⊗≫ R ◁ m₃.inv ▷ N ⊗≫ n₂.hom ▷ (f₄' ≫ f₁ ≫ N) ⊗≫
        (e₅' ≫ R' ≫ f₄') ◁ W ⊗≫ n₂.inv ▷ (f₄' ≫ Z) ⊗≫ (R ◁ c₂.inv) ▷ Z ⊗≫
        𝟙 (R ≫ f₃' ≫ f₂' ≫ f₁' ≫ Z) =
      𝟙 (R ≫ f₃' ≫ f₂' ≫ N) ⊗≫ (R ≫ f₃' ≫ f₂') ◁ κ.inv ▷ N ⊗≫
        (R ≫ f₃' ≫ f₂' ≫ f₁') ◁ W ⊗≫ 𝟙 (R ≫ f₃' ≫ f₂' ≫ f₁' ≫ Z) := by
  let Θ : e₅' ≫ R' ≫ f₄' ⟶ R ≫ (f₃' ≫ f₂') ≫ f₁' := 𝟙 _ ⊗≫ n₂.inv ▷ f₄' ⊗≫ R ◁ c₂.inv
  calc
    _ = 𝟙 _ ⊗≫ R ◁ m₃.inv ▷ N ⊗≫ n₂.hom ▷ (f₄' ≫ f₁ ≫ N) ⊗≫
          ((e₅' ≫ R' ≫ f₄') ◁ W ≫ Θ ▷ Z) ⊗≫ 𝟙 _ := by dsimp only [Θ]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ m₃.inv ▷ N ⊗≫ (n₂.hom ≫ n₂.inv) ▷ (f₄' ≫ f₁ ≫ N) ⊗≫
          R ◁ c₂.inv ▷ (f₁ ≫ N) ⊗≫ (R ≫ f₃' ≫ f₂' ≫ f₁') ◁ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp only [Θ]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ (m₃.inv ⊗≫ c₂.inv ▷ f₁) ▷ N ⊗≫ (R ≫ f₃' ≫ f₂' ≫ f₁') ◁ W ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [D₃]; bicategory

end

section

variable {y y₄ z₁ z₂ z₃ z₄ z₅ : B} {R : x₄ ⟶ y₄} {f₃' : y₄ ⟶ y} {G : y ⟶ z₃} {g₁' : z₂ ⟶ z₁}
  {g₂' : z₃ ⟶ z₂} {g₃ : z₃ ⟶ z₄} {g₃' : z₄ ⟶ z₃} {g₄' : z₅ ⟶ z₁} {g₅' : z₄ ⟶ z₅}
  {H : z₅ ⟶ w₅} {H' : z₁ ⟶ w₁} {T : x₃ ⟶ z₄}

/-- The pentagon `c₃` between two hexagonators is the mate `m₅`. -/
theorem core_polytopeRight (n₆ : H ≫ h₄' ≅ g₄' ≫ H') (m₅ : g₂' ≫ g₁' ≅ (g₃ ≫ g₅') ≫ g₄')
    (c₃ : (g₃' ≫ g₂') ≫ g₁' ≅ g₅' ≫ g₄') (κ₂ : e₂' ≫ e₂ ≅ 𝟙 x₃) (κ₃ : e₃' ≫ e₃ ≅ 𝟙 x₄)
    (ζ : 𝟙 z₃ ≅ g₃ ≫ g₃') (η₅ : 𝟙 w₅ ≅ h₅ ≫ h₅') (q : Q ≅ e₂ ≫ T ≫ g₅' ≫ H ≫ h₅)
    (t : T ≅ e₃ ≫ R ≫ f₃' ≫ G ≫ g₃) {ψ₂ : e₂' ≫ Q ≫ h₅' ≅ T ≫ g₅' ≫ H}
    {τ : e₃' ≫ T ≫ g₃' ≅ R ≫ f₃' ≫ G}
    (D₅ : 𝟙 ((g₃ ≫ g₅') ≫ g₄') ⊗≫ g₃ ◁ c₃.inv ⊗≫ ζ.inv ▷ (g₂' ≫ g₁') ⊗≫ 𝟙 (g₂' ≫ g₁') =
      m₅.inv)
    (hψ₂ : ψ₂.hom = 𝟙 _ ⊗≫ e₂' ◁ q.hom ▷ h₅' ⊗≫ κ₂.hom ▷ (T ≫ g₅' ≫ H ≫ h₅ ≫ h₅') ⊗≫
      (T ≫ g₅' ≫ H) ◁ η₅.inv ⊗≫ 𝟙 _)
    (hτ : τ.hom = 𝟙 _ ⊗≫ e₃' ◁ t.hom ▷ g₃' ⊗≫ κ₃.hom ▷ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₃') ⊗≫
      (R ≫ f₃' ≫ G) ◁ ζ.inv ⊗≫ 𝟙 _) :
    𝟙 (e₃' ≫ e₂' ≫ Q ≫ h₅' ≫ h₄') ⊗≫ (e₃' ◁ ψ₂.hom) ▷ h₄' ⊗≫ (e₃' ≫ T ≫ g₅') ◁ n₆.hom ⊗≫
        ((e₃' ≫ T) ◁ c₃.inv) ▷ H' ⊗≫ τ.hom ▷ (g₂' ≫ g₁' ≫ H') ⊗≫
        𝟙 (R ≫ f₃' ≫ G ≫ g₂' ≫ g₁' ≫ H') =
      𝟙 (e₃' ≫ e₂' ≫ Q ≫ h₅' ≫ h₄') ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫
        (e₃' ≫ e₂' ≫ e₂) ◁ t.hom ▷ (g₅' ≫ H ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
        (e₃' ◁ κ₂.hom) ▷ (e₃ ≫ R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
        κ₃.hom ▷ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
        (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ◁ η₅.inv ▷ h₄' ⊗≫ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅') ◁ n₆.hom ⊗≫
        (R ≫ f₃' ≫ G) ◁ m₅.inv ▷ H' ⊗≫ 𝟙 (R ≫ f₃' ≫ G ≫ g₂' ≫ g₁' ≫ H') := by
  let V₀ : e₃' ≫ T ⟶ R ≫ f₃' ≫ G ≫ g₃ := e₃' ◁ t.hom ⊗≫ κ₃.hom ▷ (R ≫ f₃' ≫ G ≫ g₃) ⊗≫ 𝟙 _
  let W₀ : g₅' ≫ H ≫ h₅ ≫ h₅' ≫ h₄' ⟶ g₃' ≫ g₂' ≫ g₁' ≫ H' :=
    𝟙 _ ⊗≫ (g₅' ≫ H) ◁ η₅.inv ▷ h₄' ⊗≫ g₅' ◁ n₆.hom ⊗≫ c₃.inv ▷ H' ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫
          (e₃' ◁ κ₂.hom) ▷ (T ≫ g₅' ≫ H ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
          ((e₃' ≫ T) ◁ W₀ ≫ V₀ ▷ (g₃' ≫ g₂' ≫ g₁' ≫ H')) ⊗≫
          (R ≫ f₃' ≫ G) ◁ ζ.inv ▷ (g₂' ≫ g₁' ≫ H') ⊗≫ 𝟙 _ := by
      rw [hψ₂, hτ]; dsimp only [V₀, W₀]; bicategory
    _ = 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q.hom ▷ (h₅' ≫ h₄') ⊗≫
          e₃' ◁ (κ₂.hom ▷ (T ≫ g₅' ≫ H ≫ h₅ ≫ h₅' ≫ h₄') ≫
            𝟙 x₃ ◁ (t.hom ▷ (g₅' ≫ H ≫ h₅ ≫ h₅' ≫ h₄'))) ⊗≫
          κ₃.hom ▷ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
          (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ◁ η₅.inv ▷ h₄' ⊗≫ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅') ◁ n₆.hom ⊗≫
          (R ≫ f₃' ≫ G) ◁ (𝟙 ((g₃ ≫ g₅') ≫ g₄') ⊗≫ g₃ ◁ c₃.inv ⊗≫ ζ.inv ▷ (g₂' ≫ g₁') ⊗≫
            𝟙 (g₂' ≫ g₁')) ▷ H' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp only [V₀, W₀]; bicategory
    _ = _ := by rw [D₅, ← whisker_exchange]; bicategory

end

section

variable {y₁ y₂ y₃ y₄ y₅ z₁ z₂ z₃ z₄ z₅ : B} {R : x₄ ⟶ y₄} {R' : x₅ ⟶ y₅}
  {f₁ : y₁ ⟶ y₂} {f₁' : y₂ ⟶ y₁} {f₂' : y₃ ⟶ y₂} {f₃' : y₄ ⟶ y₃} {f₄' : y₅ ⟶ y₁}
  {f₅' : y₄ ⟶ y₅} {G : y₃ ⟶ z₃} {G' : y₂ ⟶ z₂} {g₁' : z₂ ⟶ z₁} {g₂' : z₃ ⟶ z₂}
  {g₃ : z₃ ⟶ z₄} {g₃' : z₄ ⟶ z₃} {g₄' : z₅ ⟶ z₁} {g₅' : z₄ ⟶ z₅} {H : z₅ ⟶ w₅}
  {H' : z₁ ⟶ w₁} {T : x₃ ⟶ z₄} {F : y₁ ⟶ w₂}

/-- **The two pastings of the polytope agree.** -/
theorem core_polytope
    (m₁ : e₁' ≫ e₄ ≅ (e₂ ≫ e₃) ≫ e₅') (n₂ : R ≫ f₅' ≅ e₅' ≫ R')
    (m₃ : f₅' ≫ f₄' ≫ f₁ ≅ f₃' ≫ f₂') (n₄ : G ≫ g₂' ≅ f₂' ≫ G')
    (m₅ : g₂' ≫ g₁' ≅ (g₃ ≫ g₅') ≫ g₄') (n₆ : H ≫ h₄' ≅ g₄' ≫ H')
    (m₇ : h₄' ≫ h₁ ≫ h₂ ≅ h₅ ≫ h₃') (c₁ : (e₃' ≫ e₂') ≫ e₁' ≅ e₅' ≫ e₄')
    (c₂ : (f₃' ≫ f₂') ≫ f₁' ≅ f₅' ≫ f₄') (c₃ : (g₃' ≫ g₂') ≫ g₁' ≅ g₅' ≫ g₄')
    (c₄ : (h₃' ≫ h₂') ≫ h₁' ≅ h₅' ≫ h₄')
    (κ₂ : e₂' ≫ e₂ ≅ 𝟙 x₃) (κ₃ : e₃' ≫ e₃ ≅ 𝟙 x₄) (κ₄ : e₄' ≫ e₄ ≅ 𝟙 x₅)
    (κ : f₁' ≫ f₁ ≅ 𝟙 y₂) (ζ : 𝟙 z₃ ≅ g₃ ≫ g₃') (η₁ : 𝟙 w₁ ≅ h₁ ≫ h₁')
    (η₂ : 𝟙 w₂ ≅ h₂ ≫ h₂') (η₅ : 𝟙 w₅ ≅ h₅ ≫ h₅')
    (q : Q ≅ e₂ ≫ T ≫ g₅' ≫ H ≫ h₅) (t : T ≅ e₃ ≫ R ≫ f₃' ≫ G ≫ g₃)
    (p : P ≅ e₄ ≫ R' ≫ f₄' ≫ F ≫ h₂) (φ : F ≅ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁)
    {δ : e₁' ≫ P ≅ Q ≫ h₃'} {ψ₁ : e₄' ≫ P ≫ h₂' ≅ R' ≫ f₄' ≫ F}
    {ψ₂ : e₂' ≫ Q ≫ h₅' ≅ T ≫ g₅' ≫ H} {τ : e₃' ≫ T ≫ g₃' ≅ R ≫ f₃' ≫ G}
    {ω : f₁' ≫ F ≫ h₁' ≅ G' ≫ g₁' ≫ H'}
    (D₁ : 𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ m₁.inv ⊗≫ c₁.hom ▷ e₄ ⊗≫ e₅' ◁ κ₄.hom ⊗≫ 𝟙 e₅' =
      𝟙 ((e₃' ≫ e₂') ≫ (e₂ ≫ e₃) ≫ e₅') ⊗≫ (e₃' ◁ κ₂.hom) ▷ (e₃ ≫ e₅') ⊗≫ κ₃.hom ▷ e₅' ⊗≫
        𝟙 e₅')
    (D₃ : m₃.inv ⊗≫ c₂.inv ▷ f₁ = 𝟙 (f₃' ≫ f₂') ⊗≫ (f₃' ≫ f₂') ◁ κ.inv ⊗≫
      𝟙 (((f₃' ≫ f₂') ≫ f₁') ≫ f₁))
    (D₅ : 𝟙 ((g₃ ≫ g₅') ≫ g₄') ⊗≫ g₃ ◁ c₃.inv ⊗≫ ζ.inv ▷ (g₂' ≫ g₁') ⊗≫ 𝟙 (g₂' ≫ g₁') =
      m₅.inv)
    (D₇ : h₅ ◁ c₄.inv ⊗≫ m₇.inv ▷ (h₂' ≫ h₁') ⊗≫ (h₄' ≫ h₁) ◁ η₂.inv ▷ h₁' ⊗≫
        𝟙 (h₄' ≫ h₁ ≫ h₁') =
      𝟙 (h₅ ≫ h₅' ≫ h₄') ⊗≫ η₅.inv ▷ h₄' ⊗≫ h₄' ◁ η₁.hom ⊗≫ 𝟙 (h₄' ≫ h₁ ≫ h₁'))
    (hδ : δ.inv = q.hom ▷ h₃' ⊗≫ (e₂ ◁ t.hom) ▷ (g₅' ≫ H ≫ h₅ ≫ h₃') ⊗≫
      (e₂ ≫ e₃ ≫ R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ◁ m₇.inv ⊗≫
      (e₂ ≫ e₃ ≫ R ≫ f₃' ≫ G ≫ g₃ ≫ g₅') ◁ n₆.hom ▷ (h₁ ≫ h₂) ⊗≫
      (e₂ ≫ e₃ ≫ R ≫ f₃' ≫ G) ◁ m₅.inv ▷ (H' ≫ h₁ ≫ h₂) ⊗≫
      (e₂ ≫ e₃ ≫ R ≫ f₃') ◁ n₄.hom ▷ (g₁' ≫ H' ≫ h₁ ≫ h₂) ⊗≫
      (e₂ ≫ e₃ ≫ R) ◁ m₃.inv ▷ (G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₂) ⊗≫
      (e₂ ≫ e₃) ◁ n₂.hom ▷ (f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₂) ⊗≫
      m₁.inv ▷ (R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₂) ⊗≫
      (e₁' ≫ e₄ ≫ R' ≫ f₄') ◁ φ.inv ▷ h₂ ⊗≫ e₁' ◁ p.inv)
    (hψ₁ : ψ₁.hom = 𝟙 _ ⊗≫ e₄' ◁ p.hom ▷ h₂' ⊗≫ κ₄.hom ▷ (R' ≫ f₄' ≫ F ≫ h₂ ≫ h₂') ⊗≫
      (R' ≫ f₄' ≫ F) ◁ η₂.inv ⊗≫ 𝟙 _)
    (hψ₂ : ψ₂.hom = 𝟙 _ ⊗≫ e₂' ◁ q.hom ▷ h₅' ⊗≫ κ₂.hom ▷ (T ≫ g₅' ≫ H ≫ h₅ ≫ h₅') ⊗≫
      (T ≫ g₅' ≫ H) ◁ η₅.inv ⊗≫ 𝟙 _)
    (hτ : τ.hom = 𝟙 _ ⊗≫ e₃' ◁ t.hom ▷ g₃' ⊗≫ κ₃.hom ▷ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₃') ⊗≫
      (R ≫ f₃' ≫ G) ◁ ζ.inv ⊗≫ 𝟙 _)
    (hω : ω.hom = 𝟙 _ ⊗≫ f₁' ◁ φ.hom ▷ h₁' ⊗≫ κ.hom ▷ (G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₁') ⊗≫
      (G' ≫ g₁' ≫ H') ◁ η₁.inv ⊗≫ 𝟙 _) :
    𝟙 (e₃' ≫ e₂' ≫ Q ≫ h₅' ≫ h₄') ⊗≫ (e₃' ≫ e₂' ≫ Q) ◁ c₄.inv ⊗≫
        ((e₃' ≫ e₂') ◁ δ.inv) ▷ (h₂' ≫ h₁') ⊗≫ c₁.hom ▷ (P ≫ h₂' ≫ h₁') ⊗≫
        (e₅' ◁ ψ₁.hom) ▷ h₁' ⊗≫ n₂.inv ▷ (f₄' ≫ F ≫ h₁') ⊗≫ (R ◁ c₂.inv) ▷ (F ≫ h₁') ⊗≫
        𝟙 (R ≫ f₃' ≫ f₂' ≫ f₁' ≫ F ≫ h₁') =
      𝟙 (e₃' ≫ e₂' ≫ Q ≫ h₅' ≫ h₄') ⊗≫ (e₃' ◁ ψ₂.hom) ▷ h₄' ⊗≫ (e₃' ≫ T ≫ g₅') ◁ n₆.hom ⊗≫
        ((e₃' ≫ T) ◁ c₃.inv) ▷ H' ⊗≫ τ.hom ▷ (g₂' ≫ g₁' ≫ H') ⊗≫
        ((R ≫ f₃') ◁ n₄.hom) ▷ (g₁' ≫ H') ⊗≫ (R ≫ f₃' ≫ f₂') ◁ ω.inv ⊗≫
        𝟙 (R ≫ f₃' ≫ f₂' ≫ f₁' ≫ F ≫ h₁') := by
  obtain ⟨q', hq'⟩ : ∃ q' : Q ≅ (e₂ ≫ e₃) ≫ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ≫ h₅,
      q'.hom = q.hom ⊗≫ e₂ ◁ t.hom ▷ (g₅' ≫ H ≫ h₅) ⊗≫ 𝟙 _ :=
    ⟨q ≪⊗≫ whiskerLeftIso e₂ (whiskerRightIso t (g₅' ≫ H ≫ h₅)) ≪⊗≫ Iso.refl _, by
      simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom]⟩
  obtain ⟨p', hp', hp''⟩ : ∃ p' : P ≅ e₄ ≫ (R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H') ≫ h₁ ≫ h₂,
      p'.hom = p.hom ⊗≫ (e₄ ≫ R' ≫ f₄') ◁ φ.hom ▷ h₂ ⊗≫ 𝟙 _ ∧
        p'.inv = 𝟙 _ ⊗≫ (e₄ ≫ R' ≫ f₄') ◁ φ.inv ▷ h₂ ⊗≫ p.inv :=
    ⟨p ≪⊗≫ whiskerLeftIso (e₄ ≫ R' ≫ f₄') (whiskerRightIso φ h₂) ≪⊗≫ Iso.refl _, by
      simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_hom, Iso.refl_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom], by
      simp only [bicategoricalIsoComp, bicategoricalComp, Iso.trans_inv, Iso.refl_inv,
        whiskerLeftIso_inv, whiskerRightIso_inv]
      bicategory⟩
  let Ω : (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ≫ h₄' ⟶ R ≫ f₃' ≫ f₂' ≫ G' ≫ g₁' ≫ H' :=
    𝟙 _ ⊗≫ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅') ◁ n₆.hom ⊗≫ (R ≫ f₃' ≫ G) ◁ m₅.inv ▷ H' ⊗≫
      (R ≫ f₃') ◁ n₄.hom ▷ (g₁' ≫ H') ⊗≫ 𝟙 _
  let Ω' : R ≫ f₃' ≫ f₂' ≫ G' ≫ g₁' ≫ H' ⟶ e₅' ≫ R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H' :=
    𝟙 _ ⊗≫ R ◁ m₃.inv ▷ (G' ≫ g₁' ≫ H') ⊗≫ n₂.hom ▷ (f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H') ⊗≫ 𝟙 _
  have hL := core_polytopeLeft m₁ (Ω ≫ Ω') m₇ c₁ c₄ κ₂ κ₃ κ₄ η₁ η₂ η₅ q' p' D₁ D₇ (δ := δ) (by
    rw [hδ, hq', hp'']
    dsimp only [Ω, Ω']
    bicategory)
  let W : f₁ ≫ G' ≫ g₁' ≫ H' ⟶ F ≫ h₁' :=
    𝟙 _ ⊗≫ (f₁ ≫ G' ≫ g₁' ≫ H') ◁ η₁.hom ⊗≫ φ.inv ▷ h₁'
  have hM := core_polytopeMiddle n₂ m₃ c₂ κ W D₃
  have hR := core_polytopeRight n₆ m₅ c₃ κ₂ κ₃ ζ η₅ q t D₅ hψ₂ hτ
  have hψ : ψ₁.hom = 𝟙 _ ⊗≫ e₄' ◁ p'.hom ▷ h₂' ⊗≫
      κ₄.hom ▷ (R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₂ ≫ h₂') ⊗≫
      (R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁) ◁ η₂.inv ⊗≫ (R' ≫ f₄') ◁ φ.inv ⊗≫ 𝟙 _ := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ e₄' ◁ p.hom ▷ h₂' ⊗≫ ((e₄' ≫ e₄) ◁ ((R' ≫ f₄') ◁ φ.hom ▷ (h₂ ≫ h₂')) ≫
            κ₄.hom ▷ ((R' ≫ f₄') ≫ (f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁) ≫ h₂ ≫ h₂')) ⊗≫
            (R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁) ◁ η₂.inv ⊗≫ (R' ≫ f₄') ◁ φ.inv ⊗≫ 𝟙 _ := by
        rw [hp']; bicategory
      _ = 𝟙 _ ⊗≫ e₄' ◁ p.hom ▷ h₂' ⊗≫ κ₄.hom ▷ (R' ≫ f₄' ≫ F ≫ h₂ ≫ h₂') ⊗≫
            (R' ≫ f₄') ◁ (φ.hom ▷ (h₂ ≫ h₂') ≫ (f₁ ≫ G' ≫ g₁' ≫ H' ≫ h₁) ◁ η₂.inv) ⊗≫
            (R' ≫ f₄') ◁ φ.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ e₄' ◁ p.hom ▷ h₂' ⊗≫ κ₄.hom ▷ (R' ≫ f₄' ≫ F ≫ h₂ ≫ h₂') ⊗≫
            (R' ≫ f₄' ≫ F) ◁ η₂.inv ⊗≫ (R' ≫ f₄') ◁ (φ.hom ≫ φ.inv) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [Iso.hom_inv_id, hψ₁]; bicategory
  have hω' : ω.inv = 𝟙 _ ⊗≫ κ.inv ▷ (G' ≫ g₁' ≫ H') ⊗≫ f₁' ◁ W ⊗≫ 𝟙 (f₁' ≫ F ≫ h₁') := by
    refine ((Iso.comp_hom_eq_id ω).1 ?_).symm
    calc
      _ = 𝟙 _ ⊗≫ κ.inv ▷ (G' ≫ g₁' ≫ H') ⊗≫ (f₁' ≫ f₁ ≫ G' ≫ g₁' ≫ H') ◁ η₁.hom ⊗≫
            f₁' ◁ (φ.inv ≫ φ.hom) ▷ h₁' ⊗≫ κ.hom ▷ (G' ≫ g₁' ≫ H' ≫ h₁ ≫ h₁') ⊗≫
            (G' ≫ g₁' ≫ H') ◁ η₁.inv ⊗≫ 𝟙 _ := by
        rw [hω]; dsimp only [W]; bicategory
      _ = 𝟙 _ ⊗≫ κ.inv ▷ (G' ≫ g₁' ≫ H') ⊗≫ ((f₁' ≫ f₁) ◁ ((G' ≫ g₁' ≫ H') ◁ η₁.hom) ≫
            κ.hom ▷ ((G' ≫ g₁' ≫ H') ≫ h₁ ≫ h₁')) ⊗≫ (G' ≫ g₁' ≫ H') ◁ η₁.inv ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (κ.inv ≫ κ.hom) ▷ (G' ≫ g₁' ≫ H') ⊗≫
            (G' ≫ g₁' ≫ H') ◁ (η₁.hom ≫ η₁.inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id, Iso.hom_inv_id]; bicategory
  let X : e₃' ≫ e₂' ≫ Q ≫ h₅' ≫ h₄' ⟶ R ≫ f₃' ≫ f₂' ≫ G' ≫ g₁' ≫ H' :=
    𝟙 _ ⊗≫ (e₃' ≫ e₂') ◁ q'.hom ▷ (h₅' ≫ h₄') ⊗≫
        (e₃' ◁ κ₂.hom) ▷ (e₃ ≫ (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
        κ₃.hom ▷ ((R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ≫ h₅ ≫ h₅' ≫ h₄') ⊗≫
        (R ≫ f₃' ≫ G ≫ g₃ ≫ g₅' ≫ H) ◁ η₅.inv ▷ h₄' ⊗≫ Ω
  refine Eq.trans ?_ ((congrArg (fun z : e₃' ≫ e₂' ≫ Q ≫ h₅' ≫ h₄' ⟶
      e₅' ≫ (R' ≫ f₄' ≫ f₁ ≫ G' ≫ g₁' ≫ H') ≫ h₁ ≫ h₁' => z ⊗≫
        (e₅' ≫ R' ≫ f₄') ◁ φ.inv ▷ h₁' ⊗≫ n₂.inv ▷ (f₄' ≫ F ≫ h₁') ⊗≫
        (R ◁ c₂.inv) ▷ (F ≫ h₁') ⊗≫ 𝟙 (R ≫ f₃' ≫ f₂' ≫ f₁' ≫ F ≫ h₁')) hL).trans
    (Eq.trans ?_ ((congrArg (fun z => X ⊗≫ z) hM).trans (Eq.trans ?_
      ((congrArg (fun z => z ⊗≫ ((R ≫ f₃') ◁ n₄.hom) ▷ (g₁' ≫ H') ⊗≫
        (R ≫ f₃' ≫ f₂') ◁ ω.inv ⊗≫ 𝟙 (R ≫ f₃' ≫ f₂' ≫ f₁' ≫ F ≫ h₁')) hR.symm).trans ?_)))))
  · rw [hψ]; bicategory
  · dsimp only [X, Ω', W]; bicategory
  · rw [hω']; dsimp only [X, Ω]; rw [hq']; bicategory
  · bicategory

end

end FurtherProofs.EmergentFermions.ThreeOne
