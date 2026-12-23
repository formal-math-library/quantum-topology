/-
Strands beside the turned patterns.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.OneFour

/-!
# Strands beside the turned patterns

Three dressed coupons, of which the outer ones are closed, and two, of which one has bent legs, are
coupons of strands beside coupons of lines: the strands move to the left of the lines, past the
lines `T` and the turned line `T'`, by one family of crossings on both sides of the pattern.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.turned_three`, `turned_two`: the two sides.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

set_option maxHeartbeats 1000000 in
/-- **Three dressed coupons**, the outer ones closed, are coupons of strands beside lines. -/
theorem turned_three {T T' E B' S G Z' A F B Q' : C}
    {m₁ : (E ⊗ T) ⊗ (T' ⊗ B') ⟶ (G ⊗ T) ⊗ (T' ⊗ Z')}
    {m₂ : (T' ⊗ Z') ⊗ (S ⊗ T) ⟶ (S ⊗ T) ⊗ (T' ⊗ Z')}
    {m₄ : (F ⊗ T) ⊗ (T' ⊗ Z') ⟶ (B ⊗ T) ⊗ (T' ⊗ Q')} {kb : T' ⊗ B' ⟶ B' ⊗ T'} {ks : T' ⊗ S ⟶ S ⊗ T'}
    {kz : T' ⊗ Z' ⟶ Z' ⊗ T'} {kq : Q' ⊗ T' ⟶ T' ⊗ Q'} {b : T ⊗ B' ⟶ B' ⊗ T} {s : T ⊗ S ⟶ S ⊗ T}
    {z x : T ⊗ Z' ⟶ Z' ⊗ T} {f' : F ⊗ T ⟶ T ⊗ F} {b' : B ⊗ T ⟶ T ⊗ B} {q₀' q₁' : Q' ⊗ T ⟶ T ⊗ Q'}
    {r : Z' ⊗ S ⟶ S ⊗ Z'} {r' : T' ⊗ S ⟶ S ⊗ T'} {g₁ : E ⊗ B' ⟶ G ⊗ Z'} {g₂ : Z' ⊗ S ⟶ S ⊗ Z'}
    {g₃ : G ⊗ S ⟶ A ⊗ F} {g₄ : F ⊗ Z' ⟶ B ⊗ Q'} {t₁ t₄ : T ⊗ T' ⟶ T ⊗ T'} {t₂ : T' ⊗ T ⟶ T ⊗ T'}
    {t₃ : T ⊗ T ⟶ T ⊗ T}
    (h₁ : 𝟙 (E ⊗ (T ⊗ (T' ⊗ B'))) ⊗≫ m₁ ⊗≫ (G ⊗ T) ◁ kz ⊗≫ G ◁ z ▷ T' ⊗≫ 𝟙 (G ⊗ (Z' ⊗ (T ⊗ T'))) =
      𝟙 (E ⊗ (T ⊗ (T' ⊗ B'))) ⊗≫ (E ⊗ T) ◁ kb ⊗≫ E ◁ b ▷ T' ⊗≫ g₁ ▷ (T ⊗ T') ⊗≫ (G ⊗ Z') ◁ t₁ ⊗≫
      𝟙 (G ⊗ (Z' ⊗ (T ⊗ T'))))
    (h₂ : 𝟙 (T' ⊗ (Z' ⊗ (S ⊗ T))) ⊗≫ m₂ ⊗≫ (S ⊗ T) ◁ kz ⊗≫ S ◁ x ▷ T' ⊗≫ 𝟙 (S ⊗ (Z' ⊗ (T ⊗ T'))) =
      𝟙 (T' ⊗ (Z' ⊗ (S ⊗ T))) ⊗≫ kz ▷ (S ⊗ T) ⊗≫ Z' ◁ r' ▷ T ⊗≫ r ▷ (T' ⊗ T) ⊗≫ (S ⊗ Z') ◁ t₂ ⊗≫
      𝟙 (S ⊗ (Z' ⊗ (T ⊗ T'))))
    (h₄ : 𝟙 (F ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ m₄ ⊗≫ 𝟙 (B ⊗ (T ⊗ (T' ⊗ Q'))) =
      𝟙 (F ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ (F ⊗ T) ◁ kz ⊗≫ F ◁ z ▷ T' ⊗≫ g₄ ▷ (T ⊗ T') ⊗≫ (B ⊗ Q') ◁ t₄ ⊗≫
      B ◁ q₁' ▷ T' ⊗≫ (B ⊗ T) ◁ kq ⊗≫ 𝟙 (B ⊗ (T ⊗ (T' ⊗ Q'))))
    (h₅ : 𝟙 (F ⊗ (T ⊗ Z')) ⊗≫ f' ▷ Z' ⊗≫ T ◁ g₄ ⊗≫ 𝟙 (T ⊗ (B ⊗ Q')) =
      𝟙 (F ⊗ (T ⊗ Z')) ⊗≫ F ◁ z ⊗≫ g₄ ▷ T ⊗≫ B ◁ q₀' ⊗≫ b' ▷ Q' ⊗≫ 𝟙 (T ⊗ (B ⊗ Q')))
    (h₆ : 𝟙 (T ⊗ (T' ⊗ S)) ⊗≫ t₁ ▷ S ⊗≫ T ◁ r' ⊗≫ s ▷ T' ⊗≫ 𝟙 (S ⊗ (T ⊗ T')) =
      𝟙 (T ⊗ (T' ⊗ S)) ⊗≫ T ◁ ks ⊗≫ s ▷ T' ⊗≫ S ◁ t₁ ⊗≫ 𝟙 (S ⊗ (T ⊗ T')))
    (h₇ : 𝟙 (T ⊗ (T ⊗ Z')) ⊗≫ t₃ ▷ Z' ⊗≫ T ◁ z ⊗≫ z ▷ T ⊗≫ 𝟙 (Z' ⊗ (T ⊗ T)) =
      𝟙 (T ⊗ (T ⊗ Z')) ⊗≫ T ◁ x ⊗≫ z ▷ T ⊗≫ Z' ◁ t₃ ⊗≫ 𝟙 (Z' ⊗ (T ⊗ T)))
    (h₈ : 𝟙 (T ⊗ (Z' ⊗ S)) ⊗≫ T ◁ r ⊗≫ s ▷ Z' ⊗≫ S ◁ z ⊗≫ 𝟙 (S ⊗ (Z' ⊗ T)) =
      𝟙 (T ⊗ (Z' ⊗ S)) ⊗≫ z ▷ S ⊗≫ Z' ◁ s ⊗≫ g₂ ▷ T ⊗≫ 𝟙 (S ⊗ (Z' ⊗ T))) :
    𝟙 ((E ⊗ T) ⊗ ((T' ⊗ B') ⊗ (S ⊗ T))) ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫
      dressed s g₃ t₃ f' ▷ (T' ⊗ Z') ⊗≫ (A ⊗ T) ◁ m₄ ⊗≫ 𝟙 ((A ⊗ T) ⊗ ((B ⊗ T) ⊗ (T' ⊗ Q'))) =
      𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ ((g₁ ▷ S ⊗≫ G ◁ g₂ ⊗≫ g₃ ▷ Z' ⊗≫ A ◁ g₄) ⊗ₘ (t₁ ▷ T ⊗≫ T ◁ t₂ ⊗≫
            t₃ ▷ T' ⊗≫ T ◁ t₄)) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
  simp only [dressed, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ G ◁ s ▷ (T ⊗ (T' ⊗ Z')) ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ (A ⊗ F) ◁ t₃ ▷ (T' ⊗ Z') ⊗≫ A ◁ f' ▷ (T ⊗ (T' ⊗ Z')) ⊗≫
        (A ⊗ T) ◁ (𝟙 (F ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ m₄ ⊗≫ 𝟙 (B ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ G ◁ s ▷ (T ⊗ (T' ⊗ Z')) ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ (A ⊗ F) ◁ t₃ ▷ (T' ⊗ Z') ⊗≫ A ◁ (f' ▷ (T ⊗ (T' ⊗ Z')) ≫
          (T ⊗ F) ◁ (T ◁ kz)) ⊗≫ (A ⊗ (T ⊗ F)) ◁ z ▷ T' ⊗≫ (A ⊗ T) ◁ g₄ ▷ (T ⊗ T') ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [h₄]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ G ◁ s ▷ (T ⊗ (T' ⊗ Z')) ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ (A ⊗ F) ◁ t₃ ▷ (T' ⊗ Z') ⊗≫ (A ⊗ (F ⊗ (T ⊗ T))) ◁ kz ⊗≫
        A ◁ (f' ▷ (T ⊗ Z') ≫ (T ⊗ F) ◁ z) ▷ T' ⊗≫ (A ⊗ T) ◁ g₄ ▷ (T ⊗ T') ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ G ◁ s ▷ (T ⊗ (T' ⊗ Z')) ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ (A ⊗ F) ◁ t₃ ▷ (T' ⊗ Z') ⊗≫ (A ⊗ (F ⊗ (T ⊗ T))) ◁ kz ⊗≫
        (A ⊗ (F ⊗ T)) ◁ z ▷ T' ⊗≫ A ◁ (𝟙 (F ⊗ (T ⊗ Z')) ⊗≫ f' ▷ Z' ⊗≫ T ◁ g₄ ⊗≫
          𝟙 (T ⊗ (B ⊗ Q'))) ▷ (T ⊗ T') ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫
        (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ G ◁ s ▷ (T ⊗ (T' ⊗ Z')) ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ (A ⊗ F) ◁ (t₃ ▷ (T' ⊗ Z') ≫ (T ⊗ T) ◁ kz) ⊗≫
        (A ⊗ (F ⊗ T)) ◁ z ▷ T' ⊗≫ (A ⊗ F) ◁ z ▷ (T ⊗ T') ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫
        (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [h₅]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ G ◁ s ▷ (T ⊗ (T' ⊗ Z')) ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ (A ⊗ (F ⊗ (T ⊗ T))) ◁ kz ⊗≫
        (A ⊗ F) ◁ (𝟙 (T ⊗ (T ⊗ Z')) ⊗≫ t₃ ▷ Z' ⊗≫ T ◁ z ⊗≫ z ▷ T ⊗≫ 𝟙 (Z' ⊗ (T ⊗ T))) ▷ T' ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ ((G ◁ s ⊗≫ g₃ ▷ T) ▷ (T ⊗ (T' ⊗ Z')) ≫
          ((A ⊗ F) ⊗ T) ◁ (T ◁ kz)) ⊗≫ (A ⊗ (F ⊗ T)) ◁ x ▷ T' ⊗≫ (A ⊗ F) ◁ z ▷ (T ⊗ T') ⊗≫
        (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫
        A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [h₇]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ (G ⊗ (T ⊗ (S ⊗ T))) ◁ kz ⊗≫ ((G ◁ s ⊗≫
            g₃ ▷ T) ▷ (T ⊗ Z') ≫ ((A ⊗ F) ⊗ T) ◁ x) ▷ T' ⊗≫ (A ⊗ F) ◁ z ▷ (T ⊗ T') ⊗≫
        (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫
        A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ (𝟙 (T' ⊗ (Z' ⊗ (S ⊗ T))) ⊗≫ m₂ ⊗≫ (S ⊗ T) ◁ kz ⊗≫
          S ◁ x ▷ T' ⊗≫ 𝟙 (S ⊗ (Z' ⊗ (T ⊗ T')))) ⊗≫ G ◁ s ▷ (Z' ⊗ (T ⊗ T')) ⊗≫
        g₃ ▷ (T ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ (A ⊗ F) ◁ z ▷ (T ⊗ T') ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ kz ▷ (S ⊗ T) ⊗≫ (G ⊗ (T ⊗ Z')) ◁ r' ▷ T ⊗≫
        (G ⊗ T) ◁ r ▷ (T' ⊗ T) ⊗≫ G ◁ (((T ⊗ S) ⊗ Z') ◁ t₂ ≫ (s ▷ Z') ▷ (T ⊗ T')) ⊗≫
        g₃ ▷ (T ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ (A ⊗ F) ◁ z ▷ (T ⊗ T') ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ kz ▷ (S ⊗ T) ⊗≫ (G ⊗ (T ⊗ Z')) ◁ r' ▷ T ⊗≫
        (G ⊗ T) ◁ r ▷ (T' ⊗ T) ⊗≫ G ◁ s ▷ (Z' ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ (S ⊗ (T ⊗ Z'))) ◁ t₂ ⊗≫
        (g₃ ▷ (T ⊗ Z') ≫ (A ⊗ F) ◁ z) ▷ (T ⊗ T') ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ kz ▷ (S ⊗ T) ⊗≫ (G ⊗ (T ⊗ Z')) ◁ r' ▷ T ⊗≫
        (G ⊗ T) ◁ r ▷ (T' ⊗ T) ⊗≫ G ◁ s ▷ (Z' ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ S) ◁ ((T ⊗ Z') ◁ t₂ ≫
          z ▷ (T ⊗ T')) ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ kz ▷ (S ⊗ T) ⊗≫ (G ⊗ (T ⊗ Z')) ◁ r' ▷ T ⊗≫
        G ◁ (𝟙 (T ⊗ (Z' ⊗ S)) ⊗≫ T ◁ r ⊗≫ s ▷ Z' ⊗≫ S ◁ z ⊗≫ 𝟙 (S ⊗ (Z' ⊗ T))) ▷ (T' ⊗ T) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ (G ⊗ T) ◁ kz ▷ (S ⊗ T) ⊗≫ G ◁ ((T ⊗ Z') ◁ r' ≫
          z ▷ (S ⊗ T')) ▷ T ⊗≫ (G ⊗ Z') ◁ s ▷ (T' ⊗ T) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [h₈]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 (E ⊗ (T ⊗ (T' ⊗ B'))) ⊗≫ m₁ ⊗≫ (G ⊗ T) ◁ kz ⊗≫ G ◁ z ▷ T' ⊗≫
          𝟙 (G ⊗ (Z' ⊗ (T ⊗ T')))) ▷ (S ⊗ T) ⊗≫ (G ⊗ (Z' ⊗ T)) ◁ r' ▷ T ⊗≫
        (G ⊗ Z') ◁ s ▷ (T' ⊗ T) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫
        g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫
        (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        g₁ ▷ (T ⊗ (T' ⊗ (S ⊗ T))) ⊗≫ (G ⊗ Z') ◁ (𝟙 (T ⊗ (T' ⊗ S)) ⊗≫ t₁ ▷ S ⊗≫ T ◁ r' ⊗≫
          s ▷ T' ⊗≫ 𝟙 (S ⊗ (T ⊗ T'))) ▷ T ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (g₁ ▷ (T ⊗ (T' ⊗ S)) ≫
          (G ⊗ Z') ◁ (T ◁ ks)) ▷ T ⊗≫ (G ⊗ Z') ◁ s ▷ (T' ⊗ T) ⊗≫ (G ⊗ (Z' ⊗ S)) ◁ t₁ ▷ T ⊗≫
        G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫
        A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [h₆]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (g₁ ▷ (T ⊗ S) ≫ (G ⊗ Z') ◁ s) ▷ (T' ⊗ T) ⊗≫ (G ⊗ (Z' ⊗ S)) ◁ t₁ ▷ T ⊗≫
        G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫
        A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ G ◁ ((Z' ⊗ S) ◁ t₁ ≫
          g₂ ▷ (T ⊗ T')) ▷ T ⊗≫ (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫
        A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        (((G ⊗ S) ⊗ Z') ◁ (t₁ ▷ T ⊗≫ T ◁ t₂) ≫ (g₃ ▷ Z') ▷ (T ⊗ (T ⊗ T'))) ⊗≫
        (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫
        A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        g₃ ▷ (Z' ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ A ◁ ((F ⊗ Z') ◁ (t₁ ▷ T ⊗≫ T ◁ t₂ ⊗≫ t₃ ▷ T') ≫
          g₄ ▷ ((T ⊗ T) ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        g₃ ▷ (Z' ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ A ◁ g₄ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (A ⊗ (B ⊗ Q')) ◁ t₁ ▷ T ⊗≫
        (A ⊗ (B ⊗ (Q' ⊗ T))) ◁ t₂ ⊗≫ (A ⊗ (B ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ A ◁ ((B ◁ q₀' ⊗≫
            b' ▷ Q') ▷ (T ⊗ T') ≫ ((T ⊗ B) ⊗ Q') ◁ t₄) ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

set_option maxHeartbeats 1000000 in
/-- **Two dressed coupons**, one with bent legs, are coupons of strands beside lines. -/
theorem turned_two {T T' E B' S A B Q' V : C} {m₅ : (T' ⊗ B') ⊗ (S ⊗ T) ⟶ (V ⊗ T) ⊗ (T' ⊗ Q')}
    {kb : T' ⊗ B' ⟶ B' ⊗ T'} {ks : T' ⊗ S ⟶ S ⊗ T'} {kq : Q' ⊗ T' ⟶ T' ⊗ Q'} {b : T ⊗ B' ⟶ B' ⊗ T}
    {s : T ⊗ S ⟶ S ⊗ T} {v : T ⊗ V ⟶ V ⊗ T} {q : T ⊗ Q' ⟶ Q' ⊗ T} {b' : B ⊗ T ⟶ T ⊗ B}
    {q₀' q₁' : Q' ⊗ T ⟶ T ⊗ Q'} {g₅ : B' ⊗ S ⟶ V ⊗ Q'} {g₆ : E ⊗ V ⟶ A ⊗ B} {t₅ : T' ⊗ T ⟶ T ⊗ T'}
    {t₃ : T ⊗ T ⟶ T ⊗ T}
    (h₁ : 𝟙 (T' ⊗ (B' ⊗ (S ⊗ T))) ⊗≫ m₅ ⊗≫ 𝟙 (V ⊗ (T ⊗ (T' ⊗ Q'))) =
      𝟙 (T' ⊗ (B' ⊗ (S ⊗ T))) ⊗≫ kb ▷ (S ⊗ T) ⊗≫ B' ◁ ks ▷ T ⊗≫ g₅ ▷ (T' ⊗ T) ⊗≫ (V ⊗ Q') ◁ t₅ ⊗≫
      V ◁ q₀' ▷ T' ⊗≫ (V ⊗ T) ◁ kq ⊗≫ 𝟙 (V ⊗ (T ⊗ (T' ⊗ Q'))))
    (h₂ : 𝟙 (T ⊗ (Q' ⊗ T)) ⊗≫ T ◁ q₀' ⊗≫ t₃ ▷ Q' ⊗≫ 𝟙 (T ⊗ (T ⊗ Q')) =
      𝟙 (T ⊗ (Q' ⊗ T)) ⊗≫ q ▷ T ⊗≫ Q' ◁ t₃ ⊗≫ q₀' ▷ T ⊗≫ T ◁ q₁' ⊗≫ 𝟙 (T ⊗ (T ⊗ Q')))
    (h₃ : 𝟙 (T ⊗ (B' ⊗ S)) ⊗≫ T ◁ g₅ ⊗≫ v ▷ Q' ⊗≫ V ◁ q ⊗≫ 𝟙 (V ⊗ (Q' ⊗ T)) =
      𝟙 (T ⊗ (B' ⊗ S)) ⊗≫ b ▷ S ⊗≫ B' ◁ s ⊗≫ g₅ ▷ T ⊗≫ 𝟙 (V ⊗ (Q' ⊗ T))) :
    𝟙 ((E ⊗ T) ⊗ ((T' ⊗ B') ⊗ (S ⊗ T))) ⊗≫ (E ⊗ T) ◁ m₅ ⊗≫ dressed v g₆ t₃ b' ▷ (T' ⊗ Q') ⊗≫
      𝟙 ((A ⊗ T) ⊗ ((B ⊗ T) ⊗ (T' ⊗ Q'))) =
      𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ ((E ◁ g₅ ⊗≫ g₆ ▷ Q') ⊗ₘ (T ◁ t₅ ⊗≫ t₃ ▷ T')) ⊗≫
        (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫ A ◁ b' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁' ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq ⊗≫ 𝟙 _ := by
  simp only [dressed, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ (𝟙 (T' ⊗ (B' ⊗ (S ⊗ T))) ⊗≫ m₅ ⊗≫ 𝟙 (V ⊗ (T ⊗ (T' ⊗ Q')))) ⊗≫
        E ◁ v ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ (A ⊗ B) ◁ t₃ ▷ (T' ⊗ Q') ⊗≫
        A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks ▷ T ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (T ⊗ (V ⊗ Q'))) ◁ t₅ ⊗≫ (E ⊗ (T ⊗ V)) ◁ q₀' ▷ T' ⊗≫ (E ⊗ (T ⊗ (V ⊗ T))) ◁ kq ⊗≫
        E ◁ v ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ (g₆ ▷ (T ⊗ T) ≫ (A ⊗ B) ◁ t₃) ▷ (T' ⊗ Q') ⊗≫
        A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks ▷ T ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (T ⊗ (V ⊗ Q'))) ◁ t₅ ⊗≫ E ◁ ((T ⊗ V) ◁ (q₀' ▷ T' ⊗≫ T ◁ kq) ≫
          v ▷ (T ⊗ (T' ⊗ Q'))) ⊗≫ (E ⊗ V) ◁ t₃ ▷ (T' ⊗ Q') ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks ▷ T ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (T ⊗ (V ⊗ Q'))) ◁ t₅ ⊗≫ E ◁ v ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₀' ▷ T' ⊗≫
        (E ⊗ V) ◁ ((T ⊗ T) ◁ kq ≫ t₃ ▷ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks ▷ T ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (T ⊗ (V ⊗ Q'))) ◁ t₅ ⊗≫ E ◁ v ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (E ⊗ V) ◁ (𝟙 (T ⊗ (Q' ⊗ T)) ⊗≫
          T ◁ q₀' ⊗≫ t₃ ▷ Q' ⊗≫ 𝟙 (T ⊗ (T ⊗ Q'))) ▷ T' ⊗≫ (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq ⊗≫
        g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks ▷ T ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫
        E ◁ (((T ⊗ V) ⊗ Q') ◁ t₅ ≫ (v ▷ Q') ▷ (T ⊗ T')) ⊗≫ (E ⊗ V) ◁ q ▷ (T ⊗ T') ⊗≫
        (E ⊗ (V ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (E ⊗ V) ◁ q₀' ▷ (T ⊗ T') ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₁' ▷ T' ⊗≫
        (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        𝟙 _ := by
      rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks ▷ T ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫
        E ◁ v ▷ (Q' ⊗ (T' ⊗ T)) ⊗≫ (E ⊗ V) ◁ ((T ⊗ Q') ◁ t₅ ≫ q ▷ (T ⊗ T')) ⊗≫
        (E ⊗ (V ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (E ⊗ V) ◁ q₀' ▷ (T ⊗ T') ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₁' ▷ T' ⊗≫
        (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks ▷ T ⊗≫ E ◁ (𝟙 (T ⊗ (B' ⊗ S)) ⊗≫
          T ◁ g₅ ⊗≫ v ▷ Q' ⊗≫ V ◁ q ⊗≫ 𝟙 (V ⊗ (Q' ⊗ T))) ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (V ⊗ (Q' ⊗ T))) ◁ t₅ ⊗≫ (E ⊗ (V ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (E ⊗ V) ◁ q₀' ▷ (T ⊗ T') ⊗≫
        (E ⊗ (V ⊗ T)) ◁ q₁' ▷ T' ⊗≫ (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ ((T ⊗ B') ◁ ks ≫ b ▷ (S ⊗ T')) ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ E ◁ g₅ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (E ⊗ (V ⊗ (Q' ⊗ T))) ◁ t₅ ⊗≫
        (E ⊗ (V ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (E ⊗ V) ◁ q₀' ▷ (T ⊗ T') ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₁' ▷ T' ⊗≫
        (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        𝟙 _ := by
      rw [h₃]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ E ◁ g₅ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ ((E ⊗ V) ◁ ((Q' ⊗ T) ◁ t₅ ⊗≫
            Q' ◁ t₃ ▷ T' ⊗≫ q₀' ▷ (T ⊗ T') ⊗≫ T ◁ q₁' ▷ T' ⊗≫ (T ⊗ T) ◁ kq) ≫
          g₆ ▷ ((T ⊗ T) ⊗ (T' ⊗ Q'))) ⊗≫ A ◁ b' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ T) ◁ kb ▷ (S ⊗ T) ⊗≫ E ◁ b ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks ▷ T ⊗≫
        (E ⊗ B') ◁ s ▷ (T' ⊗ T) ⊗≫ E ◁ g₅ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ g₆ ▷ (Q' ⊗ (T ⊗ (T' ⊗ T))) ⊗≫
        (A ⊗ (B ⊗ (Q' ⊗ T))) ◁ t₅ ⊗≫ (A ⊗ (B ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (A ⊗ B) ◁ q₀' ▷ (T ⊗ T') ⊗≫
        A ◁ ((B ⊗ T) ◁ (q₁' ▷ T' ⊗≫ T ◁ kq) ≫ b' ▷ (T ⊗ (T' ⊗ Q'))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end FurtherTheorems.GeneralisedOrbifolds
