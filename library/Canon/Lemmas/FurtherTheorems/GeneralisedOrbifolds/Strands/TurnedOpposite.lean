/-
Strands beside the turned patterns with the signs changed.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.OneFour

/-!
# Strands beside the turned patterns with the signs changed

Three dressed coupons, of which the outer ones are closed, and two, of which one has bent legs, are
coupons of strands beside coupons of lines: the strands move to the left of the lines, past the
lines `T` and the turned line `T'`, by one family of crossings on both sides of the pattern.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.turned_three_opposite`, `turned_two_opposite`: the two sides.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

set_option maxHeartbeats 1000000 in
/-- **Three dressed coupons**, the outer ones closed, with the signs changed. -/
theorem turned_three_opposite {T T' E B' S G Z' A F B Q' : C}
    {m₁ : (G ⊗ T) ⊗ (T' ⊗ Z') ⟶ (E ⊗ T) ⊗ (T' ⊗ B')}
    {m₂ : (S ⊗ T) ⊗ (T' ⊗ Z') ⟶ (T' ⊗ Z') ⊗ (S ⊗ T)}
    {m₄ : (B ⊗ T) ⊗ (T' ⊗ Q') ⟶ (F ⊗ T) ⊗ (T' ⊗ Z')} {kb' : B' ⊗ T' ⟶ T' ⊗ B'}
    {ks' : S ⊗ T' ⟶ T' ⊗ S} {kz' : Z' ⊗ T' ⟶ T' ⊗ Z'} {kq' : T' ⊗ Q' ⟶ Q' ⊗ T'}
    {b' : B' ⊗ T ⟶ T ⊗ B'} {s' : S ⊗ T ⟶ T ⊗ S} {z' x' : Z' ⊗ T ⟶ T ⊗ Z'} {f : T ⊗ F ⟶ F ⊗ T}
    {e : T ⊗ B ⟶ B ⊗ T} {q₀ q₁ : T ⊗ Q' ⟶ Q' ⊗ T} {r : S ⊗ Z' ⟶ Z' ⊗ S} {r' : S ⊗ T' ⟶ T' ⊗ S}
    {g₁ : G ⊗ Z' ⟶ E ⊗ B'} {g₂ : S ⊗ Z' ⟶ Z' ⊗ S} {g₃ : A ⊗ F ⟶ G ⊗ S} {g₄ : B ⊗ Q' ⟶ F ⊗ Z'}
    {t₁ t₄ : T ⊗ T' ⟶ T ⊗ T'} {t₂ : T ⊗ T' ⟶ T' ⊗ T} {t₃ : T ⊗ T ⟶ T ⊗ T}
    (h₁ : 𝟙 (G ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ G ◁ z' ▷ T' ⊗≫ (G ⊗ T) ◁ kz' ⊗≫ m₁ ⊗≫ 𝟙 (E ⊗ (T ⊗ (T' ⊗ B'))) =
      𝟙 (G ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ (G ⊗ Z') ◁ t₁ ⊗≫ g₁ ▷ (T ⊗ T') ⊗≫ E ◁ b' ▷ T' ⊗≫ (E ⊗ T) ◁ kb' ⊗≫
      𝟙 (E ⊗ (T ⊗ (T' ⊗ B'))))
    (h₂ : 𝟙 (S ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ S ◁ x' ▷ T' ⊗≫ (S ⊗ T) ◁ kz' ⊗≫ m₂ ⊗≫ 𝟙 (T' ⊗ (Z' ⊗ (S ⊗ T))) =
      𝟙 (S ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ (S ⊗ Z') ◁ t₂ ⊗≫ r ▷ (T' ⊗ T) ⊗≫ Z' ◁ r' ▷ T ⊗≫ kz' ▷ (S ⊗ T) ⊗≫
      𝟙 (T' ⊗ (Z' ⊗ (S ⊗ T))))
    (h₄ : 𝟙 (B ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ m₄ ⊗≫ 𝟙 (F ⊗ (T ⊗ (T' ⊗ Z'))) =
      𝟙 (B ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ (B ⊗ T) ◁ kq' ⊗≫ B ◁ q₁ ▷ T' ⊗≫ (B ⊗ Q') ◁ t₄ ⊗≫ g₄ ▷ (T ⊗ T') ⊗≫
      F ◁ z' ▷ T' ⊗≫ (F ⊗ T) ◁ kz' ⊗≫ 𝟙 (F ⊗ (T ⊗ (T' ⊗ Z'))))
    (h₅ : 𝟙 (T ⊗ (B ⊗ Q')) ⊗≫ T ◁ g₄ ⊗≫ f ▷ Z' ⊗≫ 𝟙 (F ⊗ (T ⊗ Z')) =
      𝟙 (T ⊗ (B ⊗ Q')) ⊗≫ e ▷ Q' ⊗≫ B ◁ q₀ ⊗≫ g₄ ▷ T ⊗≫ F ◁ z' ⊗≫ 𝟙 (F ⊗ (T ⊗ Z')))
    (h₆ : 𝟙 (S ⊗ (T ⊗ T')) ⊗≫ s' ▷ T' ⊗≫ T ◁ r' ⊗≫ t₁ ▷ S ⊗≫ 𝟙 (T ⊗ (T' ⊗ S)) =
      𝟙 (S ⊗ (T ⊗ T')) ⊗≫ S ◁ t₁ ⊗≫ s' ▷ T' ⊗≫ T ◁ ks' ⊗≫ 𝟙 (T ⊗ (T' ⊗ S)))
    (h₇ : 𝟙 (Z' ⊗ (T ⊗ T)) ⊗≫ z' ▷ T ⊗≫ T ◁ z' ⊗≫ t₃ ▷ Z' ⊗≫ 𝟙 (T ⊗ (T ⊗ Z')) =
      𝟙 (Z' ⊗ (T ⊗ T)) ⊗≫ Z' ◁ t₃ ⊗≫ z' ▷ T ⊗≫ T ◁ x' ⊗≫ 𝟙 (T ⊗ (T ⊗ Z')))
    (h₈ : 𝟙 (S ⊗ (Z' ⊗ T)) ⊗≫ S ◁ z' ⊗≫ s' ▷ Z' ⊗≫ T ◁ r ⊗≫ 𝟙 (T ⊗ (Z' ⊗ S)) =
      𝟙 (S ⊗ (Z' ⊗ T)) ⊗≫ g₂ ▷ T ⊗≫ Z' ◁ s' ⊗≫ z' ▷ S ⊗≫ 𝟙 (T ⊗ (Z' ⊗ S))) :
    𝟙 ((A ⊗ T) ⊗ ((B ⊗ T) ⊗ (T' ⊗ Q'))) ⊗≫ (A ⊗ T) ◁ m₄ ⊗≫ dressed f g₃ t₃ s' ▷ (T' ⊗ Z') ⊗≫
      (G ⊗ T) ◁ m₂ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 ((E ⊗ T) ⊗ ((T' ⊗ B') ⊗ (S ⊗ T))) =
      𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ ((A ◁ g₄ ⊗≫ g₃ ▷ Z' ⊗≫ G ◁ g₂ ⊗≫ g₁ ▷ S) ⊗ₘ (T ◁ t₄ ⊗≫ t₃ ▷ T' ⊗≫
            T ◁ t₂ ⊗≫ t₁ ▷ T)) ⊗≫ (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫
        E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
  simp only [dressed, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ m₄ ⊗≫ A ◁ f ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (g₃ ▷ (T ⊗ T) ≫
          (G ⊗ S) ◁ t₃) ▷ (T' ⊗ Z') ⊗≫ G ◁ s' ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫
        m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ (𝟙 (B ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ m₄ ⊗≫ 𝟙 (F ⊗ (T ⊗ (T' ⊗ Z')))) ⊗≫
        A ◁ f ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (A ⊗ F) ◁ t₃ ▷ (T' ⊗ Z') ⊗≫ g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫
        G ◁ s' ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ T) ◁ g₄ ▷ (T ⊗ T') ⊗≫ (A ⊗ (T ⊗ F)) ◁ z' ▷ T' ⊗≫
        A ◁ (((T ⊗ F) ⊗ T) ◁ kz' ≫ (f ▷ T) ▷ (T' ⊗ Z')) ⊗≫ (A ⊗ F) ◁ t₃ ▷ (T' ⊗ Z') ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ G ◁ s' ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫
        m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₄]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ (A ⊗ T) ◁ g₄ ▷ (T ⊗ T') ⊗≫ A ◁ ((T ⊗ F) ◁ z' ≫
          f ▷ (T ⊗ Z')) ▷ T' ⊗≫ (A ⊗ (F ⊗ (T ⊗ T))) ◁ kz' ⊗≫ (A ⊗ F) ◁ t₃ ▷ (T' ⊗ Z') ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ G ◁ s' ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫
        m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ (𝟙 (T ⊗ (B ⊗ Q')) ⊗≫ T ◁ g₄ ⊗≫ f ▷ Z' ⊗≫
          𝟙 (F ⊗ (T ⊗ Z'))) ▷ (T ⊗ T') ⊗≫ (A ⊗ (F ⊗ T)) ◁ z' ▷ T' ⊗≫
        (A ⊗ (F ⊗ (T ⊗ T))) ◁ kz' ⊗≫ (A ⊗ F) ◁ t₃ ▷ (T' ⊗ Z') ⊗≫ g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫
        G ◁ s' ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ F) ◁ z' ▷ (T ⊗ T') ⊗≫ (A ⊗ (F ⊗ T)) ◁ z' ▷ T' ⊗≫
        (A ⊗ F) ◁ ((T ⊗ T) ◁ kz' ≫ t₃ ▷ (T' ⊗ Z')) ⊗≫ g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫
        G ◁ s' ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₅]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ F) ◁ (𝟙 (Z' ⊗ (T ⊗ T)) ⊗≫ z' ▷ T ⊗≫ T ◁ z' ⊗≫
          t₃ ▷ Z' ⊗≫ 𝟙 (T ⊗ (T ⊗ Z'))) ▷ T' ⊗≫ (A ⊗ (F ⊗ (T ⊗ T))) ◁ kz' ⊗≫
        g₃ ▷ (T ⊗ (T ⊗ (T' ⊗ Z'))) ⊗≫ G ◁ s' ▷ (T ⊗ (T' ⊗ Z')) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫
        m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ (A ⊗ F) ◁ z' ▷ (T ⊗ T') ⊗≫
        (A ⊗ (F ⊗ T)) ◁ x' ▷ T' ⊗≫ (((A ⊗ F) ⊗ (T ⊗ T)) ◁ kz' ≫ (g₃ ▷ (T ⊗ T) ⊗≫
            G ◁ s' ▷ T) ▷ (T' ⊗ Z')) ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₇]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ (A ⊗ F) ◁ z' ▷ (T ⊗ T') ⊗≫
        (((A ⊗ F) ⊗ T) ◁ x' ≫ (g₃ ▷ T ⊗≫ G ◁ s') ▷ (T ⊗ Z')) ▷ T' ⊗≫
        (G ⊗ (T ⊗ (S ⊗ T))) ◁ kz' ⊗≫ (G ⊗ T) ◁ m₂ ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ (A ⊗ F) ◁ z' ▷ (T ⊗ T') ⊗≫
        g₃ ▷ (T ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ G ◁ s' ▷ (Z' ⊗ (T ⊗ T')) ⊗≫
        (G ⊗ T) ◁ (𝟙 (S ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ S ◁ x' ▷ T' ⊗≫ (S ⊗ T) ◁ kz' ⊗≫ m₂ ⊗≫
          𝟙 (T' ⊗ (Z' ⊗ (S ⊗ T)))) ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ (A ⊗ F) ◁ z' ▷ (T ⊗ T') ⊗≫
        g₃ ▷ (T ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ G ◁ (s' ▷ (Z' ⊗ (T ⊗ T')) ≫ (T ⊗ S) ◁ (Z' ◁ t₂)) ⊗≫
        (G ⊗ T) ◁ r ▷ (T' ⊗ T) ⊗≫ (G ⊗ (T ⊗ Z')) ◁ r' ▷ T ⊗≫ (G ⊗ T) ◁ kz' ▷ (S ⊗ T) ⊗≫
        m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ ((A ⊗ F) ◁ z' ≫
          g₃ ▷ (T ⊗ Z')) ▷ (T ⊗ T') ⊗≫ (G ⊗ (S ⊗ (T ⊗ Z'))) ◁ t₂ ⊗≫
        G ◁ s' ▷ (Z' ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ T) ◁ r ▷ (T' ⊗ T) ⊗≫ (G ⊗ (T ⊗ Z')) ◁ r' ▷ T ⊗≫
        (G ⊗ T) ◁ kz' ▷ (S ⊗ T) ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (G ⊗ S) ◁ (z' ▷ (T ⊗ T') ≫ (T ⊗ Z') ◁ t₂) ⊗≫ G ◁ s' ▷ (Z' ⊗ (T' ⊗ T)) ⊗≫
        (G ⊗ T) ◁ r ▷ (T' ⊗ T) ⊗≫ (G ⊗ (T ⊗ Z')) ◁ r' ▷ T ⊗≫ (G ⊗ T) ◁ kz' ▷ (S ⊗ T) ⊗≫
        m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ G ◁ (𝟙 (S ⊗ (Z' ⊗ T)) ⊗≫ S ◁ z' ⊗≫ s' ▷ Z' ⊗≫ T ◁ r ⊗≫
          𝟙 (T ⊗ (Z' ⊗ S))) ▷ (T' ⊗ T) ⊗≫ (G ⊗ (T ⊗ Z')) ◁ r' ▷ T ⊗≫
        (G ⊗ T) ◁ kz' ▷ (S ⊗ T) ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ Z') ◁ s' ▷ (T' ⊗ T) ⊗≫
        G ◁ (z' ▷ (S ⊗ T') ≫ (T ⊗ Z') ◁ r') ▷ T ⊗≫ (G ⊗ T) ◁ kz' ▷ (S ⊗ T) ⊗≫ m₁ ▷ (S ⊗ T) ⊗≫
        𝟙 _ := by
      rw [h₈]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ Z') ◁ s' ▷ (T' ⊗ T) ⊗≫
        (G ⊗ (Z' ⊗ T)) ◁ r' ▷ T ⊗≫ (𝟙 (G ⊗ (Z' ⊗ (T ⊗ T'))) ⊗≫ G ◁ z' ▷ T' ⊗≫ (G ⊗ T) ◁ kz' ⊗≫
          m₁ ⊗≫ 𝟙 (E ⊗ (T ⊗ (T' ⊗ B')))) ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        (G ⊗ Z') ◁ (𝟙 (S ⊗ (T ⊗ T')) ⊗≫ s' ▷ T' ⊗≫ T ◁ r' ⊗≫ t₁ ▷ S ⊗≫
          𝟙 (T ⊗ (T' ⊗ S))) ▷ T ⊗≫ g₁ ▷ (T ⊗ (T' ⊗ (S ⊗ T))) ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ (Z' ⊗ S)) ◁ t₁ ▷ T ⊗≫
        (G ⊗ Z') ◁ s' ▷ (T' ⊗ T) ⊗≫ (((G ⊗ Z') ⊗ T) ◁ ks' ≫ (g₁ ▷ T) ▷ (T' ⊗ S)) ▷ T ⊗≫
        E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₆]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (G ⊗ (Z' ⊗ S)) ◁ t₁ ▷ T ⊗≫
        ((G ⊗ Z') ◁ s' ≫ g₁ ▷ (T ⊗ S)) ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫
        E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        (G ⊗ (S ⊗ (Z' ⊗ T))) ◁ t₂ ⊗≫ G ◁ (g₂ ▷ (T ⊗ T') ≫ (Z' ⊗ S) ◁ t₁) ▷ T ⊗≫
        g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫
        E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (A ⊗ (F ⊗ Z')) ◁ t₃ ▷ T' ⊗≫ (g₃ ▷ ((Z' ⊗ T) ⊗ (T ⊗ T')) ≫
          (G ⊗ S) ◁ ((Z' ⊗ T) ◁ t₂ ⊗≫ Z' ◁ t₁ ▷ T)) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫
        E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        (A ⊗ (T ⊗ (B ⊗ Q'))) ◁ t₄ ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        A ◁ (g₄ ▷ ((T ⊗ T) ⊗ T') ≫ (F ⊗ Z') ◁ (t₃ ▷ T' ⊗≫ T ◁ t₂ ⊗≫ t₁ ▷ T)) ⊗≫
        g₃ ▷ (Z' ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫
        (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        A ◁ (((T ⊗ B) ⊗ Q') ◁ t₄ ≫ (e ▷ Q' ⊗≫ B ◁ q₀) ▷ (T ⊗ T')) ⊗≫
        (A ⊗ (B ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (A ⊗ (B ⊗ (Q' ⊗ T))) ◁ t₂ ⊗≫ (A ⊗ (B ⊗ Q')) ◁ t₁ ▷ T ⊗≫
        A ◁ g₄ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ g₃ ▷ (Z' ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫
        E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ A ◁ ((B ⊗ Q') ◁ (T ◁ t₄ ⊗≫
            t₃ ▷ T' ⊗≫ T ◁ t₂ ⊗≫ t₁ ▷ T) ≫ g₄ ▷ ((T ⊗ T') ⊗ T)) ⊗≫
        g₃ ▷ (Z' ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫
        (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫
        (((A ⊗ F) ⊗ Z') ◁ (T ◁ t₄ ⊗≫ t₃ ▷ T' ⊗≫ T ◁ t₂ ⊗≫ t₁ ▷ T) ≫
          (g₃ ▷ Z') ▷ ((T ⊗ T') ⊗ T)) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫
        E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫
        g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ G ◁ ((S ⊗ Z') ◁ (T ◁ t₄ ⊗≫ t₃ ▷ T' ⊗≫ T ◁ t₂ ⊗≫
            t₁ ▷ T) ≫ g₂ ▷ ((T ⊗ T') ⊗ T)) ⊗≫ g₁ ▷ (S ⊗ (T ⊗ (T' ⊗ T))) ⊗≫
        (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ A ◁ g₄ ▷ (T ⊗ (T ⊗ T')) ⊗≫
        g₃ ▷ (Z' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T ⊗ T')) ⊗≫ (((G ⊗ Z') ⊗ S) ◁ (T ◁ t₄ ⊗≫
            t₃ ▷ T' ⊗≫ T ◁ t₂ ⊗≫ t₁ ▷ T) ≫ (g₁ ▷ S) ▷ ((T ⊗ T') ⊗ T)) ⊗≫
        (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

set_option maxHeartbeats 1000000 in
/-- **Two dressed coupons**, one with bent legs, with the signs changed. -/
theorem turned_two_opposite {T T' E B' S A B Q' V : C}
    {m₅ : (V ⊗ T) ⊗ (T' ⊗ Q') ⟶ (T' ⊗ B') ⊗ (S ⊗ T)} {kb' : B' ⊗ T' ⟶ T' ⊗ B'}
    {ks' : S ⊗ T' ⟶ T' ⊗ S} {kq' : T' ⊗ Q' ⟶ Q' ⊗ T'} {b' : B' ⊗ T ⟶ T ⊗ B'} {s' : S ⊗ T ⟶ T ⊗ S}
    {v' : V ⊗ T ⟶ T ⊗ V} {q' : Q' ⊗ T ⟶ T ⊗ Q'} {e : T ⊗ B ⟶ B ⊗ T} {q₀ q₁ : T ⊗ Q' ⟶ Q' ⊗ T}
    {g₅ : V ⊗ Q' ⟶ B' ⊗ S} {g₆ : A ⊗ B ⟶ E ⊗ V} {t₅ : T ⊗ T' ⟶ T' ⊗ T} {t₃ : T ⊗ T ⟶ T ⊗ T}
    (h₁ : 𝟙 (V ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ m₅ ⊗≫ 𝟙 (T' ⊗ (B' ⊗ (S ⊗ T))) =
      𝟙 (V ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ (V ⊗ T) ◁ kq' ⊗≫ V ◁ q₀ ▷ T' ⊗≫ (V ⊗ Q') ◁ t₅ ⊗≫ g₅ ▷ (T' ⊗ T) ⊗≫
      B' ◁ ks' ▷ T ⊗≫ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 (T' ⊗ (B' ⊗ (S ⊗ T))))
    (h₂ : 𝟙 (T ⊗ (T ⊗ Q')) ⊗≫ t₃ ▷ Q' ⊗≫ T ◁ q₀ ⊗≫ 𝟙 (T ⊗ (Q' ⊗ T)) =
      𝟙 (T ⊗ (T ⊗ Q')) ⊗≫ T ◁ q₁ ⊗≫ q₀ ▷ T ⊗≫ Q' ◁ t₃ ⊗≫ q' ▷ T ⊗≫ 𝟙 (T ⊗ (Q' ⊗ T)))
    (h₃ : 𝟙 (V ⊗ (Q' ⊗ T)) ⊗≫ V ◁ q' ⊗≫ v' ▷ Q' ⊗≫ T ◁ g₅ ⊗≫ 𝟙 (T ⊗ (B' ⊗ S)) =
      𝟙 (V ⊗ (Q' ⊗ T)) ⊗≫ g₅ ▷ T ⊗≫ B' ◁ s' ⊗≫ b' ▷ S ⊗≫ 𝟙 (T ⊗ (B' ⊗ S))) :
    𝟙 ((A ⊗ T) ⊗ ((B ⊗ T) ⊗ (T' ⊗ Q'))) ⊗≫ dressed e g₆ t₃ v' ▷ (T' ⊗ Q') ⊗≫ (E ⊗ T) ◁ m₅ ⊗≫
      𝟙 ((E ⊗ T) ⊗ ((T' ⊗ B') ⊗ (S ⊗ T))) =
      𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫ A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫
        (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ ((g₆ ▷ Q' ⊗≫ E ◁ g₅) ⊗ₘ (t₃ ▷ T' ⊗≫ T ◁ t₅)) ⊗≫
        (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
  simp only [dressed, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ (g₆ ▷ (T ⊗ T) ≫ (E ⊗ V) ◁ t₃) ▷ (T' ⊗ Q') ⊗≫
        E ◁ v' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ (E ⊗ T) ◁ m₅ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ (A ⊗ B) ◁ t₃ ▷ (T' ⊗ Q') ⊗≫
        g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ E ◁ v' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫
        (E ⊗ T) ◁ (𝟙 (V ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫ m₅ ⊗≫ 𝟙 (T' ⊗ (B' ⊗ (S ⊗ T)))) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ ((A ⊗ B) ◁ t₃ ≫ g₆ ▷ (T ⊗ T)) ▷ (T' ⊗ Q') ⊗≫
        E ◁ v' ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ (E ⊗ (T ⊗ (V ⊗ T))) ◁ kq' ⊗≫ (E ⊗ (T ⊗ V)) ◁ q₀ ▷ T' ⊗≫
        (E ⊗ (T ⊗ (V ⊗ Q'))) ◁ t₅ ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks' ▷ T ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (E ⊗ V) ◁ t₃ ▷ (T' ⊗ Q') ⊗≫ E ◁ (v' ▷ (T ⊗ (T' ⊗ Q')) ≫ (T ⊗ V) ◁ (T ◁ kq' ⊗≫
            q₀ ▷ T')) ⊗≫ (E ⊗ (T ⊗ (V ⊗ Q'))) ◁ t₅ ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (T ⊗ B')) ◁ ks' ▷ T ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (E ⊗ V) ◁ (t₃ ▷ (T' ⊗ Q') ≫ (T ⊗ T) ◁ kq') ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₀ ▷ T' ⊗≫
        E ◁ v' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (E ⊗ (T ⊗ (V ⊗ Q'))) ◁ t₅ ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (T ⊗ B')) ◁ ks' ▷ T ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq' ⊗≫ (E ⊗ V) ◁ (𝟙 (T ⊗ (T ⊗ Q')) ⊗≫ t₃ ▷ Q' ⊗≫ T ◁ q₀ ⊗≫
          𝟙 (T ⊗ (Q' ⊗ T))) ▷ T' ⊗≫ E ◁ v' ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (E ⊗ (T ⊗ (V ⊗ Q'))) ◁ t₅ ⊗≫
        (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks' ▷ T ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq' ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₁ ▷ T' ⊗≫ (E ⊗ V) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        (E ⊗ (V ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (E ⊗ V) ◁ q' ▷ (T ⊗ T') ⊗≫ E ◁ (v' ▷ (Q' ⊗ (T ⊗ T')) ≫
          (T ⊗ V) ◁ (Q' ◁ t₅)) ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks' ▷ T ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq' ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₁ ▷ T' ⊗≫ (E ⊗ V) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        (E ⊗ (V ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (E ⊗ V) ◁ (q' ▷ (T ⊗ T') ≫ (T ⊗ Q') ◁ t₅) ⊗≫
        E ◁ v' ▷ (Q' ⊗ (T' ⊗ T)) ⊗≫ (E ⊗ T) ◁ g₅ ▷ (T' ⊗ T) ⊗≫ (E ⊗ (T ⊗ B')) ◁ ks' ▷ T ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq' ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₁ ▷ T' ⊗≫ (E ⊗ V) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        (E ⊗ (V ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (E ⊗ (V ⊗ (Q' ⊗ T))) ◁ t₅ ⊗≫ E ◁ (𝟙 (V ⊗ (Q' ⊗ T)) ⊗≫
          V ◁ q' ⊗≫ v' ▷ Q' ⊗≫ T ◁ g₅ ⊗≫ 𝟙 (T ⊗ (B' ⊗ S))) ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (T ⊗ B')) ◁ ks' ▷ T ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ g₆ ▷ (T ⊗ (T ⊗ (T' ⊗ Q'))) ⊗≫
        (E ⊗ (V ⊗ (T ⊗ T))) ◁ kq' ⊗≫ (E ⊗ (V ⊗ T)) ◁ q₁ ▷ T' ⊗≫ (E ⊗ V) ◁ q₀ ▷ (T ⊗ T') ⊗≫
        (E ⊗ (V ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (E ⊗ (V ⊗ (Q' ⊗ T))) ◁ t₅ ⊗≫ E ◁ g₅ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ E ◁ (b' ▷ (S ⊗ T') ≫ (T ⊗ B') ◁ ks') ▷ T ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [h₃]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ e ▷ (T ⊗ (T' ⊗ Q')) ⊗≫ (g₆ ▷ ((T ⊗ T) ⊗ (T' ⊗ Q')) ≫
          (E ⊗ V) ◁ ((T ⊗ T) ◁ kq' ⊗≫ T ◁ q₁ ▷ T' ⊗≫ q₀ ▷ (T ⊗ T') ⊗≫ Q' ◁ t₃ ▷ T' ⊗≫
            (Q' ⊗ T) ◁ t₅)) ⊗≫ E ◁ g₅ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (e ▷ (T ⊗ (T' ⊗ Q')) ≫ (B ⊗ T) ◁ (T ◁ kq' ⊗≫ q₁ ▷ T')) ⊗≫
        (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ (A ⊗ (B ⊗ Q')) ◁ t₃ ▷ T' ⊗≫ (A ⊗ (B ⊗ (Q' ⊗ T))) ◁ t₅ ⊗≫
        g₆ ▷ (Q' ⊗ (T ⊗ (T' ⊗ T))) ⊗≫ E ◁ g₅ ▷ (T ⊗ (T' ⊗ T)) ⊗≫ (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫
        (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫ (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ (((A ⊗ B) ⊗ Q') ◁ (t₃ ▷ T' ⊗≫
            T ◁ t₅) ≫ (g₆ ▷ Q') ▷ (T ⊗ (T' ⊗ T))) ⊗≫ E ◁ g₅ ▷ (T ⊗ (T' ⊗ T)) ⊗≫
        (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ (T ⊗ (B ⊗ T))) ◁ kq' ⊗≫ (A ⊗ (T ⊗ B)) ◁ q₁ ▷ T' ⊗≫
        A ◁ e ▷ (Q' ⊗ (T ⊗ T')) ⊗≫ (A ⊗ B) ◁ q₀ ▷ (T ⊗ T') ⊗≫ g₆ ▷ (Q' ⊗ (T ⊗ (T ⊗ T'))) ⊗≫
        E ◁ ((V ⊗ Q') ◁ (t₃ ▷ T' ⊗≫ T ◁ t₅) ≫ g₅ ▷ (T ⊗ (T' ⊗ T))) ⊗≫
        (E ⊗ B') ◁ s' ▷ (T' ⊗ T) ⊗≫ (E ⊗ (B' ⊗ T)) ◁ ks' ▷ T ⊗≫ E ◁ b' ▷ (T' ⊗ (S ⊗ T)) ⊗≫
        (E ⊗ T) ◁ kb' ▷ (S ⊗ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end FurtherTheorems.GeneralisedOrbifolds
