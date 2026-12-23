/-
Strands beside three lines that meet in the pattern `{1, 4}`, upside down.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.OneFour

/-!
# Strands beside three lines in the pattern `{1, 4}`, upside down

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.dressed_three_opposite`, `dressed_two_opposite`: the two sides
  of the pattern with the signs changed.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B E F G Q S T V W Z : C}

set_option maxHeartbeats 1000000 in
/-- **Three dressed coupons**, upside down. -/
theorem dressed_three_opposite {z : T ⊗ Z ⟶ Z ⊗ T} {v v' : T ⊗ V ⟶ V ⊗ T} {w : W ⊗ T ⟶ T ⊗ W}
    {s : T ⊗ S ⟶ S ⊗ T} {q₀ q₁ : Q ⊗ T ⟶ T ⊗ Q} {f : F ⊗ T ⟶ T ⊗ F} {t₀ t₁ : T ⊗ T ⟶ T ⊗ T}
    {g₁ : E ⊗ Z ⟶ G ⊗ W} {g₂ : W ⊗ V ⟶ S ⊗ Q} {g₃ : G ⊗ S ⟶ A ⊗ F}
    (hstar : w ▷ V ⊗≫ T ◁ g₂ ⊗≫ s ▷ Q = 𝟙 _ ⊗≫ W ◁ v ⊗≫ g₂ ▷ T ⊗≫ S ◁ q₀ ⊗≫ 𝟙 _)
    (h₁ : 𝟙 (Q ⊗ (T ⊗ T)) ⊗≫ q₀ ▷ T ⊗≫ T ◁ q₁ ⊗≫ t₀ ▷ Q = Q ◁ t₀ ⊗≫ q₁ ▷ T ⊗≫ T ◁ q₀ ⊗≫ 𝟙 _)
    (h₂ : t₁ ▷ V ⊗≫ T ◁ v ⊗≫ v ▷ T ⊗≫ 𝟙 (V ⊗ (T ⊗ T)) = 𝟙 _ ⊗≫ T ◁ v' ⊗≫ v ▷ T ⊗≫ V ◁ t₁) :
    dressed z g₁ t₁ w ▷ (V ⊗ T) ⊗≫ (G ⊗ T) ◁ dressed v g₂ t₀ q₁ ⊗≫ dressed s g₃ t₀ f ▷ (Q ⊗ T) =
      𝟙 _ ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ (E ⊗ (Z ⊗ T)) ◁ v' ▷ T ⊗≫ (E ⊗ Z) ◁ v ▷ (T ⊗ T) ⊗≫ ((g₁ ▷ V ⊗≫
            G ◁ g₂ ⊗≫ g₃ ▷ Q) ⊗ₘ (t₁ ▷ T ⊗≫ T ◁ t₀ ⊗≫ t₀ ▷ T)) ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
  simp only [dressed, tensorHom_def']
  let m₁ : T ⊗ (V ⊗ T) ⟶ V ⊗ (T ⊗ T) := 𝟙 _ ⊗≫ v ▷ T ⊗≫ V ◁ t₀
  let m₂ : Q ⊗ (T ⊗ T) ⟶ (T ⊗ T) ⊗ Q := 𝟙 _ ⊗≫ q₁ ▷ T ⊗≫ T ◁ q₀ ⊗≫ 𝟙 _
  let m₃ : (T ⊗ T) ⊗ V ⟶ V ⊗ (T ⊗ T) := 𝟙 _ ⊗≫ T ◁ v ⊗≫ v ▷ T ⊗≫ 𝟙 _
  let m₄ : V ⊗ (T ⊗ (T ⊗ T)) ⟶ V ⊗ (T ⊗ (T ⊗ T)) := V ◁ (𝟙 _ ⊗≫ T ◁ t₀ ⊗≫ t₀ ▷ T ⊗≫ 𝟙 _)
  have h₂' : t₁ ▷ V ⊗≫ m₃ = 𝟙 _ ⊗≫ T ◁ v' ⊗≫ v ▷ T ⊗≫ V ◁ t₁ :=
    Eq.trans (by simp only [m₃]; monoidal) h₂
  calc
    _ = 𝟙 _ ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ (E ⊗ Z) ◁ t₁ ▷ (V ⊗ T) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (V ⊗ T))) ⊗≫
        G ◁ (w ▷ (T ⊗ (V ⊗ T)) ≫ (T ⊗ W) ◁ m₁) ⊗≫ (G ⊗ T) ◁ (g₂ ▷ (T ⊗ T)) ⊗≫ G ◁ ((T ⊗ S) ◁ q₁ ≫
          s ▷ (T ⊗ Q)) ▷ T ⊗≫ (G ⊗ S) ◁ t₀ ▷ (Q ⊗ T) ⊗≫ g₃ ▷ (T ⊗ (T ⊗ (Q ⊗ T))) ⊗≫
        A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by simp only [m₁]; monoidal
    _ = 𝟙 _ ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ (E ⊗ Z) ◁ t₁ ▷ (V ⊗ T) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (V ⊗ T))) ⊗≫
        (G ⊗ (W ⊗ T)) ◁ m₁ ⊗≫ G ◁ (w ▷ V ⊗≫ T ◁ g₂ ⊗≫ s ▷ Q) ▷ (T ⊗ T) ⊗≫ (G ⊗ S) ◁ (T ◁ q₁ ⊗≫
          t₀ ▷ Q) ▷ T ⊗≫ g₃ ▷ (T ⊗ (T ⊗ (Q ⊗ T))) ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange s q₁, ← whisker_exchange w m₁]; monoidal
    _ = 𝟙 _ ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ (E ⊗ Z) ◁ t₁ ▷ (V ⊗ T) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (V ⊗ T))) ⊗≫
        (G ⊗ (W ⊗ T)) ◁ v ▷ T ⊗≫ (G ⊗ W) ◁ ((T ⊗ V) ◁ t₀ ≫ v ▷ (T ⊗ T)) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫
        (G ⊗ S) ◁ (𝟙 (Q ⊗ (T ⊗ T)) ⊗≫ q₀ ▷ T ⊗≫ T ◁ q₁ ⊗≫ t₀ ▷ Q) ▷ T ⊗≫ g₃ ▷ (T ⊗ (T ⊗ (Q ⊗ T))) ⊗≫
        A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [hstar]; simp only [m₁]; monoidal
    _ = 𝟙 _ ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ (E ⊗ Z) ◁ t₁ ▷ (V ⊗ T) ⊗≫ (g₁ ▷ ((T ⊗ T) ⊗ V) ≫
          (G ⊗ W) ◁ m₃) ▷ T ⊗≫ (G ⊗ (W ⊗ (V ⊗ T))) ◁ t₀ ⊗≫ G ◁ (g₂ ▷ ((T ⊗ T) ⊗ T) ≫
          (S ⊗ Q) ◁ (t₀ ▷ T)) ⊗≫ ((G ⊗ S) ◁ m₂ ≫ g₃ ▷ ((T ⊗ T) ⊗ Q)) ▷ T ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫
        𝟙 _ := by
      rw [h₁, whisker_exchange v t₀]; simp only [m₂, m₃]; monoidal
    _ = 𝟙 _ ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ (E ⊗ Z) ◁ (t₁ ▷ V ⊗≫ m₃) ▷ T ⊗≫ (g₁ ▷ (V ⊗ (T ⊗ (T ⊗ T))) ≫
          (G ⊗ W) ◁ m₄) ⊗≫ G ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫ g₃ ▷ (Q ⊗ (T ⊗ (T ⊗ T))) ⊗≫ (A ⊗ F) ◁ m₂ ▷ T ⊗≫
        A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange g₃ m₂, ← whisker_exchange g₂ (t₀ ▷ T), ← whisker_exchange g₁ m₃]
      simp only [m₄]; monoidal
    _ = _ := by
      rw [← whisker_exchange g₁ m₄, h₂']
      simp only [m₄, m₂]
      monoidal

variable [BraidedCategory C]

/-- The braiding of two products. -/
theorem braiding_pair (X Y T S : C) :
    (β_ (Y ⊗ S) (X ⊗ T)).hom = 𝟙 _ ⊗≫ Y ◁ (β_ S X).hom ▷ T ⊗≫ (Y ⊗ X) ◁ (β_ S T).hom ⊗≫
      (β_ Y X).hom ▷ (T ⊗ S) ⊗≫ X ◁ (β_ Y T).hom ▷ S ⊗≫ 𝟙 _ := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
  monoidal

set_option maxHeartbeats 1000000 in
/-- **A braiding and two dressed coupons**, upside down. -/
theorem dressed_two_opposite {z : T ⊗ Z ⟶ Z ⊗ T} {v : T ⊗ V ⟶ V ⊗ T} {b : B ⊗ T ⟶ T ⊗ B}
    {q₀ q₁ : Q ⊗ T ⟶ T ⊗ Q} {f : F ⊗ T ⟶ T ⊗ F} {t₀ t₁ : T ⊗ T ⟶ T ⊗ T} {g₁ : E ⊗ V ⟶ A ⊗ B}
    {g₂ : B ⊗ Z ⟶ F ⊗ Q} {c : Z ⊗ V ⟶ V ⊗ Z}
    (hstar : b ▷ Z ⊗≫ T ◁ g₂ ⊗≫ 𝟙 (T ⊗ (F ⊗ Q)) = 𝟙 _ ⊗≫ B ◁ z ⊗≫ g₂ ▷ T ⊗≫ F ◁ q₁ ⊗≫ f ▷ Q ⊗≫ 𝟙 _)
    (h₃ : t₀ ▷ Z ⊗≫ T ◁ z ⊗≫ z ▷ T ⊗≫ 𝟙 (Z ⊗ (T ⊗ T)) = 𝟙 _ ⊗≫ T ◁ (β_ Z T).inv ⊗≫ z ▷ T ⊗≫ Z ◁ t₀)
    (hc : 𝟙 (T ⊗ (Z ⊗ V)) ⊗≫ z ▷ V ⊗≫ Z ◁ v ⊗≫ c ▷ T = T ◁ (β_ Z V).hom ⊗≫ v ▷ Z ⊗≫ V ◁ z ⊗≫ 𝟙 _) :
    (E ⊗ T) ◁ (β_ (Z ⊗ T) (V ⊗ T)).hom ⊗≫ dressed v g₁ t₀ b ▷ (Z ⊗ T) ⊗≫
        (A ⊗ T) ◁ dressed z g₂ t₁ q₀ =
      𝟙 _ ⊗≫ E ◁ z ▷ (T ⊗ (V ⊗ T)) ⊗≫ (E ⊗ (Z ⊗ T)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ Z) ◁ v ▷ (T ⊗ T) ⊗≫
        ((E ◁ c ⊗≫ g₁ ▷ Z ⊗≫ A ◁ g₂) ⊗ₘ (T ◁ (β_ T T).hom ⊗≫ t₀ ▷ T ⊗≫ T ◁ t₁)) ⊗≫
        (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
  simp only [dressed, tensorHom_def', braiding_pair]
  let m₁ : T ⊗ (Z ⊗ T) ⟶ Z ⊗ (T ⊗ T) := 𝟙 _ ⊗≫ z ▷ T ⊗≫ Z ◁ t₁
  let m₂ : (T ⊗ T) ⊗ Z ⟶ Z ⊗ (T ⊗ T) := 𝟙 _ ⊗≫ T ◁ z ⊗≫ z ▷ T ⊗≫ 𝟙 _
  let m₃ : T ⊗ (T ⊗ T) ⟶ T ⊗ (T ⊗ T) := 𝟙 _ ⊗≫ t₀ ▷ T ⊗≫ T ◁ t₁
  let m₄ : T ⊗ (Z ⊗ V) ⟶ (Z ⊗ V) ⊗ T := 𝟙 _ ⊗≫ z ▷ V ⊗≫ Z ◁ v ⊗≫ 𝟙 _
  have h₃' : t₀ ▷ Z ⊗≫ m₂ = 𝟙 _ ⊗≫ T ◁ (β_ Z T).inv ⊗≫ z ▷ T ⊗≫ Z ◁ t₀ :=
    Eq.trans (by simp only [m₂]; monoidal) h₃
  calc
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).hom ⊗≫
        (E ⊗ T) ◁ (β_ Z V).hom ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).hom ▷ T ⊗≫
        E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫ (E ⊗ V) ◁ t₀ ▷ (Z ⊗ T) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (Z ⊗ T))) ⊗≫
        A ◁ (b ▷ (T ⊗ (Z ⊗ T)) ≫ (T ⊗ B) ◁ m₁) ⊗≫ (A ⊗ T) ◁ g₂ ▷ (T ⊗ T) ⊗≫
        (A ⊗ (T ⊗ F)) ◁ q₀ ▷ T ⊗≫ 𝟙 _ := by simp only [m₁]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).hom ⊗≫
        (E ⊗ T) ◁ (β_ Z V).hom ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).hom ▷ T ⊗≫
        E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫ (E ⊗ V) ◁ t₀ ▷ (Z ⊗ T) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (Z ⊗ T))) ⊗≫
        (A ⊗ (B ⊗ T)) ◁ m₁ ⊗≫ A ◁ (b ▷ Z ⊗≫ T ◁ g₂ ⊗≫ 𝟙 (T ⊗ (F ⊗ Q))) ▷ (T ⊗ T) ⊗≫
        (A ⊗ (T ⊗ F)) ◁ q₀ ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange b m₁]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).hom ⊗≫
        (E ⊗ T) ◁ (β_ Z V).hom ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).hom ▷ T ⊗≫
        E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫ (E ⊗ V) ◁ t₀ ▷ (Z ⊗ T) ⊗≫ g₁ ▷ (T ⊗ (T ⊗ (Z ⊗ T))) ⊗≫
        (A ⊗ (B ⊗ T)) ◁ z ▷ T ⊗≫ (A ⊗ B) ◁ ((T ⊗ Z) ◁ t₁ ≫ z ▷ (T ⊗ T)) ⊗≫ A ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫
        (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫ A ◁ (f ▷ (Q ⊗ T) ≫ (T ⊗ F) ◁ q₀) ▷ T ⊗≫ 𝟙 _ := by
      rw [hstar]; simp only [m₁]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).hom ⊗≫
        (E ⊗ T) ◁ (β_ Z V).hom ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).hom ▷ T ⊗≫
        E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫ (E ⊗ V) ◁ t₀ ▷ (Z ⊗ T) ⊗≫ (g₁ ▷ ((T ⊗ T) ⊗ Z) ≫
          (A ⊗ B) ◁ m₂) ▷ T ⊗≫ (A ⊗ (B ⊗ (Z ⊗ T))) ◁ t₁ ⊗≫ A ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫
        (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange f q₀, whisker_exchange z t₁]; simp only [m₂]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).hom ⊗≫
        (E ⊗ T) ◁ (β_ Z V).hom ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).hom ▷ T ⊗≫
        E ◁ v ▷ (T ⊗ (Z ⊗ T)) ⊗≫ (E ⊗ V) ◁ (t₀ ▷ Z ⊗≫ m₂) ▷ T ⊗≫ (g₁ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ≫
          (A ⊗ B) ◁ (Z ◁ T ◁ t₁)) ⊗≫ A ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange g₁ m₂]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).hom ⊗≫
        (E ⊗ T) ◁ (β_ Z V).hom ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ V)) ◁ (β_ Z T).hom ▷ T ⊗≫ E ◁ (v ▷ (T ⊗ Z) ≫
          (V ⊗ T) ◁ (β_ Z T).inv) ▷ T ⊗≫ (E ⊗ V) ◁ z ▷ (T ⊗ T) ⊗≫ (E ⊗ (V ⊗ Z)) ◁ t₀ ▷ T ⊗≫
        (E ⊗ (V ⊗ (Z ⊗ T))) ◁ t₁ ⊗≫ g₁ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫ A ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫
        (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange g₁ (Z ◁ T ◁ t₁), h₃']; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).hom ⊗≫
        (E ⊗ T) ◁ (β_ Z V).hom ▷ (T ⊗ T) ⊗≫ (E ⊗ (T ⊗ V)) ◁ ((β_ Z T).hom ≫ (β_ Z T).inv) ▷ T ⊗≫
        E ◁ v ▷ (Z ⊗ (T ⊗ T)) ⊗≫ (E ⊗ V) ◁ z ▷ (T ⊗ T) ⊗≫ (E ⊗ (V ⊗ Z)) ◁ t₀ ▷ T ⊗≫
        (E ⊗ (V ⊗ (Z ⊗ T))) ◁ t₁ ⊗≫ g₁ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫ A ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫
        (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange v (β_ Z T).inv]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ (E ⊗ (T ⊗ (Z ⊗ V))) ◁ (β_ T T).hom ⊗≫
        E ◁ (T ◁ (β_ Z V).hom ⊗≫ v ▷ Z ⊗≫ V ◁ z ⊗≫ 𝟙 ((V ⊗ Z) ⊗ T)) ▷ (T ⊗ T) ⊗≫
        (E ⊗ (V ⊗ Z)) ◁ t₀ ▷ T ⊗≫ (E ⊗ (V ⊗ (Z ⊗ T))) ◁ t₁ ⊗≫ g₁ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫
        A ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫
        A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (T ⊗ Z)) ◁ (β_ T V).hom ▷ T ⊗≫ E ◁ ((T ⊗ (Z ⊗ V)) ◁ (β_ T T).hom ≫
          m₄ ▷ (T ⊗ T)) ⊗≫ E ◁ (c ▷ (T ⊗ (T ⊗ T)) ≫ (V ⊗ Z) ◁ m₃) ⊗≫ g₁ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫
        A ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫ (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫
        A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [← hc]; simp only [m₃, m₄]; monoidal
    _ = 𝟙 _ ⊗≫ E ◁ ((T ⊗ Z) ◁ (β_ T V).hom ≫ z ▷ (V ⊗ T)) ▷ T ⊗≫ (E ⊗ Z) ◁ v ▷ (T ⊗ T) ⊗≫
        (E ⊗ (Z ⊗ V)) ◁ (T ◁ (β_ T T).hom ⊗≫ t₀ ▷ T ⊗≫ T ◁ t₁) ⊗≫ E ◁ c ▷ (T ⊗ (T ⊗ T)) ⊗≫
        g₁ ▷ (Z ⊗ (T ⊗ (T ⊗ T))) ⊗≫ A ◁ g₂ ▷ (T ⊗ (T ⊗ T)) ⊗≫ (A ⊗ F) ◁ q₁ ▷ (T ⊗ T) ⊗≫
        (A ⊗ (F ⊗ T)) ◁ q₀ ▷ T ⊗≫ A ◁ f ▷ (T ⊗ (Q ⊗ T)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange c m₃, whisker_exchange m₄]
      simp only [m₃, m₄]
      monoidal
    _ = _ := by
      rw [whisker_exchange z]
      monoidal

end FurtherTheorems.GeneralisedOrbifolds
