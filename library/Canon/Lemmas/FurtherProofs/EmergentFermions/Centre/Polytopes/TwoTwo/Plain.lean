/-
The pasting equation of the shuffle of two objects past two.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.TwoTwo.Middle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Polytopes.TwoTwo.Sides

/-!
# The shuffle of two past two, over plain cells

* `FurtherProofs.EmergentFermions.TwoTwo.core_twoTwo`: the equation between the two pastings of
  the shuffle polytope of two objects past two holds in every bicategory, if one of its cells is
  pasted from the others in the way in which the monoidality cell of a composite half-braiding is.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions.TwoTwo

variable {Q : Type u} [Bicategory.{w, v} Q]

/-- A factor that two cells share may be replaced by an isomorphic one. -/
theorem core_replace {s₀ o₁ o₅ q₀ p₅ t₁ t₂ r₂ r₆ e₉ e₅ s₈ k₁ k₂ : Q} {p' : s₀ ⟶ o₁} {FL : o₁ ⟶ o₅}
    {m : o₅ ⟶ q₀} {FR : q₀ ⟶ p₅} {s' : p₅ ⟶ s₈} {q : o₁ ⟶ t₁} {u : t₁ ⟶ r₆} {u' : r₆ ⟶ t₁}
    {f₁ : s₀ ⟶ r₂} {f₂ : r₂ ⟶ r₆} {k : r₆ ⟶ k₁} {c : k₁ ⟶ k₂} {h : k₂ ⟶ e₉} {n : e₉ ⟶ t₂}
    {n' : t₂ ⟶ e₉} {m₂ : t₂ ⟶ p₅} {t₄ : e₉ ⟶ e₅} {t : e₅ ⟶ s₈} {F : t₁ ⟶ t₂}
    (i : F ≅ u ≫ k ≫ c ≫ h ≫ n) (R : FL ≫ m ≫ FR ⟶ q ≫ F ≫ m₂)
    (lm : p' ≫ q ⟶ f₁ ≫ f₂ ≫ u') (rm : m₂ ≫ s' ⟶ n' ≫ t₄ ≫ t)
    (H : u' ≫ F ≫ n' ⟶ k ≫ c ≫ h) {R' : FL ≫ m ≫ FR ⟶ q ≫ (u ≫ k ≫ c ≫ h ≫ n) ≫ m₂}
    {H' : u' ≫ (u ≫ k ≫ c ≫ h ≫ n) ≫ n' ⟶ k ≫ c ≫ h} (hR : R ≫ q ◁ i.hom ▷ m₂ = R')
    (hH : u' ◁ i.inv ▷ n' ≫ H = H') :
    𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ (p' ◁ R) ▷ s' ⊗≫ lm ▷ (F ≫ m₂ ≫ s') ⊗≫
        (f₁ ≫ f₂ ≫ u' ≫ F) ◁ rm ⊗≫ ((f₁ ≫ f₂) ◁ H) ▷ (t₄ ≫ t) ⊗≫
        𝟙 (f₁ ≫ f₂ ≫ k ≫ c ≫ h ≫ t₄ ≫ t) =
      𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ (p' ◁ R') ▷ s' ⊗≫
        lm ▷ ((u ≫ k ≫ c ≫ h ≫ n) ≫ m₂ ≫ s') ⊗≫
        (f₁ ≫ f₂ ≫ u' ≫ u ≫ k ≫ c ≫ h ≫ n) ◁ rm ⊗≫
        ((f₁ ≫ f₂) ◁ H') ▷ (t₄ ≫ t) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ k ≫ c ≫ h ≫ t₄ ≫ t) := by
  subst hR hH
  symm
  calc
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ (p' ◁ R) ▷ s' ⊗≫
        ((p' ≫ q) ◁ (i.hom ▷ (m₂ ≫ s')) ≫ lm ▷ ((u ≫ k ≫ c ≫ h ≫ n) ≫ m₂ ≫ s')) ⊗≫
        (f₁ ≫ f₂ ≫ u' ≫ u ≫ k ≫ c ≫ h ≫ n) ◁ rm ⊗≫ (f₁ ≫ f₂ ≫ u') ◁ i.inv ▷ (n' ≫ t₄ ≫ t) ⊗≫
        ((f₁ ≫ f₂) ◁ H) ▷ (t₄ ≫ t) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ k ≫ c ≫ h ≫ t₄ ≫ t) := by bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ (p' ◁ R) ▷ s' ⊗≫ lm ▷ (F ≫ m₂ ≫ s') ⊗≫
        (f₁ ≫ f₂ ≫ u') ◁ (i.hom ▷ (m₂ ≫ s') ≫ (u ≫ k ≫ c ≫ h ≫ n) ◁ rm) ⊗≫
        (f₁ ≫ f₂ ≫ u') ◁ i.inv ▷ (n' ≫ t₄ ≫ t) ⊗≫
        ((f₁ ≫ f₂) ◁ H) ▷ (t₄ ≫ t) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ k ≫ c ≫ h ≫ t₄ ≫ t) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ (p' ◁ R) ▷ s' ⊗≫ lm ▷ (F ≫ m₂ ≫ s') ⊗≫
        (f₁ ≫ f₂ ≫ u' ≫ F) ◁ rm ⊗≫ (f₁ ≫ f₂ ≫ u') ◁ (i.hom ≫ i.inv) ▷ (n' ≫ t₄ ≫ t) ⊗≫
        ((f₁ ≫ f₂) ◁ H) ▷ (t₄ ≫ t) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ k ≫ c ≫ h ≫ t₄ ≫ t) := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- **The equation between the two pastings.** -/
theorem core_twoTwo {o₁ o₅ q₀ p₅ t₁ r₆ t₂ s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ d₁ d₂ d₃ d₄ d₅ e₁ e₂ e₃ e₄
    e₅ e₆ e₇ e₈ e₉ : Q} {p' : s₀ ⟶ o₁} {p : o₁ ⟶ s₀} {FL : o₁ ⟶ o₅} {m : o₅ ⟶ q₀} {FR : q₀ ⟶ p₅}
    {s : s₈ ⟶ p₅} {s' : p₅ ⟶ s₈} {q : o₁ ⟶ t₁} {u : t₁ ⟶ r₆} {u' : r₆ ⟶ t₁}
    {n : e₉ ⟶ t₂} {n' : t₂ ⟶ e₉} {m₂ : t₂ ⟶ p₅} {l : s₃ ⟶ o₅} {l' : o₅ ⟶ s₃} {r : q₀ ⟶ s₅}
    {r' : s₅ ⟶ q₀}
    {K₁ : s₀ ⟶ s₁} {c₁ : s₁ ⟶ s₂} {H₁ : s₂ ⟶ s₃} {N₁ : s₃ ⟶ s₄} {N₂ : s₄ ⟶ s₅} {k₂ : s₅ ⟶ s₆}
    {c₂ : s₆ ⟶ s₇} {h₂ : s₇ ⟶ s₈}
    {k₃ : s₄ ⟶ d₁} {N₃ : d₁ ⟶ s₆} {N₄ : s₂ ⟶ d₂} {h₃ : d₂ ⟶ s₄} {k₄ : d₂ ⟶ d₃} {h₄ : d₃ ⟶ d₁}
    {N₅ : s₁ ⟶ d₄} {N₆ : d₄ ⟶ d₅} {N₇ : d₅ ⟶ d₂} {k₅ : d₅ ⟶ e₁} {N₈ : e₁ ⟶ d₃}
    {f₁ : s₀ ⟶ e₂} {k₆ : e₂ ⟶ d₄} {N₉ : d₁ ⟶ e₃} {N₁₀ : e₃ ⟶ e₄} {N₁₁ : e₄ ⟶ s₇}
    {h₅ : e₄ ⟶ e₅} {t : e₅ ⟶ s₈} {N₁₂ : d₃ ⟶ e₆} {h₆ : e₆ ⟶ e₃}
    {z' : e₁ ⟶ e₇} {N₁₃ : e₇ ⟶ e₈} {N₁₄ : e₈ ⟶ e₆} {N₁₅ : e₆ ⟶ e₈} {hh : e₈ ⟶ e₉}
    {t₄ : e₉ ⟶ e₅} {f₂ : e₂ ⟶ r₆} {kk : r₆ ⟶ e₇} {z : e₇ ⟶ e₁}
    (EL : FL ⟶ p ≫ K₁ ≫ c₁ ≫ H₁ ≫ l) (ER : FR ⟶ r ≫ k₂ ≫ c₂ ≫ h₂ ≫ s)
    (π₁ : p ≫ f₁ ≫ f₂ ≅ q ≫ u) (π₂ : t₄ ≫ t ≫ s ≅ n ≫ m₂)
    (ep : p' ≫ p ⟶ 𝟙 s₀) (uu : 𝟙 t₁ ⟶ u ≫ u') (eu : u' ≫ u ⟶ 𝟙 r₆) (us : s ≫ s' ⟶ 𝟙 s₈)
    (un : 𝟙 e₉ ≅ n ≫ n') (en : n' ≫ n ≅ 𝟙 t₂)
    (ul : 𝟙 s₃ ≅ l ≫ l') (cl : 𝟙 o₅ ≅ l' ≫ l) (ur : 𝟙 q₀ ⟶ r ≫ r') (er : r' ≫ r ⟶ 𝟙 s₅)
    (hu : uu ▷ u ⊗≫ u ◁ eu = (λ_ u).hom ≫ (ρ_ u).inv)
    (hn : un.hom ▷ n ⊗≫ n ◁ en.hom = (λ_ n).hom ≫ (ρ_ n).inv)
    (hl : ul.hom ▷ l ⊗≫ l ◁ cl.inv = (λ_ l).hom ≫ (ρ_ l).inv)
    (hr : ur ▷ r ⊗≫ r ◁ er = (λ_ r).hom ≫ (ρ_ r).inv)
    (φ : l ≫ m ≫ r ⟶ N₁ ≫ N₂) (β₁ : N₂ ≫ k₂ ⟶ k₃ ≫ N₃) (β₂ : H₁ ≫ N₁ ⟶ N₄ ≫ h₃)
    (β₃ : h₃ ≫ k₃ ⟶ k₄ ≫ h₄) (β₄ : c₁ ≫ N₄ ⟶ N₅ ≫ N₆ ≫ N₇) (β₅ : N₇ ≫ k₄ ⟶ k₅ ≫ N₈)
    (β₆ : K₁ ≫ N₅ ⟶ f₁ ≫ k₆) (β₇ : N₃ ≫ c₂ ⟶ N₉ ≫ N₁₀ ≫ N₁₁) (β₈ : N₁₁ ≫ h₂ ⟶ h₅ ≫ t)
    (β₉ : h₄ ≫ N₉ ⟶ N₁₂ ≫ h₆) (κ : N₈ ≫ N₁₂ ⟶ (z' ≫ N₁₃) ≫ N₁₄)
    (ρh : h₆ ≫ N₁₀ ≫ h₅ ⟶ N₁₅ ≫ hh ≫ t₄) (ch : N₁₄ ≫ N₁₅ ⟶ 𝟙 e₈)
    (ρk : k₆ ≫ N₆ ≫ k₅ ⟶ f₂ ≫ kk ≫ z) (cz : z ≫ z' ⟶ 𝟙 e₇) (M : z ≫ N₈ ≫ N₁₂ ⟶ N₁₃ ≫ N₁₄)
    (hM : M = 𝟙 (z ≫ N₈ ≫ N₁₂) ⊗≫ z ◁ κ ⊗≫ cz ▷ (N₁₃ ≫ N₁₄) ⊗≫ 𝟙 (N₁₃ ≫ N₁₄))
    {J₁ : p' ≫ FL ≫ l' ⟶ K₁ ≫ c₁ ≫ H₁} {J₂ : r' ≫ FR ≫ s' ⟶ k₂ ≫ c₂ ≫ h₂}
    {X₁ : H₁ ≫ l ≫ m ≫ r ≫ k₂ ⟶ N₄ ≫ k₄ ≫ h₄ ≫ N₃}
    {X₂ : K₁ ≫ c₁ ≫ N₄ ≫ k₄ ⟶ f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈}
    {X₃ : h₄ ≫ N₃ ≫ c₂ ≫ h₂ ⟶ N₁₂ ≫ h₆ ≫ N₁₀ ≫ h₅ ≫ t}
    (hX₁ : X₁ = 𝟙 (H₁ ≫ l ≫ m ≫ r ≫ k₂) ⊗≫ H₁ ◁ φ ▷ k₂ ⊗≫ β₂ ▷ (N₂ ≫ k₂) ⊗≫
      (N₄ ≫ h₃) ◁ β₁ ⊗≫ N₄ ◁ β₃ ▷ N₃ ⊗≫ 𝟙 (N₄ ≫ k₄ ≫ h₄ ≫ N₃))
    (hX₂ : X₂ = 𝟙 (K₁ ≫ c₁ ≫ N₄ ≫ k₄) ⊗≫ K₁ ◁ β₄ ▷ k₄ ⊗≫ (K₁ ≫ N₅ ≫ N₆) ◁ β₅ ⊗≫
      β₆ ▷ (N₆ ≫ k₅ ≫ N₈) ⊗≫ 𝟙 (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈))
    (hX₃ : X₃ = 𝟙 (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫ h₄ ◁ β₇ ▷ h₂ ⊗≫ (h₄ ≫ N₉ ≫ N₁₀) ◁ β₈ ⊗≫
      β₉ ▷ (N₁₀ ≫ h₅ ≫ t) ⊗≫ 𝟙 (N₁₂ ≫ h₆ ≫ N₁₀ ≫ h₅ ≫ t))
    (hJ₁ : J₁ = 𝟙 (p' ≫ FL ≫ l') ⊗≫ p' ◁ EL ▷ l' ⊗≫ ep ▷ (K₁ ≫ c₁ ≫ H₁ ≫ l ≫ l') ⊗≫
      (K₁ ≫ c₁ ≫ H₁) ◁ ul.inv ⊗≫ 𝟙 (K₁ ≫ c₁ ≫ H₁))
    (hJ₂ : J₂ = 𝟙 (r' ≫ FR ≫ s') ⊗≫ r' ◁ ER ▷ s' ⊗≫ er ▷ (k₂ ≫ c₂ ≫ h₂ ≫ s ≫ s') ⊗≫
      (k₂ ≫ c₂ ≫ h₂) ◁ us ⊗≫ 𝟙 (k₂ ≫ c₂ ≫ h₂)) :
    𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫
      (p' ◁ (EL ▷ (m ≫ FR) ≫ (p ≫ K₁ ≫ c₁ ≫ H₁ ≫ l) ◁ m ◁ ER ⊗≫
        (p ≫ K₁ ≫ c₁) ◁ X₁ ▷ (c₂ ≫ h₂ ≫ s) ⊗≫
        p ◁ X₂ ▷ (h₄ ≫ N₃ ≫ c₂ ≫ h₂ ≫ s) ⊗≫
        (p ≫ f₁) ◁ ρk ▷ (N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂ ≫ s) ⊗≫
        π₁.hom ▷ (kk ≫ z ≫ N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂ ≫ s) ⊗≫
        (q ≫ u ≫ kk ≫ z ≫ N₈) ◁ X₃ ▷ s ⊗≫
        (q ≫ u ≫ kk) ◁ M ▷ (h₆ ≫ N₁₀ ≫ h₅ ≫ t ≫ s) ⊗≫
        (q ≫ u ≫ kk ≫ N₁₃ ≫ N₁₄) ◁ ρh ▷ (t ≫ s) ⊗≫
        (q ≫ u ≫ kk ≫ N₁₃) ◁ ch ▷ (hh ≫ t₄ ≫ t ≫ s) ⊗≫ (q ≫ u ≫ kk ≫ N₁₃ ≫ hh) ◁ π₂.hom ⊗≫
        𝟙 (q ≫ (u ≫ kk ≫ N₁₃ ≫ hh ≫ n) ≫ m₂))) ▷ s' ⊗≫
      (𝟙 (p' ≫ q) ⊗≫ (p' ≫ q) ◁ uu ⊗≫ (p' ◁ π₁.inv) ▷ u' ⊗≫ ep ▷ (f₁ ≫ f₂ ≫ u') ⊗≫
        𝟙 (f₁ ≫ f₂ ≫ u')) ▷ ((u ≫ kk ≫ N₁₃ ≫ hh ≫ n) ≫ m₂ ≫ s') ⊗≫
      (f₁ ≫ f₂ ≫ u' ≫ u ≫ kk ≫ N₁₃ ≫ hh ≫ n) ◁ (𝟙 (m₂ ≫ s') ⊗≫ en.inv ▷ (m₂ ≫ s') ⊗≫
        (n' ◁ π₂.inv) ▷ s' ⊗≫ (n' ≫ t₄ ≫ t) ◁ us ⊗≫ 𝟙 (n' ≫ t₄ ≫ t)) ⊗≫
      ((f₁ ≫ f₂) ◁ (𝟙 (u' ≫ (u ≫ kk ≫ N₁₃ ≫ hh ≫ n) ≫ n') ⊗≫ eu ▷ (kk ≫ N₁₃ ≫ hh ≫ n ≫ n') ⊗≫
        (kk ≫ N₁₃ ≫ hh) ◁ un.inv ⊗≫ 𝟙 (kk ≫ N₁₃ ≫ hh))) ▷ (t₄ ≫ t) ⊗≫
      𝟙 (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) =
    𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ ((p' ≫ FL) ◁ cl.hom) ▷ (m ≫ FR ≫ s') ⊗≫
      J₁ ▷ (l ≫ m ≫ FR ≫ s') ⊗≫
      ((K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m) ◁ ur) ▷ (FR ≫ s') ⊗≫
      ((K₁ ≫ c₁ ≫ H₁) ◁ φ) ▷ (r' ≫ FR ≫ s') ⊗≫
      (K₁ ≫ c₁ ≫ H₁ ≫ N₁ ≫ N₂) ◁ J₂ ⊗≫
      ((K₁ ≫ c₁ ≫ H₁ ≫ N₁) ◁ β₁) ▷ (c₂ ≫ h₂) ⊗≫
      ((K₁ ≫ c₁) ◁ β₂) ▷ (k₃ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      ((K₁ ≫ c₁ ≫ N₄) ◁ β₃) ▷ (N₃ ≫ c₂ ≫ h₂) ⊗≫ (K₁ ◁ β₄) ▷ (k₄ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      ((K₁ ≫ N₅ ≫ N₆) ◁ β₅) ▷ (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      β₆ ▷ (N₆ ≫ k₅ ≫ N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      ((f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈ ≫ h₄) ◁ β₇) ▷ h₂ ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈ ≫ h₄ ≫ N₉ ≫ N₁₀) ◁ β₈ ⊗≫
      ((f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈) ◁ β₉) ▷ (N₁₀ ≫ h₅ ≫ t) ⊗≫
      ((f₁ ≫ k₆ ≫ N₆ ≫ k₅) ◁ κ) ▷ (h₆ ≫ N₁₀ ≫ h₅ ≫ t) ⊗≫
      ((f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ z' ≫ N₁₃ ≫ N₁₄) ◁ ρh) ▷ t ⊗≫
      ((f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ z' ≫ N₁₃) ◁ ch) ▷ (hh ≫ t₄ ≫ t) ⊗≫
      (f₁ ◁ ρk) ▷ (z' ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) ⊗≫
      ((f₁ ≫ f₂ ≫ kk) ◁ cz) ▷ (N₁₃ ≫ hh ≫ t₄ ≫ t) ⊗≫
      𝟙 (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) := by
  subst hJ₁ hJ₂
  have hC := core_middles φ β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ β₉ κ ρh ch ρk cz M hM
  rw [← hX₁, ← hX₂, ← hX₃] at hC
  have hA := core_sideA (L := K₁ ≫ c₁ ≫ H₁ ≫ l) (m := m) (R := r ≫ k₂ ≫ c₂ ≫ h₂)
    (K := kk ≫ N₁₃ ≫ hh) (W := kk ≫ z ≫ N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) EL
    (ER ⊗≫ 𝟙 ((r ≫ k₂ ≫ c₂ ≫ h₂) ≫ s)) π₁ π₂ ep uu eu us un en hu hn
    (𝟙 _ ⊗≫ (K₁ ≫ c₁) ◁ X₁ ▷ (c₂ ≫ h₂) ⊗≫
      X₂ ▷ (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      f₁ ◁ ρk ▷ (N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫ 𝟙 _)
    (𝟙 _ ⊗≫ (kk ≫ z ≫ N₈) ◁ X₃ ⊗≫
      kk ◁ M ▷ (h₆ ≫ N₁₀ ≫ h₅ ≫ t) ⊗≫ (kk ≫ N₁₃ ≫ N₁₄) ◁ ρh ▷ t ⊗≫
      (kk ≫ N₁₃) ◁ ch ▷ (hh ≫ t₄ ≫ t) ⊗≫ 𝟙 _)
  have hB := core_sideB (L := K₁ ≫ c₁ ≫ H₁) (R := k₂ ≫ c₂ ≫ h₂)
    (EL ⊗≫ 𝟙 (p ≫ (K₁ ≫ c₁ ≫ H₁) ≫ l)) (ER ⊗≫ 𝟙 (r ≫ (k₂ ≫ c₂ ≫ h₂) ≫ s)) ep us ul cl ur er
    hl hr φ (𝟙 _ ⊗≫
      (K₁ ≫ c₁ ≫ H₁ ≫ N₁) ◁ β₁ ▷ (c₂ ≫ h₂) ⊗≫ (K₁ ≫ c₁) ◁ β₂ ▷ (k₃ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      (K₁ ≫ c₁ ≫ N₄) ◁ β₃ ▷ (N₃ ≫ c₂ ≫ h₂) ⊗≫ K₁ ◁ β₄ ▷ (k₄ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      (K₁ ≫ N₅ ≫ N₆) ◁ β₅ ▷ (h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      β₆ ▷ (N₆ ≫ k₅ ≫ N₈ ≫ h₄ ≫ N₃ ≫ c₂ ≫ h₂) ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈ ≫ h₄) ◁ β₇ ▷ h₂ ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈ ≫ h₄ ≫ N₉ ≫ N₁₀) ◁ β₈ ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ N₈) ◁ β₉ ▷ (N₁₀ ≫ h₅ ≫ t) ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅) ◁ κ ▷ (h₆ ≫ N₁₀ ≫ h₅ ≫ t) ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ z' ≫ N₁₃ ≫ N₁₄) ◁ ρh ▷ t ⊗≫
      (f₁ ≫ k₆ ≫ N₆ ≫ k₅ ≫ z' ≫ N₁₃) ◁ ch ▷ (hh ≫ t₄ ≫ t) ⊗≫
      f₁ ◁ ρk ▷ (z' ≫ N₁₃ ≫ hh ≫ t₄ ≫ t) ⊗≫ (f₁ ≫ f₂ ≫ kk) ◁ cz ▷ (N₁₃ ≫ hh ≫ t₄ ≫ t) ⊗≫
      𝟙 (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ hh ≫ t₄ ≫ t))
  let P : p' ≫ FL ≫ m ≫ FR ≫ s' ⟶ K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m ≫ r ≫ k₂ ≫ c₂ ≫ h₂ :=
    𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫
      (p' ≫ p ≫ K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m) ◁ ER ▷ s' ⊗≫
      ep ▷ (K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m ≫ r ≫ k₂ ≫ c₂ ≫ h₂ ≫ s ≫ s') ⊗≫
      (K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m ≫ r ≫ k₂ ≫ c₂ ≫ h₂) ◁ us ⊗≫
      𝟙 (K₁ ≫ c₁ ≫ H₁ ≫ l ≫ m ≫ r ≫ k₂ ≫ c₂ ≫ h₂)
  refine Eq.trans ?_ (((congrArg (fun x => x ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ kk ≫ N₁₃ ≫ hh ≫ t₄ ≫ t)) hA).trans
    (Eq.trans ?_ (congrArg (fun x => P ⊗≫ x) hC))).trans (Eq.trans ?_ (hB.symm.trans ?_)))
  · bicategory
  · dsimp only [P]; bicategory
  · dsimp only [P]; bicategory
  · bicategory

end FurtherProofs.EmergentFermions.TwoTwo
