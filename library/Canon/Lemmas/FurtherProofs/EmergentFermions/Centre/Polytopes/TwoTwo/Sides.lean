/-
Cells of a bicategory in which a mate cancels a 2-cell.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Two sides of a pasting equation

Over plain cells of a bicategory, the two sides of the shuffle polytope of two objects past two are
brought into a normal form: a pair of equivalences tensored with a third object cancels, so that
both hexagonators of a tensor product disappear.

## Main results

* `FurtherProofs.EmergentFermions.TwoTwo.core_sideA`: the side that begins with the monoidality
  cell of a tensor product.
* `FurtherProofs.EmergentFermions.TwoTwo.core_sideB`: the side that begins with the images of two
  composite half-braidings.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions.TwoTwo

variable {Q : Type u} [Bicategory.{w, v} Q]

/-- A 2-cell is cancelled by its mate along two equivalences on the left. -/
theorem core_leftMate_cancel {o₀ o₁ t₁ r₄ r₆ : Q} {p' : o₀ ⟶ o₁} {p : o₁ ⟶ o₀} {q : o₁ ⟶ t₁}
    {u : t₁ ⟶ r₆} {u' : r₆ ⟶ t₁} {f₁ : o₀ ⟶ r₄} {f₂ : r₄ ⟶ r₆} (π₁ : p ≫ f₁ ≫ f₂ ≅ q ≫ u)
    (ep : p' ≫ p ⟶ 𝟙 o₀) (uu : 𝟙 t₁ ⟶ u ≫ u') (eu : u' ≫ u ⟶ 𝟙 r₆)
    (hu : uu ▷ u ⊗≫ u ◁ eu = (λ_ u).hom ≫ (ρ_ u).inv) :
    𝟙 (p' ≫ p ≫ f₁ ≫ f₂) ⊗≫ p' ◁ π₁.hom ⊗≫ (𝟙 (p' ≫ q) ⊗≫ (p' ≫ q) ◁ uu ⊗≫
      (p' ◁ π₁.inv) ▷ u' ⊗≫ ep ▷ (f₁ ≫ f₂ ≫ u') ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ u')) ▷ u ⊗≫ (f₁ ≫ f₂) ◁ eu ⊗≫
        𝟙 (f₁ ≫ f₂) =
    𝟙 _ ⊗≫ ep ▷ (f₁ ≫ f₂) ⊗≫ 𝟙 (f₁ ≫ f₂) := by
  calc
    _ = 𝟙 _ ⊗≫ p' ◁ π₁.hom ⊗≫ (p' ≫ q) ◁ uu ▷ u ⊗≫ (p' ◁ π₁.inv) ▷ (u' ≫ u) ⊗≫
        (ep ▷ (f₁ ≫ f₂ ≫ u' ≫ u) ≫ 𝟙 o₀ ◁ (𝟙 _ ⊗≫ (f₁ ≫ f₂) ◁ eu ⊗≫ 𝟙 (f₁ ≫ f₂))) ⊗≫
          𝟙 (f₁ ≫ f₂) := by bicategory
    _ = 𝟙 _ ⊗≫ p' ◁ π₁.hom ⊗≫ (p' ≫ q) ◁ uu ▷ u ⊗≫ p' ◁ (π₁.inv ▷ (u' ≫ u) ≫
        (p ≫ f₁ ≫ f₂) ◁ eu) ⊗≫ ep ▷ (f₁ ≫ f₂) ⊗≫ 𝟙 (f₁ ≫ f₂) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ p' ◁ π₁.hom ⊗≫ (p' ≫ q) ◁ (uu ▷ u ⊗≫ u ◁ eu) ⊗≫ p' ◁ π₁.inv ⊗≫
        ep ▷ (f₁ ≫ f₂) ⊗≫ 𝟙 (f₁ ≫ f₂) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ p' ◁ (π₁.hom ≫ π₁.inv) ⊗≫ ep ▷ (f₁ ≫ f₂) ⊗≫ 𝟙 (f₁ ≫ f₂) := by
      rw [hu]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The triangle identity of an equivalence, for the inverse cells. -/
theorem core_triangle_inv {o p : Q} {n : o ⟶ p} {n' : p ⟶ o} (un : 𝟙 o ≅ n ≫ n')
    (en : n' ≫ n ≅ 𝟙 p) (h : un.hom ▷ n ⊗≫ n ◁ en.hom = (λ_ n).hom ≫ (ρ_ n).inv) :
    𝟙 n ⊗≫ n ◁ en.inv ⊗≫ un.inv ▷ n ⊗≫ 𝟙 n = 𝟙 n := by
  calc
    _ = 𝟙 n ⊗≫ n ◁ en.inv ⊗≫ un.inv ▷ n ⊗≫ ((λ_ n).hom ≫ (ρ_ n).inv) ⊗≫ 𝟙 n := by bicategory
    _ = 𝟙 n ⊗≫ n ◁ en.inv ⊗≫ (un.inv ≫ un.hom) ▷ n ⊗≫ n ◁ en.hom ⊗≫ 𝟙 n := by
      rw [← h]; bicategory
    _ = 𝟙 n ⊗≫ n ◁ (en.inv ≫ en.hom) ⊗≫ 𝟙 n := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A 2-cell is cancelled by its mate along two equivalences on the right. -/
theorem core_rightMate_cancel {s₆ s₃ p₄ p₅ t₂ : Q} {t₄ : s₆ ⟶ s₃} {t : s₃ ⟶ p₄} {s : p₄ ⟶ p₅}
    {s' : p₅ ⟶ p₄} {n : s₆ ⟶ t₂} {n' : t₂ ⟶ s₆} {m : t₂ ⟶ p₅} (π₂ : t₄ ≫ t ≫ s ≅ n ≫ m)
    (us : s ≫ s' ⟶ 𝟙 p₄) (un : 𝟙 s₆ ≅ n ≫ n') (en : n' ≫ n ≅ 𝟙 t₂)
    (h : un.hom ▷ n ⊗≫ n ◁ en.hom = (λ_ n).hom ≫ (ρ_ n).inv) :
    𝟙 (t₄ ≫ t ≫ s ≫ s') ⊗≫ π₂.hom ▷ s' ⊗≫ n ◁ (𝟙 (m ≫ s') ⊗≫ en.inv ▷ (m ≫ s') ⊗≫
        (n' ◁ π₂.inv) ▷ s' ⊗≫ (n' ≫ t₄ ≫ t) ◁ us ⊗≫ 𝟙 (n' ≫ t₄ ≫ t)) ⊗≫
        un.inv ▷ (t₄ ≫ t) ⊗≫ 𝟙 (t₄ ≫ t) =
      𝟙 _ ⊗≫ (t₄ ≫ t) ◁ us ⊗≫ 𝟙 (t₄ ≫ t) := by
  calc
    _ = 𝟙 _ ⊗≫ π₂.hom ▷ s' ⊗≫ n ◁ en.inv ▷ (m ≫ s') ⊗≫
        ((n ≫ n') ◁ (𝟙 (n ≫ m ≫ s') ⊗≫ π₂.inv ▷ s' ⊗≫ (t₄ ≫ t) ◁ us ⊗≫ 𝟙 (t₄ ≫ t)) ≫
          un.inv ▷ (t₄ ≫ t)) ⊗≫ 𝟙 (t₄ ≫ t) := by bicategory
    _ = 𝟙 _ ⊗≫ π₂.hom ▷ s' ⊗≫ (𝟙 n ⊗≫ n ◁ en.inv ⊗≫ un.inv ▷ n ⊗≫ 𝟙 n) ▷ (m ≫ s') ⊗≫
        π₂.inv ▷ s' ⊗≫ (t₄ ≫ t) ◁ us ⊗≫ 𝟙 (t₄ ≫ t) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (π₂.hom ≫ π₂.inv) ▷ s' ⊗≫ (t₄ ≫ t) ◁ us ⊗≫ 𝟙 (t₄ ≫ t) := by
      rw [core_triangle_inv un en h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The first side: the mates of `π₁` and `π₂` cancel the cells that they are taken from. -/
theorem core_sideA {o₀ o₁ o₅ q₀ p₄ p₅ t₁ r₄ r₆ s₃ s₆ t₂ : Q} {p' : o₀ ⟶ o₁} {p : o₁ ⟶ o₀}
    {FL : o₁ ⟶ o₅} {L : o₀ ⟶ o₅} {m : o₅ ⟶ q₀} {FR : q₀ ⟶ p₅} {R : q₀ ⟶ p₄} {s : p₄ ⟶ p₅}
    {s' : p₅ ⟶ p₄} {q : o₁ ⟶ t₁} {u : t₁ ⟶ r₆} {u' : r₆ ⟶ t₁} {f₁ : o₀ ⟶ r₄} {f₂ : r₄ ⟶ r₆}
    {W : r₆ ⟶ p₄} {K : r₆ ⟶ s₆} {t₄ : s₆ ⟶ s₃} {t : s₃ ⟶ p₄} {n : s₆ ⟶ t₂} {n' : t₂ ⟶ s₆}
    {m₂ : t₂ ⟶ p₅} (EL : FL ⟶ p ≫ L) (ER : FR ⟶ R ≫ s)
    (π₁ : p ≫ f₁ ≫ f₂ ≅ q ≫ u) (π₂ : t₄ ≫ t ≫ s ≅ n ≫ m₂)
    (ep : p' ≫ p ⟶ 𝟙 o₀) (uu : 𝟙 t₁ ⟶ u ≫ u') (eu : u' ≫ u ⟶ 𝟙 r₆) (us : s ≫ s' ⟶ 𝟙 p₄)
    (un : 𝟙 s₆ ≅ n ≫ n') (en : n' ≫ n ≅ 𝟙 t₂)
    (hu : uu ▷ u ⊗≫ u ◁ eu = (λ_ u).hom ≫ (ρ_ u).inv)
    (hn : un.hom ▷ n ⊗≫ n ◁ en.hom = (λ_ n).hom ≫ (ρ_ n).inv)
    (G₁ : L ≫ m ≫ R ⟶ f₁ ≫ f₂ ≫ W) (G₂ : W ⟶ K ≫ t₄ ≫ t) :
    𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ (p' ◁ (𝟙 (FL ≫ m ≫ FR) ⊗≫ EL ▷ (m ≫ FR) ⊗≫
        (p ≫ L ≫ m) ◁ ER ⊗≫ p ◁ G₁ ▷ s ⊗≫ π₁.hom ▷ (W ≫ s) ⊗≫ (q ≫ u) ◁ G₂ ▷ s ⊗≫
          (q ≫ u ≫ K) ◁ π₂.hom ⊗≫ 𝟙 (q ≫ (u ≫ K ≫ n) ≫ m₂))) ▷ s' ⊗≫
      (𝟙 (p' ≫ q) ⊗≫ (p' ≫ q) ◁ uu ⊗≫ (p' ◁ π₁.inv) ▷ u' ⊗≫ ep ▷ (f₁ ≫ f₂ ≫ u') ⊗≫
        𝟙 (f₁ ≫ f₂ ≫ u')) ▷ ((u ≫ K ≫ n) ≫ m₂ ≫ s') ⊗≫
      (f₁ ≫ f₂ ≫ u' ≫ u ≫ K ≫ n) ◁ (𝟙 (m₂ ≫ s') ⊗≫ en.inv ▷ (m₂ ≫ s') ⊗≫
        (n' ◁ π₂.inv) ▷ s' ⊗≫ (n' ≫ t₄ ≫ t) ◁ us ⊗≫ 𝟙 (n' ≫ t₄ ≫ t)) ⊗≫
      (f₁ ≫ f₂) ◁ (𝟙 (u' ≫ (u ≫ K ≫ n) ≫ n') ⊗≫ eu ▷ (K ≫ n ≫ n') ⊗≫ K ◁ un.inv ⊗≫ 𝟙 K) ▷
        (t₄ ≫ t) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ K ≫ t₄ ≫ t) =
    𝟙 _ ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫ (p' ≫ p ≫ L ≫ m) ◁ ER ▷ s' ⊗≫
      ep ▷ (L ≫ m ≫ R ≫ s ≫ s') ⊗≫ (L ≫ m ≫ R) ◁ us ⊗≫ G₁ ⊗≫ (f₁ ≫ f₂) ◁ G₂ ⊗≫
        𝟙 (f₁ ≫ f₂ ≫ K ≫ t₄ ≫ t) := by
  have h₁ := core_leftMate_cancel π₁ ep uu eu hu
  have h₂ := core_rightMate_cancel π₂ us un en hn
  generalize hl : (𝟙 (p' ≫ q) ⊗≫ (p' ≫ q) ◁ uu ⊗≫ (p' ◁ π₁.inv) ▷ u' ⊗≫ ep ▷ (f₁ ≫ f₂ ≫ u') ⊗≫
        𝟙 (f₁ ≫ f₂ ≫ u')) = lm at *
  generalize hr : (𝟙 (m₂ ≫ s') ⊗≫ en.inv ▷ (m₂ ≫ s') ⊗≫
        (n' ◁ π₂.inv) ▷ s' ⊗≫ (n' ≫ t₄ ≫ t) ◁ us ⊗≫ 𝟙 (n' ≫ t₄ ≫ t)) = rm at *
  calc
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫ (p' ≫ p ≫ L ≫ m) ◁ ER ▷ s' ⊗≫
        (p' ≫ p) ◁ G₁ ▷ (s ≫ s') ⊗≫ p' ◁ π₁.hom ▷ (W ≫ s ≫ s') ⊗≫
        ((p' ≫ q) ◁ (𝟙 (u ≫ W ≫ s ≫ s') ⊗≫ u ◁ G₂ ▷ (s ≫ s') ⊗≫ (u ≫ K) ◁ π₂.hom ▷ s' ⊗≫
          𝟙 (u ≫ K ≫ n ≫ m₂ ≫ s')) ≫ lm ▷ (u ≫ K ≫ n ≫ m₂ ≫ s')) ⊗≫
        (f₁ ≫ f₂) ◁ ((u' ≫ u) ◁ (𝟙 (K ≫ n ≫ m₂ ≫ s') ⊗≫ (K ≫ n) ◁ rm ⊗≫
          𝟙 (K ≫ n ≫ n' ≫ t₄ ≫ t)) ≫ eu ▷ (K ≫ n ≫ n' ≫ t₄ ≫ t)) ⊗≫
          (f₁ ≫ f₂ ≫ K) ◁ un.inv ▷ (t₄ ≫ t) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ K ≫ t₄ ≫ t) := by bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫ (p' ≫ p ≫ L ≫ m) ◁ ER ▷ s' ⊗≫
        (p' ≫ p) ◁ G₁ ▷ (s ≫ s') ⊗≫ p' ◁ π₁.hom ▷ (W ≫ s ≫ s') ⊗≫ lm ▷ (u ≫ W ≫ s ≫ s') ⊗≫
        (f₁ ≫ f₂) ◁ ((u' ≫ u) ◁ (𝟙 (W ≫ s ≫ s') ⊗≫ G₂ ▷ (s ≫ s') ⊗≫ K ◁ π₂.hom ▷ s' ⊗≫
          𝟙 (K ≫ n ≫ m₂ ≫ s')) ≫ eu ▷ (K ≫ n ≫ m₂ ≫ s')) ⊗≫
        (f₁ ≫ f₂ ≫ K ≫ n) ◁ rm ⊗≫
          (f₁ ≫ f₂ ≫ K) ◁ un.inv ▷ (t₄ ≫ t) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ K ≫ t₄ ≫ t) := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫ (p' ≫ p ≫ L ≫ m) ◁ ER ▷ s' ⊗≫
        (p' ≫ p) ◁ G₁ ▷ (s ≫ s') ⊗≫ (𝟙 (p' ≫ p ≫ f₁ ≫ f₂) ⊗≫ p' ◁ π₁.hom ⊗≫ lm ▷ u ⊗≫
          (f₁ ≫ f₂) ◁ eu ⊗≫ 𝟙 (f₁ ≫ f₂)) ▷ (W ≫ s ≫ s') ⊗≫
        (f₁ ≫ f₂) ◁ G₂ ▷ (s ≫ s') ⊗≫ (f₁ ≫ f₂ ≫ K) ◁ (𝟙 (t₄ ≫ t ≫ s ≫ s') ⊗≫ π₂.hom ▷ s' ⊗≫
          n ◁ rm ⊗≫ un.inv ▷ (t₄ ≫ t) ⊗≫ 𝟙 (t₄ ≫ t)) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ K ≫ t₄ ≫ t) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫ (p' ≫ p ≫ L ≫ m) ◁ ER ▷ s' ⊗≫
        ((p' ≫ p) ◁ (𝟙 (L ≫ m ≫ R ≫ s ≫ s') ⊗≫ G₁ ▷ (s ≫ s') ⊗≫
          𝟙 (f₁ ≫ f₂ ≫ W ≫ s ≫ s')) ≫ ep ▷ (f₁ ≫ f₂ ≫ W ≫ s ≫ s')) ⊗≫
        (f₁ ≫ f₂) ◁ (G₂ ▷ (s ≫ s') ≫ (K ≫ t₄ ≫ t) ◁ us) ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ K ≫ t₄ ≫ t) := by
      rw [h₁, h₂]; bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫ (p' ≫ p ≫ L ≫ m) ◁ ER ▷ s' ⊗≫
        ep ▷ (L ≫ m ≫ R ≫ s ≫ s') ⊗≫ (G₁ ▷ (s ≫ s') ≫ (f₁ ≫ f₂ ≫ W) ◁ us) ⊗≫
        (f₁ ≫ f₂) ◁ G₂ ⊗≫ 𝟙 (f₁ ≫ f₂ ≫ K ≫ t₄ ≫ t) := by
      rw [whisker_exchange ep, ← whisker_exchange G₂]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The second side: the equivalences inserted between the first cells cancel. -/
theorem core_sideB {o₀ o₁ o₄ o₅ q₀ p₁ p₄ p₅ : Q} {p' : o₀ ⟶ o₁} {p : o₁ ⟶ o₀}
    {FL : o₁ ⟶ o₅} {L : o₀ ⟶ o₄} {l : o₄ ⟶ o₅} {l' : o₅ ⟶ o₄} {m : o₅ ⟶ q₀} {FR : q₀ ⟶ p₅}
    {r : q₀ ⟶ p₁} {r' : p₁ ⟶ q₀} {R : p₁ ⟶ p₄} {s : p₄ ⟶ p₅} {s' : p₅ ⟶ p₄} {N : o₄ ⟶ p₁}
    (EL : FL ⟶ p ≫ L ≫ l) (ER : FR ⟶ r ≫ R ≫ s) (ep : p' ≫ p ⟶ 𝟙 o₀) (us : s ≫ s' ⟶ 𝟙 p₄)
    (ul : 𝟙 o₄ ≅ l ≫ l') (cl : 𝟙 o₅ ≅ l' ≫ l) (ur : 𝟙 q₀ ⟶ r ≫ r') (er : r' ≫ r ⟶ 𝟙 p₁)
    (hl : ul.hom ▷ l ⊗≫ l ◁ cl.inv = (λ_ l).hom ≫ (ρ_ l).inv)
    (hr : ur ▷ r ⊗≫ r ◁ er = (λ_ r).hom ≫ (ρ_ r).inv) (φ : l ≫ m ≫ r ⟶ N)
    {t : o₀ ⟶ p₄} (G : L ≫ N ≫ R ⟶ t) :
    𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ ((p' ≫ FL) ◁ cl.hom) ▷ (m ≫ FR ≫ s') ⊗≫
        (𝟙 (p' ≫ FL ≫ l') ⊗≫ p' ◁ EL ▷ l' ⊗≫ ep ▷ (L ≫ l ≫ l') ⊗≫ L ◁ ul.inv ⊗≫ 𝟙 L) ▷
          (l ≫ m ≫ FR ≫ s') ⊗≫
        ((L ≫ l ≫ m) ◁ ur) ▷ (FR ≫ s') ⊗≫ (L ◁ φ) ▷ (r' ≫ FR ≫ s') ⊗≫
        (L ≫ N) ◁ (𝟙 (r' ≫ FR ≫ s') ⊗≫ r' ◁ ER ▷ s' ⊗≫ er ▷ (R ≫ s ≫ s') ⊗≫ R ◁ us ⊗≫ 𝟙 R) ⊗≫
        G =
      𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫ (p' ≫ p ≫ L ≫ l ≫ m) ◁ ER ▷ s' ⊗≫
        ep ▷ (L ≫ l ≫ m ≫ r ≫ R ≫ s ≫ s') ⊗≫ (L ≫ l ≫ m ≫ r ≫ R) ◁ us ⊗≫
        L ◁ φ ▷ R ⊗≫ G := by
  have h₁ : 𝟙 l ⊗≫ l ◁ cl.hom ⊗≫ ul.inv ▷ l ⊗≫ 𝟙 l = 𝟙 l := core_triangle_inv ul cl.symm hl
  calc
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ (FL ◁ cl.hom ≫ EL ▷ (l' ≫ l)) ▷ (m ≫ FR ≫ s') ⊗≫
        ep ▷ (L ≫ l ≫ l' ≫ l ≫ m ≫ FR ≫ s') ⊗≫ L ◁ ul.inv ▷ (l ≫ m ≫ FR ≫ s') ⊗≫
        (L ≫ l ≫ m) ◁ ur ▷ (FR ≫ s') ⊗≫ L ◁ (φ ▷ (r' ≫ FR ≫ s') ≫
        N ◁ (𝟙 (r' ≫ FR ≫ s') ⊗≫ r' ◁ ER ▷ s' ⊗≫ er ▷ (R ≫ s ≫ s') ⊗≫ R ◁ us ⊗≫ 𝟙 R)) ⊗≫
        G := by bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫
        ((p' ≫ p) ◁ (𝟙 (L ≫ l) ⊗≫ (L ≫ l) ◁ cl.hom ⊗≫ 𝟙 (L ≫ l ≫ l' ≫ l)) ≫
          ep ▷ (L ≫ l ≫ l' ≫ l)) ▷ (m ≫ FR ≫ s') ⊗≫
        L ◁ ul.inv ▷ (l ≫ m ≫ FR ≫ s') ⊗≫
        (L ≫ l ≫ m) ◁ (ur ▷ FR ≫ (r ≫ r') ◁ ER) ▷ s' ⊗≫
        (L ≫ l ≫ m ≫ r) ◁ er ▷ (R ≫ s ≫ s') ⊗≫ (L ≫ l ≫ m ≫ r ≫ R) ◁ us ⊗≫
        L ◁ φ ▷ R ⊗≫ G := by
      rw [whisker_exchange EL, ← whisker_exchange φ]; bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫
        ep ▷ (L ≫ l ≫ m ≫ FR ≫ s') ⊗≫
        L ◁ (𝟙 l ⊗≫ l ◁ cl.hom ⊗≫ ul.inv ▷ l ⊗≫ 𝟙 l) ▷ (m ≫ FR ≫ s') ⊗≫
        (L ≫ l ≫ m) ◁ ER ▷ s' ⊗≫
        (L ≫ l ≫ m) ◁ (ur ▷ r ⊗≫ r ◁ er) ▷ (R ≫ s ≫ s') ⊗≫
        (L ≫ l ≫ m ≫ r ≫ R) ◁ us ⊗≫ L ◁ φ ▷ R ⊗≫ G := by
      rw [whisker_exchange ep, ← whisker_exchange ur]; bicategory
    _ = 𝟙 (p' ≫ FL ≫ m ≫ FR ≫ s') ⊗≫ p' ◁ EL ▷ (m ≫ FR ≫ s') ⊗≫
        (ep ▷ (L ≫ l ≫ m ≫ FR) ≫ 𝟙 o₀ ◁ (𝟙 (L ≫ l ≫ m ≫ FR) ⊗≫ (L ≫ l ≫ m) ◁ ER ⊗≫
          𝟙 (L ≫ l ≫ m ≫ r ≫ R ≫ s))) ▷ s' ⊗≫
        (L ≫ l ≫ m ≫ r ≫ R) ◁ us ⊗≫ L ◁ φ ▷ R ⊗≫ G := by
      rw [h₁, hr]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end FurtherProofs.EmergentFermions.TwoTwo
