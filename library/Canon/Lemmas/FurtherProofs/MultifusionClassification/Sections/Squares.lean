import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cast

/-!
# Products of squares of 2-morphisms

In a linear Gray category the product of two squares of 1-morphisms that commute up to 2-morphisms
is again such a square, and products respect pasting.  The same holds for triangles.

## Main definitions

* `boxSquare`, `boxSquareIso`: products of squares;
* `boxTriangle`, `boxTriangleIso`: products of triangles.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {ι : Type} (G : GrayBox.{w, u} k ι) {i j l : ι}

section

variable {x x' x'' : G.hom i j} {y y' y'' : G.hom j l} (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'')
  (g' : y' ⟶ y'')

/-- The element of the inverse comparison of products with composition. -/
def boxInv : Cells (G.hom i l) := cell (G.comp f g f' g').inv

theorem boxComp_boxInv : boxComp G f g f' g' * boxInv G f g f' g' = 1 := by
  rw [boxComp, boxInv, ← cell_comp, Iso.hom_inv_id, cell_id]

theorem boxInv_boxComp : boxInv G f g f' g' * boxComp G f g f' g' = 1 := by
  rw [boxComp, boxInv, ← cell_comp, Iso.inv_hom_id, cell_id]

theorem map_boxInv_mul {M : Type*} [Monoid M] (φ : Cells (G.hom i l) →* M) (x : M) :
    φ (boxInv G f g f' g') * (φ (boxComp G f g f' g') * x) = x := by
  rw [← mul_assoc, ← map_mul, boxInv_boxComp, map_one, one_mul]

end

/-- The product of two squares of 2-morphisms. -/
def boxSquare {x x' x₁ x₁' : G.hom i j} {y y' y₁ y₁' : G.hom j l} {f : x ⟶ x'} {f₁ : x₁ ⟶ x₁'}
    {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁} {t' : y' ⟶ y₁'}
    (α : f ≫ t ⟶ s ≫ f₁) (β : g ≫ t' ⟶ s' ≫ g₁) : Cells (G.hom i l) :=
  boxComp G f g t t' * (cell (G.map α β) * boxInv G s s' f₁ g₁)

/-- The product of two squares as an isomorphism. -/
def boxSquareIso {x x' x₁ x₁' : G.hom i j} {y y' y₁ y₁' : G.hom j l} {f : x ⟶ x'} {f₁ : x₁ ⟶ x₁'}
    {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁} {t' : y' ⟶ y₁'}
    (α : f ≫ t ≅ s ≫ f₁) (β : g ≫ t' ≅ s' ≫ g₁) :
    G.box f g ≫ G.box t t' ≅ G.box s s' ≫ G.box f₁ g₁ :=
  G.comp f g t t' ≪≫ G.mapIso α β ≪≫ (G.comp s s' f₁ g₁).symm

theorem cell_boxSquareIso {x x' x₁ x₁' : G.hom i j} {y y' y₁ y₁' : G.hom j l} {f : x ⟶ x'}
    {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁}
    {t' : y' ⟶ y₁'} (α : f ≫ t ≅ s ≫ f₁) (β : g ≫ t' ≅ s' ≫ g₁) :
    cell (boxSquareIso G α β).hom = boxSquare G α.hom β.hom := by
  rw [boxSquareIso, Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp]
  rfl

/-- The product of two squares does not depend on the names of the ends. -/
theorem boxSquare_congr {x x' x₁ x₁' a a' a₁ a₁' : G.hom i j} {y y' y₁ y₁' b b' b₁ b₁' : G.hom j l}
    {f : x ⟶ x'} {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'} {g₁ : y₁ ⟶ y₁'}
    {s' : y ⟶ y₁} {t' : y' ⟶ y₁'} {p : a ⟶ a'} {p₁ : a₁ ⟶ a₁'} {m : a ⟶ a₁} {n : a' ⟶ a₁'}
    {q : b ⟶ b'} {q₁ : b₁ ⟶ b₁'} {m' : b ⟶ b₁} {n' : b' ⟶ b₁'} {α : f ≫ t ⟶ s ≫ f₁}
    {β : g ≫ t' ⟶ s' ≫ g₁} {α' : p ≫ n ⟶ m ≫ p₁} {β' : q ≫ n' ⟶ m' ≫ q₁}
    (hf : arr f = arr p) (hg : arr g = arr q) (ht : arr t = arr n) (ht' : arr t' = arr n')
    (hs : arr s = arr m) (hs' : arr s' = arr m') (hf₁ : arr f₁ = arr p₁) (hg₁ : arr g₁ = arr q₁)
    (hα : cell α = cell α') (hβ : cell β = cell β') : boxSquare G α β = boxSquare G α' β' := by
  obtain ⟨rfl, rfl, hf, -⟩ := cell_eq_iff.1 hf
  obtain ⟨rfl, rfl, hg, -⟩ := cell_eq_iff.1 hg
  obtain ⟨rfl, rfl, hf₁, -⟩ := cell_eq_iff.1 hf₁
  obtain ⟨rfl, rfl, hg₁, -⟩ := cell_eq_iff.1 hg₁
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hf₁
  obtain rfl := eq_of_heq hg₁
  obtain rfl := GrayCategories.dom_eq hs
  obtain rfl := GrayCategories.dom_eq hs'
  obtain rfl := GrayCategories.dom_eq ht
  obtain rfl := GrayCategories.dom_eq ht'
  rw [cell_injective hα, cell_injective hβ]

variable {a₀ a₁ a₂ b₀ b₁ b₂ : G.hom i j} {f₀ : a₀ ⟶ b₀} {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} {s₁ : a₀ ⟶ a₁}
  {s₂ : a₁ ⟶ a₂} {s : a₀ ⟶ a₂} {t₁ : b₀ ⟶ b₁} {t₂ : b₁ ⟶ b₂} {t : b₀ ⟶ b₂}
  {c₀ c₁ c₂ d₀ d₁ d₂ : G.hom j l} {g₀ : c₀ ⟶ d₀} {g₁ : c₁ ⟶ d₁} {g₂ : c₂ ⟶ d₂} {s₁' : c₀ ⟶ c₁}
  {s₂' : c₁ ⟶ c₂} {s' : c₀ ⟶ c₂} {t₁' : d₀ ⟶ d₁} {t₂' : d₁ ⟶ d₂} {t' : d₀ ⟶ d₂}

/-- Products respect the pasting of squares in one direction. -/
theorem boxSquare_comp (α₁ : f₀ ≫ t₁ ⟶ s₁ ≫ f₁) (α₂ : f₁ ≫ t₂ ⟶ s₂ ≫ f₂) (α : f₀ ≫ t ⟶ s ≫ f₂)
    (σ : s₁ ≫ s₂ ⟶ s) (τ : t₁ ≫ t₂ ⟶ t) (h : left f₀ (cell τ) * cell α =
      right t₂ (cell α₁) * left s₁ (cell α₂) * right f₂ (cell σ))
    (β₁ : g₀ ≫ t₁' ⟶ s₁' ≫ g₁) (β₂ : g₁ ≫ t₂' ⟶ s₂' ≫ g₂) (β : g₀ ≫ t' ⟶ s' ≫ g₂)
    (σ' : s₁' ≫ s₂' ⟶ s') (τ' : t₁' ≫ t₂' ⟶ t') (h' : left g₀ (cell τ') * cell β =
      right t₂' (cell β₁) * left s₁' (cell β₂) * right g₂ (cell σ')) :
    left (G.box f₀ g₀) (boxComp G t₁ t₁' t₂ t₂' * cell (G.map τ τ')) * boxSquare G α β =
      right (G.box t₂ t₂') (boxSquare G α₁ β₁) * left (G.box s₁ s₁') (boxSquare G α₂ β₂) *
        right (G.box f₂ g₂) (boxComp G s₁ s₁' s₂ s₂' * cell (G.map σ σ')) := by
  refine mul_right_cancel_of (boxComp_boxInv G s s' f₂ g₂) ?_
  simp only [boxSquare, map_mul, mul_assoc, boxInv_boxComp, mul_one]
  rw [boxComp_right, mul_mul_eq (boxComp_assoc G s₁ s₁' s₂ s₂' f₂ g₂), map_boxInv_mul,
    mul_mul_eq (boxComp_left G s₁ s₁' _ _ α₂ β₂),
    mul_mul_eq (boxComp_assoc G s₁ s₁' f₁ g₁ t₂ t₂').symm, map_boxInv_mul, mul_mul_eq
    (boxComp_right G _ _ t₂ t₂' α₁ β₁),
    mul_mul_eq (boxComp_assoc G f₀ g₀ t₁ t₁' t₂ t₂'), mul_mul_eq (boxComp_left G f₀ g₀ _ _ τ τ')]
  congr 2
  rw [cell_map_mul_mul, cell_map_mul]
  · rw [← left_cell, ← left_cell, ← left_cell, ← left_cell, ← right_cell, ← right_cell,
      ← right_cell, ← right_cell, h, h']
    congr 2
    exact boxRight_arr _ (by simp only [arr_comp, GrayCategories.horiz_assoc])
  all_goals simp only [arr_comp, GrayCategories.horiz_assoc]

/-- Products of squares are natural. -/
theorem boxSquare_natural {x x' x₁ x₁' : G.hom i j} {y y' y₁ y₁' : G.hom j l} {f p : x ⟶ x'}
    {f₁ p₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g q : y ⟶ y'} {g₁ q₁ : y₁ ⟶ y₁'} {s' : y ⟶ y₁}
    {t' : y' ⟶ y₁'} (α : f ≫ t ⟶ s ≫ f₁) (β : g ≫ t' ⟶ s' ≫ g₁) (α' : p ≫ t ⟶ s ≫ p₁)
    (β' : q ≫ t' ⟶ s' ≫ q₁) (θ : f ⟶ p) (θ₁ : f₁ ⟶ p₁) (η : g ⟶ q) (η₁ : g₁ ⟶ q₁)
    (h : θ ▷ t ≫ α' = α ≫ s ◁ θ₁) (h' : η ▷ t' ≫ β' = β ≫ s' ◁ η₁) :
    right (G.box t t') (cell (G.map θ η)) * boxSquare G α' β' =
      boxSquare G α β * left (G.box s s') (cell (G.map θ₁ η₁)) := by
  refine mul_right_cancel_of (boxComp_boxInv G s s' p₁ q₁) ?_
  simp only [boxSquare, mul_assoc, boxInv_boxComp, mul_one]
  rw [mul_mul_eq (boxComp_right G f g t t' θ η), boxComp_left, ← mul_assoc (boxInv G s s' f₁ g₁),
    boxInv_boxComp, one_mul, ← cell_comp, ← cell_comp, ← G.map_comp, ← G.map_comp, h, h']

/-- Products respect the pasting of squares in the other direction. -/
theorem boxSquare_paste {x₀ x₁ x₂ y₀ y₁ y₂ : G.hom i j} {z₀ z₁ z₂ w₀ w₁ w₂ : G.hom j l}
    {f : x₀ ⟶ x₁} {f' : x₁ ⟶ x₂} {p : y₀ ⟶ y₁} {p' : y₁ ⟶ y₂} {s : x₀ ⟶ y₀} {t : x₁ ⟶ y₁}
    {r : x₂ ⟶ y₂} {g : z₀ ⟶ z₁} {g' : z₁ ⟶ z₂} {q : w₀ ⟶ w₁} {q' : w₁ ⟶ w₂} {s' : z₀ ⟶ w₀}
    {t' : z₁ ⟶ w₁} {r' : z₂ ⟶ w₂} (α : f ≫ t ⟶ s ≫ p) (α' : f' ≫ r ⟶ t ≫ p')
    (γ : (f ≫ f') ≫ r ⟶ s ≫ p ≫ p') (h : cell γ = left f (cell α') * right p' (cell α))
    (β : g ≫ t' ⟶ s' ≫ q) (β' : g' ≫ r' ⟶ t' ≫ q') (δ : (g ≫ g') ≫ r' ⟶ s' ≫ q ≫ q')
    (h' : cell δ = left g (cell β') * right q' (cell β)) :
    right (G.box r r') (boxComp G f g f' g') * boxSquare G γ δ =
      left (G.box f g) (boxSquare G α' β') * right (G.box p' q') (boxSquare G α β) *
        left (G.box s s') (boxComp G p q p' q') := by
  refine mul_right_cancel_of (boxComp_boxInv G s s' (p ≫ p') (q ≫ q')) ?_
  simp only [boxSquare, map_mul, mul_assoc, boxInv_boxComp, mul_one]
  rw [← boxComp_assoc G s s' p q p' q', map_boxInv_mul, boxComp_right,
    mul_mul_eq (boxComp_assoc G f g t t' p' q'), map_boxInv_mul,
    mul_mul_eq (boxComp_left G f g _ _ α' β'), mul_mul_eq (boxComp_assoc G f g f' g' r r')]
  congr 2
  rw [cell_map_mul, cell_map G γ δ, h, h', left_cell, left_cell, right_cell, right_cell]
  · congr 2
    · exact boxRight_arr _ (by simp only [arr_comp, GrayCategories.horiz_assoc])
    · exact boxLeft_arr _ (by simp only [arr_comp, GrayCategories.horiz_assoc])
  all_goals simp only [arr_comp, GrayCategories.horiz_assoc]

section Triangle

variable {x₀ x₁ x₂ : G.hom i j} {y₀ y₁ y₂ : G.hom j l} {s₁ : x₀ ⟶ x₁} {s₂ : x₁ ⟶ x₂} {s : x₀ ⟶ x₂}
  {t₁ : y₀ ⟶ y₁} {t₂ : y₁ ⟶ y₂} {t : y₀ ⟶ y₂}

/-- The product of two triangles of 2-morphisms. -/
def boxTriangle (σ : s₁ ≫ s₂ ⟶ s) (τ : t₁ ≫ t₂ ⟶ t) : Cells (G.hom i l) :=
  boxComp G s₁ t₁ s₂ t₂ * cell (G.map σ τ)

/-- The product of two triangles as an isomorphism. -/
def boxTriangleIso (σ : s₁ ≫ s₂ ≅ s) (τ : t₁ ≫ t₂ ≅ t) : G.box s₁ t₁ ≫ G.box s₂ t₂ ≅ G.box s t :=
  G.comp s₁ t₁ s₂ t₂ ≪≫ G.mapIso σ τ

theorem cell_boxTriangleIso (σ : s₁ ≫ s₂ ≅ s) (τ : t₁ ≫ t₂ ≅ t) :
    cell (boxTriangleIso G σ τ).hom = boxTriangle G σ.hom τ.hom := by
  rw [boxTriangleIso, Iso.trans_hom, cell_comp]
  rfl

/-- The product of two triangles does not depend on the names of the ends. -/
theorem boxTriangle_congr {a₀ a₁ a₂ : G.hom i j} {b₀ b₁ b₂ : G.hom j l} {m₁ : a₀ ⟶ a₁}
    {m₂ : a₁ ⟶ a₂} {m : a₀ ⟶ a₂} {n₁ : b₀ ⟶ b₁} {n₂ : b₁ ⟶ b₂} {n : b₀ ⟶ b₂} {σ : s₁ ≫ s₂ ⟶ s}
    {τ : t₁ ≫ t₂ ⟶ t}
    {σ' : m₁ ≫ m₂ ⟶ m} {τ' : n₁ ≫ n₂ ⟶ n} (h₁ : arr s₁ = arr m₁) (h₂ : arr s₂ = arr m₂)
    (h : arr s = arr m) (e₁ : arr t₁ = arr n₁) (e₂ : arr t₂ = arr n₂) (e : arr t = arr n)
    (hσ : cell σ = cell σ') (hτ : cell τ = cell τ') : boxTriangle G σ τ = boxTriangle G σ' τ' := by
  obtain ⟨rfl, rfl, h₁, -⟩ := cell_eq_iff.1 h₁
  obtain ⟨-, rfl, h₂, -⟩ := cell_eq_iff.1 h₂
  obtain ⟨rfl, rfl, e₁, -⟩ := cell_eq_iff.1 e₁
  obtain ⟨-, rfl, e₂, -⟩ := cell_eq_iff.1 e₂
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq e₁
  obtain rfl := eq_of_heq e₂
  obtain rfl := GrayCategories.dom_eq h
  obtain rfl := GrayCategories.dom_eq e
  rw [cell_injective hσ, cell_injective hτ]

end Triangle

section Tensor

variable {m : ι}

/-- Products of three triangles are associative. -/
theorem boxTriangle_assoc {x₀ x₁ x₂ : G.hom i j} {y₀ y₁ y₂ : G.hom j l} {z₀ z₁ z₂ : G.hom l m}
    {s₁ : x₀ ⟶ x₁} {s₂ : x₁ ⟶ x₂} {s : x₀ ⟶ x₂} {t₁ : y₀ ⟶ y₁} {t₂ : y₁ ⟶ y₂} {t : y₀ ⟶ y₂}
    {r₁ : z₀ ⟶ z₁} {r₂ : z₁ ⟶ z₂} {r : z₀ ⟶ z₂} (σ : s₁ ≫ s₂ ≅ s) (τ : t₁ ≫ t₂ ≅ t)
    (ρ : r₁ ≫ r₂ ≅ r) : boxTriangle G (boxTriangleIso G σ τ).hom ρ.hom =
      boxTriangle G σ.hom (boxTriangleIso G τ ρ).hom := by
  have h₁ : cell (G.map (boxTriangleIso G σ τ).hom ρ.hom) =
      boxRight G (r₁ ≫ r₂) (boxComp G s₁ t₁ s₂ t₂) * cell (G.map (G.map σ.hom τ.hom) ρ.hom) := by
    rw [boxComp, boxRight_cell, ← cell_comp, ← G.map_comp, Category.id_comp]
    rfl
  have h₂ : cell (G.map σ.hom (boxTriangleIso G τ ρ).hom) =
      boxLeft G (s₁ ≫ s₂) (boxComp G t₁ r₁ t₂ r₂) * cell (G.map σ.hom (G.map τ.hom ρ.hom)) := by
    rw [boxComp, boxLeft_cell, ← cell_comp, ← G.map_comp, Category.id_comp]
    rfl
  rw [boxTriangle, boxTriangle, h₁, h₂, ← mul_assoc, ← mul_assoc, boxComp_tensor,
    cell_of_cell (G.map_assoc _ _ _)]

/-- The inverse comparison is compatible with products of three factors. -/
theorem boxInv_tensor {x x' x'' : G.hom i j} {y y' y'' : G.hom j l} {z z' z'' : G.hom l m}
    (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (h' : z' ⟶ z'') :
    boxRight G (h ≫ h') (boxInv G f g f' g') * boxInv G (G.box f g) h (G.box f' g') h' =
      boxLeft G (f ≫ f') (boxInv G g h g' h') * boxInv G f (G.box g h) f' (G.box g' h') := by
  have h₁ : boxRight G (h ≫ h') (boxInv G f g f' g') * boxInv G (G.box f g) h (G.box f' g') h' *
      (boxComp G (G.box f g) h (G.box f' g') h' * boxRight G (h ≫ h') (boxComp G f g f' g')) =
        1 := by
    rw [mul_assoc, ← mul_assoc (boxInv G _ _ _ _), boxInv_boxComp, one_mul, ← map_mul,
      boxInv_boxComp, map_one]
  have h₂ : boxComp G f (G.box g h) f' (G.box g' h') * boxLeft G (f ≫ f') (boxComp G g h g' h') *
      (boxLeft G (f ≫ f') (boxInv G g h g' h') * boxInv G f (G.box g h) f' (G.box g' h')) = 1 := by
    rw [mul_assoc, ← mul_assoc (boxLeft G _ _), ← map_mul, boxComp_boxInv, map_one, one_mul,
      boxComp_boxInv]
  rw [boxComp_tensor] at h₁
  exact left_inv_eq_right_inv h₁ h₂

/-- Products of three squares are associative. -/
theorem boxSquare_assoc {x x' x₁ x₁' : G.hom i j} {y y' y₁ y₁' : G.hom j l}
    {z z' z₁ z₁' : G.hom l m} {f : x ⟶ x'} {f₁ : x₁ ⟶ x₁'} {s : x ⟶ x₁} {t : x' ⟶ x₁'} {g : y ⟶ y'}
    {g₁ : y₁ ⟶ y₁'}
    {s' : y ⟶ y₁} {t' : y' ⟶ y₁'} {h : z ⟶ z'} {h₁ : z₁ ⟶ z₁'} {s'' : z ⟶ z₁} {t'' : z' ⟶ z₁'}
    (α : f ≫ t ≅ s ≫ f₁) (β : g ≫ t' ≅ s' ≫ g₁) (γ : h ≫ t'' ≅ s'' ≫ h₁) :
    boxSquare G (boxSquareIso G α β).hom γ.hom = boxSquare G α.hom (boxSquareIso G β γ).hom := by
  have e₁ : cell (G.map (boxSquareIso G α β).hom γ.hom) =
      boxRight G (h ≫ t'') (boxComp G f g t t') * (cell (G.map (G.map α.hom β.hom) γ.hom) *
        boxRight G (s'' ≫ h₁) (boxInv G s s' f₁ g₁)) := by
    rw [boxComp, boxInv, boxRight_cell, boxRight_cell, ← cell_comp, ← cell_comp, ← G.map_comp,
      ← G.map_comp, Category.id_comp, Category.comp_id]
    rfl
  have e₂ : cell (G.map α.hom (boxSquareIso G β γ).hom) =
      boxLeft G (f ≫ t) (boxComp G g h t' t'') * (cell (G.map α.hom (G.map β.hom γ.hom)) *
        boxLeft G (s ≫ f₁) (boxInv G s' s'' g₁ h₁)) := by
    rw [boxComp, boxInv, boxLeft_cell, boxLeft_cell, ← cell_comp, ← cell_comp, ← G.map_comp,
      ← G.map_comp, Category.id_comp, Category.comp_id]
    rfl
  rw [boxSquare, boxSquare, e₁, e₂, mul_assoc, mul_assoc, mul_assoc, mul_assoc, boxInv_tensor,
    ← mul_assoc, ← mul_assoc, boxComp_tensor, cell_of_cell (G.map_assoc _ _ _)]
  simp only [mul_assoc]

end Tensor

end FurtherProofs.CoherentSections
