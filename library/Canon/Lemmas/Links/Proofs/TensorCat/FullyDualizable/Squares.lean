import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Commutative squares read through functors

Elementary lemmas on commutative squares in the image of a functor, some of whose sides are
inverted, and on squares that are compatible with the lineators of a functor for an action of a
monoidal category.
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.LaxRightLinear

variable {U V W : Type*} [Category U] [Category V] [Category W]

/-- A functor takes a retraction to a retraction. -/
theorem map_comp_map_eq_id {x y : V} {f : x ⟶ y} {g : y ⟶ x} (h : f ≫ g = 𝟙 x) (H : V ⥤ W) :
    H.map f ≫ H.map g = 𝟙 (H.obj x) := by
  rw [← H.map_comp, h, H.map_id]

/-- The image of an identity may be removed at the end. -/
theorem comp_map_id (F : V ⥤ W) {x : V} {y : W} (f : y ⟶ F.obj x) : f ≫ F.map (𝟙 x) = f := by
  simp

/-- The image of an identity in the first variable may be removed at the end. -/
theorem comp_map_id_app (F : U ⥤ V ⥤ W) {x : U} {y : V} {z : W} (f : z ⟶ (F.obj x).obj y) :
    f ≫ (F.map (𝟙 x)).app y = f := by
  simp

/-- The image of an identity in the first variable may be removed at the beginning. -/
theorem map_id_app_comp (F : U ⥤ V ⥤ W) {x : U} {y : V} {z : W} (f : (F.obj x).obj y ⟶ z) :
    (F.map (𝟙 x)).app y ≫ f = f := by
  simp

section Equation

variable {p q r s t : W}

/-- A composite of retractions is a retraction. -/
theorem comp_comp_comp_eq_id {f : p ⟶ q} {f' : q ⟶ p} {g : q ⟶ r} {g' : r ⟶ q}
    (hf : f ≫ f' = 𝟙 p) (hg : g ≫ g' = 𝟙 q) : (f ≫ g) ≫ g' ≫ f' = 𝟙 p := by
  rw [Category.assoc, reassoc_of% hg, hf]

/-- Moving a factor with a one-sided inverse to the other side of an equation. -/
theorem comp_eq_comp_of_comp_comp_eq {f : p ⟶ q} {e : q ⟶ r} {δ : r ⟶ s} {μ : s ⟶ r}
    {g : p ⟶ t} {g' : t ⟶ s} (hδ : δ ≫ μ = 𝟙 r) (h : f ≫ e ≫ δ = g ≫ g') :
    f ≫ e = g ≫ g' ≫ μ := by
  rw [← reassoc_of% h, hδ, Category.comp_id]

/-- Inverting the factors on both sides of an equation. -/
theorem comp_comp_eq_comp_of_inv {f : p ⟶ q} {f' : q ⟶ p} {g : q ⟶ r} {g' : r ⟶ q}
    {e' : r ⟶ s} {e : p ⟶ t} {δ : s ⟶ t} {μ : t ⟶ s} (hf : f ≫ f' = 𝟙 p) (hg : g ≫ g' = 𝟙 q)
    (hδ : δ ≫ μ = 𝟙 s) (h : g' ≫ f' ≫ e = e' ≫ δ) : f ≫ g ≫ e' = e ≫ μ := by
  rw [← Category.comp_id e', ← hδ, ← reassoc_of% h, reassoc_of% hg, reassoc_of% hf]

/-- Moving an isomorphism to the other side of an equation. -/
theorem comp_comp_comp_eq_of_inv {f : p ⟶ q} {g : q ⟶ r} {h : r ⟶ s} {u : p ⟶ t} {i : s ≅ t}
    (H : f ≫ g ≫ h = u ≫ i.inv) : f ≫ g ≫ h ≫ i.hom = u := by
  rw [← Category.assoc g, ← Category.assoc f, H, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Moving an isomorphism and a factor with a one-sided inverse to the other side of an
equation. -/
theorem comp_comp_comp_eq_of_comp_eq_id {f : p ⟶ q} {g : q ⟶ r} {h : p ⟶ s} {u : s ⟶ t}
    {v : t ⟶ s} {i : t ≅ r} (huv : u ≫ v = 𝟙 s) (H : f ≫ g = h ≫ u ≫ i.hom) :
    f ≫ g ≫ i.inv ≫ v = h := by
  rw [reassoc_of% H, Iso.hom_inv_id_assoc, huv, Category.comp_id]

/-- Sliding a morphism along a natural morphism that is compatible with a lineator. -/
theorem comp_comp_eq_of_comp_id {μ : p ⟶ q} {f : q ⟶ s} {φ' : s ⟶ t} {φ : q ⟶ r} {φ₀ : p ⟶ r}
    {w : r ⟶ t} (h : f ≫ φ' = φ ≫ w) (h' : μ ≫ φ = φ₀ ≫ 𝟙 r) : μ ≫ f ≫ φ' = φ₀ ≫ w := by
  rw [h, reassoc_of% h']

end Equation

section Square

variable (H : V ⥤ W) {p q r s : V}

/-- Two commutative squares, read through a functor, form a commutative square. -/
theorem map_comp_comp {f : p ⟶ q} {g : q ⟶ r} {l q' r' : W} {x : H.obj p ⟶ l} {y : H.obj q ⟶ q'}
    {z : H.obj r ⟶ r'} {u : l ⟶ q'} {v : q' ⟶ r'} (h : H.map f ≫ y = x ≫ u)
    (h' : H.map g ≫ z = y ≫ v) : H.map (f ≫ g) ≫ z = x ≫ u ≫ v := by
  rw [H.map_comp, Category.assoc, h', reassoc_of% h]

/-- Two commutative squares, read through a functor, form a commutative square. -/
theorem comp_map_comp_comp {f : p ⟶ q} {g : q ⟶ r} {l l' q' r' : W} {i : l ⟶ H.obj p} {x : l ⟶ l'}
    {y : H.obj q ⟶ q'} {z : H.obj r ⟶ r'} {u : l' ⟶ q'} {v : q' ⟶ r'}
    (h : i ≫ H.map f ≫ y = x ≫ u) (h' : H.map g ≫ z = y ≫ v) :
    i ≫ H.map (f ≫ g) ≫ z = x ≫ u ≫ v := by
  rw [H.map_comp, Category.assoc, h', reassoc_of% h]

/-- Two commutative squares, the first read through a functor, form a commutative square. -/
theorem map_comp_map_comp {u : p ⟶ q} {e' : q ⟶ r} {e : p ⟶ s} {v : s ⟶ r} (h : u ≫ e' = e ≫ v)
    {p' q' : W} {x : H.obj r ⟶ p'} {y : H.obj s ⟶ q'} {w : q' ⟶ p'} (h' : H.map v ≫ x = y ≫ w) :
    H.map u ≫ H.map e' ≫ x = (H.map e ≫ y) ≫ w := by
  rw [← H.map_comp_assoc, h, H.map_comp_assoc, h', Category.assoc]

/-- Following a composite, read through two functors, by a morphism. -/
theorem map_map_comp_comp (a : U ⥤ V) {x y z : U} (f : x ⟶ y) (g : y ⟶ z) {w : W}
    (t : H.obj (a.obj z) ⟶ w) :
    H.map (a.map (f ≫ g)) ≫ t = H.map (a.map f) ≫ H.map (a.map g) ≫ t := by
  simp

/-- A morphism followed by a composite, read through a functor, and by a morphism. -/
theorem comp_map_comp_comp_eq (f : p ⟶ q) (g : q ⟶ r) {x y : W} (m : x ⟶ H.obj p)
    (t : H.obj r ⟶ y) : (m ≫ H.map (f ≫ g)) ≫ t = (m ≫ H.map f) ≫ H.map g ≫ t := by
  simp

/-- A commutative square, two sides of which are inverted, read through a functor. -/
theorem map_comp_inv_comp {i : p ≅ q} {i' : r ≅ s} {u : p ⟶ r} {v : q ⟶ s}
    (h : u ≫ i'.hom = i.hom ≫ v) {x x' : W} {φ : H.obj p ⟶ x} {φ' : H.obj r ⟶ x'} {w : x ⟶ x'}
    (h' : H.map u ≫ φ' = φ ≫ w) : H.map v ≫ H.map i'.inv ≫ φ' = (H.map i.inv ≫ φ) ≫ w := by
  have h₀ : v ≫ i'.inv = i.inv ≫ u := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← H.map_comp_assoc, h₀, H.map_comp_assoc, h', Category.assoc]

/-- Moving the image of a factor with a one-sided inverse to the other side of an equation. -/
theorem map_comp_eq_of_map_comp_comp_eq {μ : p ⟶ q} {δ : q ⟶ p} {b : p ⟶ r} (hμ : μ ≫ δ = 𝟙 p)
    {x y : W} {f : H.obj r ⟶ y} {g : H.obj q ⟶ x} {g' : x ⟶ y} (h : H.map (δ ≫ b) ≫ f = g ≫ g') :
    H.map μ ≫ g ≫ g' = H.map b ≫ f := by
  rw [← h, ← H.map_comp_assoc, reassoc_of% hμ]

end Square

section Left

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalLeftAction C U]
  [MonoidalLeftAction C V] [MonoidalLeftAction C W] (a : U ⥤ V) [a.LaxLeftLinear C] (H : V ⥤ W)
  [H.LaxLeftLinear C] (c : C)

omit [MonoidalLeftAction C U] [MonoidalLeftAction C W] in
/-- Acting on an object takes a retraction to a retraction. -/
theorem actionHomLeft_comp_eq_id {x y : C} {f : x ⟶ y} {g : y ⟶ x} (h : f ≫ g = 𝟙 x) (v : V) :
    f ⊵ₗ v ≫ g ⊵ₗ v = 𝟙 (x ⊙ₗ v) := by
  rw [← MonoidalLeftAction.comp_actionHomLeft, h, MonoidalLeftAction.id_actionHomLeft]

/-- Two squares that are compatible with the left lineators of two functors, one after the other,
form one that is compatible with the left lineators of the composite. -/
theorem leftLineator_comp {x x₁ : U} {l : c ⊙ₗ x ⟶ x₁} {y y' : V} {f : a.obj x ⟶ y}
    {f' : a.obj x₁ ⟶ y'} {v : c ⊙ₗ y ⟶ y'} (h : μₗ a c x ≫ a.map l ≫ f' = c ⊴ₗ f ≫ v) {z z' : W}
    {e : H.obj y ⟶ z} {e' : H.obj y' ⟶ z'} {w : c ⊙ₗ z ⟶ z'}
    (h' : μₗ H c y ≫ H.map v ≫ e' = c ⊴ₗ e ≫ w) :
    c ⊴ₗ (H.map f ≫ e) ≫ w =
      ((μₗ H c (a.obj x) ≫ H.map (μₗ a c x)) ≫ H.map (a.map l)) ≫ H.map f' ≫ e' := by
  rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, ← h',
    μₗ_naturality_right_assoc, ← H.map_comp_assoc, ← h]
  simp

/-- A square that is compatible with the left lineators of a functor, with two sides inverted. -/
theorem leftLineator_triangle {x x' : U} {q q' : V} {i : a.obj x ≅ q} {i' : a.obj x' ≅ q'}
    {l : c ⊙ₗ q ⟶ q'} {n : c ⊙ₗ x ⟶ x'} (h : μₗ a c x ≫ a.map n ≫ i'.hom = c ⊴ₗ i.hom ≫ l)
    {r r' : W} {φ : H.obj (a.obj x) ⟶ r} {φ' : H.obj (a.obj x') ⟶ r'} {w : c ⊙ₗ r ⟶ r'}
    (h' : (μₗ H c (a.obj x) ≫ H.map (μₗ a c x)) ≫ H.map (a.map n) ≫ φ' = c ⊴ₗ φ ≫ w) :
    (μₗ H c q ≫ H.map l) ≫ H.map i'.inv ≫ φ' = c ⊴ₗ (H.map i.inv ≫ φ) ≫ w := by
  have h₀ : l ≫ i'.inv = c ⊴ₗ i.inv ≫ μₗ a c x ≫ a.map n := by
    rw [← cancel_mono i'.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
      MonoidalLeftAction.actionHomRight_inv_hom_assoc]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [← h']
  simp only [Category.assoc]
  rw [μₗ_naturality_right_assoc, ← H.map_comp_assoc l, h₀]
  simp

end Left

section Right

variable {D : Type*} [Category D] [MonoidalCategory D] [MonoidalRightAction D U]
  [MonoidalRightAction D V] [MonoidalRightAction D W] (a : U ⥤ V) [a.LaxRightLinear D] (H : V ⥤ W)
  [H.LaxRightLinear D] (d : D)

/-- Two squares that are compatible with the right lineators of two functors, one after the other,
form one that is compatible with the right lineators of the composite. -/
theorem rightLineator_comp {x x₁ : U} {l : x ⊙ᵣ d ⟶ x₁} {y y' : V} {f : a.obj x ⟶ y}
    {f' : a.obj x₁ ⟶ y'} {v : y ⊙ᵣ d ⟶ y'} (h : μᵣ a x d ≫ a.map l ≫ f' = f ⊵ᵣ d ≫ v) {z z' : W}
    {e : H.obj y ⟶ z} {e' : H.obj y' ⟶ z'} {w : z ⊙ᵣ d ⟶ z'}
    (h' : μᵣ H y d ≫ H.map v ≫ e' = e ⊵ᵣ d ≫ w) :
    (H.map f ≫ e) ⊵ᵣ d ≫ w =
      ((μᵣ H (a.obj x) d ≫ H.map (μᵣ a x d)) ≫ H.map (a.map l)) ≫ H.map f' ≫ e' := by
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, ← h',
    μᵣ_naturality_left_assoc, ← H.map_comp_assoc, ← h]
  simp

/-- A square that is compatible with the right lineators of a functor, with two sides inverted. -/
theorem rightLineator_triangle {x x' : U} {q q' : V} {i : a.obj x ≅ q} {i' : a.obj x' ≅ q'}
    {l : q ⊙ᵣ d ⟶ q'} {n : x ⊙ᵣ d ⟶ x'} (h : μᵣ a x d ≫ a.map n ≫ i'.hom = i.hom ⊵ᵣ d ≫ l)
    {r r' : W} {φ : H.obj (a.obj x) ⟶ r} {φ' : H.obj (a.obj x') ⟶ r'} {w : r ⊙ᵣ d ⟶ r'}
    (h' : (μᵣ H (a.obj x) d ≫ H.map (μᵣ a x d)) ≫ H.map (a.map n) ≫ φ' = φ ⊵ᵣ d ≫ w) :
    (μᵣ H q d ≫ H.map l) ≫ H.map i'.inv ≫ φ' = (H.map i.inv ≫ φ) ⊵ᵣ d ≫ w := by
  have h₀ : l ≫ i'.inv = i.inv ⊵ᵣ d ≫ μᵣ a x d ≫ a.map n := by
    rw [← cancel_mono i'.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
      MonoidalRightAction.inv_hom_actionHomLeft_assoc]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← h']
  simp only [Category.assoc]
  rw [μᵣ_naturality_left_assoc, ← H.map_comp_assoc l, h₀]
  simp

end Right

end Published.Links.IsFullyDualizable
