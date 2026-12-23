import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Values of morphisms that are built from states

Let `F : C ⥤ C'` be a symmetric monoidal functor and `b j : 𝟙_ C' ⟶ F.obj (S j)` a family of
states.  For a symmetric monoidal functor `Z` on `C` and states `ψ j` of `Z` the morphisms of `C'`
that are built from those of `C` and the states `b j` have values.

* `FurtherTheory.fillWith F β v`: the morphism `v` with a factor of its source filled by `β`.
* `FurtherTheory.IsValue b ψ d φ f`: `φ` is built from `d` states, and `f` is its value.
* `FurtherTheory.IsValue.unique`: values are unique.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃ w

namespace FurtherTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C']
  {V : Type u₃} [Category.{v₃} V] [MonoidalCategory V]

/-- Two states next to each other in either order. -/
@[reassoc]
theorem state_comp_braiding [BraidedCategory C'] {A B : C'} (a : 𝟙_ C' ⟶ A) (b : 𝟙_ C' ⟶ B) :
    a ≫ (ρ_ A).inv ≫ A ◁ b ≫ (β_ A B).hom = b ≫ (ρ_ B).inv ≫ B ◁ a := by
  rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right_assoc,
    Iso.inv_hom_id_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange, unitors_inv_equal,
    rightUnitor_inv_naturality_assoc]

section Fill

variable (F : C ⥤ C') [F.LaxMonoidal] {M N S S' : C} {Y Y' : C'}

/-- The morphism `v` with the factor `S` of its source filled by the state `β`. -/
def fillWith (β : 𝟙_ C' ⟶ F.obj S) (v : F.obj (M ⊗ S) ⟶ Y) : F.obj M ⟶ Y :=
  (ρ_ _).inv ≫ F.obj M ◁ β ≫ μ F M S ≫ v

variable {F}

theorem fillWith_comp (β : 𝟙_ C' ⟶ F.obj S) (v : F.obj (M ⊗ S) ⟶ Y) (w : Y ⟶ Y') :
    fillWith F β v ≫ w = fillWith F β (v ≫ w) := by
  simp [fillWith]

theorem map_comp_fillWith (β : 𝟙_ C' ⟶ F.obj S) (g : N ⟶ M) (v : F.obj (M ⊗ S) ⟶ Y) :
    F.map g ≫ fillWith F β v = fillWith F β (F.map (g ▷ S) ≫ v) := by
  simp only [fillWith, ← μ_natural_left_assoc, whisker_exchange_assoc]
  simp

theorem fillWith_map_whiskerLeft (β : 𝟙_ C' ⟶ F.obj S) (h : S ⟶ S') (v : F.obj (M ⊗ S') ⟶ Y) :
    fillWith F β (F.map (M ◁ h) ≫ v) = fillWith F (β ≫ F.map h) v := by
  simp [fillWith]

/-- Two factors filled one after the other are filled by the product of the states. -/
theorem fillWith_fillWith_eq (β : 𝟙_ C' ⟶ F.obj S) (β' : 𝟙_ C' ⟶ F.obj S')
    (u : F.obj ((M ⊗ S) ⊗ S') ⟶ Y) : fillWith F β (fillWith F β' u) =
      (ρ_ _).inv ≫ F.obj M ◁ (β ≫ (ρ_ _).inv ≫ F.obj S ◁ β' ≫ μ F S S') ≫ μ F M (S ⊗ S') ≫
        F.map (α_ M S S').inv ≫ u := by
  simp only [fillWith, whiskerLeft_comp, Category.assoc]
  rw [Functor.LaxMonoidal.associativity_inv_assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc]
  simp

/-- Two factors can be filled in either order. -/
theorem fillWith_fillWith [BraidedCategory C] [BraidedCategory C'] {F : C ⥤ C'} [F.LaxBraided]
    (β : 𝟙_ C' ⟶ F.obj S) (β' : 𝟙_ C' ⟶ F.obj S') (u : F.obj ((M ⊗ S) ⊗ S') ⟶ Y) :
    fillWith F β (fillWith F β' u) = fillWith F β' (fillWith F β
      (F.map ((α_ M S' S).hom ≫ M ◁ (β_ S' S).hom ≫ (α_ M S S').inv) ≫ u)) := by
  rw [fillWith_fillWith_eq, fillWith_fillWith_eq, ← state_comp_braiding_assoc β' β,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc, Functor.map_comp_assoc,
    ← μ_natural_right_assoc, ← whiskerLeft_comp_assoc]
  simp only [Category.assoc, Functor.LaxBraided.braided]

/-- The image of a filled morphism under a functor. -/
theorem map_fillWith (Z : C' ⥤ V) [Z.LaxMonoidal] (β : 𝟙_ C' ⟶ F.obj S)
    (v : F.obj (M ⊗ S) ⟶ Y) :
    Z.map (fillWith F β v) = fillWith (F ⋙ Z) (ε Z ≫ Z.map β) (Z.map v) := by
  rw [fillWith, Functor.map_comp, ← right_unitality_inv, fillWith, comp_μ]
  simp only [Functor.map_comp, Category.assoc, whiskerLeft_comp, μ_natural_right_assoc,
    Functor.comp_obj]

theorem app_comp_fillWith {Z Z' : C ⥤ V} [Z.LaxMonoidal] [Z'.LaxMonoidal] (e : Z ⟶ Z')
    [NatTrans.IsMonoidal e] (ψ : 𝟙_ V ⟶ Z.obj S) {Y : V} (v : Z'.obj (M ⊗ S) ⟶ Y) :
    e.app M ≫ fillWith Z' (ψ ≫ e.app S) v = fillWith Z ψ (e.app (M ⊗ S) ≫ v) := by
  rw [fillWith, fillWith, rightUnitor_inv_naturality_assoc, NatTrans.IsMonoidal.tensor_assoc,
    tensorHom_def, Category.assoc, whisker_exchange_assoc, whiskerLeft_comp, Category.assoc]

/-- A monoidal transformation on the image of `F` that respects a state is natural for what is
filled with it. -/
theorem map_fillWith_comp_app {Z Z' : C' ⥤ V} [Z.LaxMonoidal] [Z'.LaxMonoidal]
    (e : F ⋙ Z ⟶ F ⋙ Z') [NatTrans.IsMonoidal e] {β : 𝟙_ C' ⟶ F.obj S}
    (hβ : (ε Z ≫ Z.map β) ≫ e.app S = ε Z' ≫ Z'.map β) {v : F.obj (M ⊗ S) ⟶ F.obj N}
    (hv : Z.map v ≫ e.app N = e.app (M ⊗ S) ≫ Z'.map v) :
    Z.map (fillWith F β v) ≫ e.app N = e.app M ≫ Z'.map (fillWith F β v) := by
  rw [map_fillWith, map_fillWith, fillWith_comp, hv, ← hβ, app_comp_fillWith]

theorem whiskerLeft_fillWith {F : C ⥤ C'} [F.Monoidal] (X : C) (β : 𝟙_ C' ⟶ F.obj S)
    (v : F.obj (M ⊗ S) ⟶ F.obj N) : δ F X M ≫ F.obj X ◁ fillWith F β v ≫ μ F X N =
      fillWith F β (F.map (α_ X M S).hom ≫ δ F X (M ⊗ S) ≫ F.obj X ◁ v ≫ μ F X N) := by
  have h : μ F (X ⊗ M) S ≫ F.map (α_ X M S).hom ≫ δ F X (M ⊗ S) =
      δ F X M ▷ F.obj S ≫ (α_ _ _ _).hom ≫ F.obj X ◁ μ F M S := by
    rw [Functor.Monoidal.map_associator]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  simp only [fillWith, reassoc_of% h, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  simp only [tensor_whiskerLeft, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    rightUnitor_tensor_inv]

end Fill

variable {F : C ⥤ C'} {Z : C ⥤ V} {J : Type w} {S : J → C}

section Values

variable [F.LaxMonoidal] [Z.LaxMonoidal] (b : ∀ j, 𝟙_ C' ⟶ F.obj (S j))
  (ψ : ∀ j, 𝟙_ V ⟶ Z.obj (S j))

/-- The morphism `φ` is built from a morphism of `C` and `d` of the states `b j`, and `f` is its
value when the states `b j` have the values `ψ j`. -/
inductive IsValue : ℕ → ∀ {M N : C}, (F.obj M ⟶ F.obj N) → (Z.obj M ⟶ Z.obj N) → Prop
  | map {M N : C} (g : M ⟶ N) : IsValue 0 (F.map g) (Z.map g)
  | fill {M N : C} {d : ℕ} (j : J) {v : F.obj (M ⊗ S j) ⟶ F.obj N} {w : Z.obj (M ⊗ S j) ⟶ Z.obj N}
      (h : IsValue d v w) : IsValue (d + 1) (fillWith F (b j) v) (fillWith Z (ψ j) w)

variable {b ψ} {M N K : C} {d d' : ℕ} {φ : F.obj M ⟶ F.obj N} {f : Z.obj M ⟶ Z.obj N}
  {φ' : F.obj N ⟶ F.obj K} {f' : Z.obj N ⟶ Z.obj K}

namespace IsValue

theorem map_comp (g : K ⟶ M) (h : IsValue b ψ d φ f) :
    IsValue b ψ d (F.map g ≫ φ) (Z.map g ≫ f) := by
  induction h generalizing K with
  | map g' =>
    rw [← F.map_comp, ← Z.map_comp]
    exact map _
  | fill j h ih =>
    rw [map_comp_fillWith, map_comp_fillWith]
    exact fill j (ih _)

theorem comp (h : IsValue b ψ d φ f) (h' : IsValue b ψ d' φ' f') :
    IsValue b ψ (d + d') (φ ≫ φ') (f ≫ f') := by
  induction h with
  | map g =>
    rw [Nat.zero_add]
    exact h'.map_comp g
  | fill j h ih =>
    rw [fillWith_comp, fillWith_comp, Nat.succ_add]
    exact fill j (ih h')

theorem whiskerLeft {F : C ⥤ C'} [F.Monoidal] {Z : C ⥤ V} [Z.Monoidal]
    {b : ∀ j, 𝟙_ C' ⟶ F.obj (S j)} {ψ : ∀ j, 𝟙_ V ⟶ Z.obj (S j)} {φ : F.obj M ⟶ F.obj N}
    {f : Z.obj M ⟶ Z.obj N} (X : C) (h : IsValue b ψ d φ f) :
    IsValue b ψ d (δ F X M ≫ F.obj X ◁ φ ≫ μ F X N) (δ Z X M ≫ Z.obj X ◁ f ≫ μ Z X N) := by
  induction h with
  | map g =>
    rw [← Functor.Monoidal.map_whiskerLeft, ← Functor.Monoidal.map_whiskerLeft]
    exact map _
  | fill j h ih =>
    rw [whiskerLeft_fillWith, whiskerLeft_fillWith]
    exact fill j (ih.map_comp _)

theorem exists_of_zero (h : IsValue b ψ 0 φ f) : ∃ g, φ = F.map g ∧ f = Z.map g := by
  cases h with
  | map g => exact ⟨g, rfl, rfl⟩

theorem exists_of_succ (h : IsValue b ψ (d + 1) φ f) :
    ∃ j v w, φ = fillWith F (b j) v ∧ f = fillWith Z (ψ j) w ∧ IsValue b ψ d v w := by
  cases h with
  | fill j h => exact ⟨j, _, _, rfl, rfl, h⟩

end IsValue

end Values

/-- Morphisms have at most one value if this is so for those of `C` and if two ways to fill a factor
of the source with the same result are related: the second state comes from a further one that
either also gives the first state or occurs in what the first one fills. -/
theorem IsValue.unique [BraidedCategory C] [BraidedCategory C'] [BraidedCategory V]
    [F.LaxBraided] [Z.LaxBraided] [F.Faithful] {b : ∀ j, 𝟙_ C' ⟶ F.obj (S j)}
    {ψ : ∀ j, 𝟙_ V ⟶ Z.obj (S j)}
    (hex : ∀ {M N : C} (φ : F.obj M ⟶ F.obj N), ∃ d f, IsValue b ψ d φ f)
    (hne : ∀ {M N : C} (g : M ⟶ N) j v, F.map g ≠ fillWith F (b j) v)
    (hcmp : ∀ {M N : C} j j' (v : F.obj (M ⊗ S j) ⟶ F.obj N) (v' : F.obj (M ⊗ S j') ⟶ F.obj N),
      fillWith F (b j) v = fillWith F (b j') v' →
        ∃ i, ∃ h' : S i ⟶ S j', ψ i ≫ Z.map h' = ψ j' ∧
          ((∃ h : S i ⟶ S j, ψ i ≫ Z.map h = ψ j ∧
              F.map (M ◁ h) ≫ v = F.map (M ◁ h') ≫ v') ∨
            ∃ u, v = fillWith F (b i) u ∧ F.map (M ◁ h') ≫ v' = fillWith F (b j)
              (F.map ((α_ M (S i) (S j)).hom ≫ M ◁ (β_ (S i) (S j)).hom ≫
                (α_ M (S j) (S i)).inv) ≫ u)))
    {M N : C} {d d' : ℕ} {φ : F.obj M ⟶ F.obj N} {f f' : Z.obj M ⟶ Z.obj N}
    (h : IsValue b ψ d φ f) (h' : IsValue b ψ d' φ f') : d = d' ∧ f = f' := by
  induction d generalizing M N d' with
  | zero =>
    obtain ⟨g, rfl, rfl⟩ := h.exists_of_zero
    cases d' with
    | zero =>
      obtain ⟨g', hg, rfl⟩ := h'.exists_of_zero
      exact ⟨rfl, by rw [F.map_injective hg]⟩
    | succ d' =>
      obtain ⟨j, v, w, hv, -⟩ := h'.exists_of_succ
      exact absurd hv (hne g j v)
  | succ d ih =>
    obtain ⟨j, v, w, rfl, rfl, hv⟩ := h.exists_of_succ
    cases d' with
    | zero =>
      obtain ⟨g, hg, -⟩ := h'.exists_of_zero
      exact absurd hg.symm (hne g j v)
    | succ d' =>
      obtain ⟨j', v', w', he, rfl, hv'⟩ := h'.exists_of_succ
      obtain ⟨i, g', hg', ⟨g, hg, hgv⟩ | ⟨u, rfl, hu⟩⟩ := hcmp j j' v v' he
      · obtain ⟨rfl, hw⟩ := ih (hv.map_comp (M ◁ g)) (hgv ▸ hv'.map_comp (M ◁ g'))
        exact ⟨rfl, by rw [← hg, ← hg', ← fillWith_map_whiskerLeft, hw, fillWith_map_whiskerLeft]⟩
      · obtain ⟨e, x, hx⟩ := hex u
        obtain ⟨rfl, rfl⟩ := ih hv (.fill i hx)
        obtain ⟨rfl, hw⟩ := ih (.fill j (hx.map_comp _)) (hu ▸ hv'.map_comp (M ◁ g'))
        exact ⟨rfl, by rw [← hg', ← fillWith_map_whiskerLeft, ← hw, fillWith_fillWith]⟩

end FurtherTheory
