/-
Lineators of an endofunctor for the two-sided translations.
-/
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Lineators for two-sided translations

An endofunctor `G` of a monoidal category which commutes with the translations `m ↦ (a ⊗ m) ⊗ b`
coherently commutes with tensoring on the left and on the right, each associatively and unitally,
the two compatibly with the associator. The two-sided lineator is the composite of the one-sided
ones.

## Main definitions and results

* `FusionFieldTheory.Boundary.ShiftLineator`: the lineators.
* `FusionFieldTheory.Boundary.ShiftLineator.left`, `right`: the one-sided lineators.
* `FusionFieldTheory.Boundary.ShiftLineator.app_eq`: they determine the two-sided one.
* `FusionFieldTheory.Boundary.ShiftLineator.middle`: they commute.
-/

open CategoryTheory MonoidalCategory

namespace FusionFieldTheory.Boundary

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (G : C ⥤ C)

/-- A lineator for two-sided translations. -/
structure ShiftLineator where
  /-- The isomorphism at a pair and an object. -/
  app (a b m : C) : G.obj ((a ⊗ m) ⊗ b) ≅ (a ⊗ G.obj m) ⊗ b
  /-- Naturality in the pair. -/
  naturality_pair {a a' b b' : C} (f : a ⟶ a') (h : b ⟶ b') (m : C) :
    G.map ((f ▷ m) ⊗ₘ h) ≫ (app a' b' m).hom = (app a b m).hom ≫ ((f ▷ G.obj m) ⊗ₘ h)
  /-- Naturality in the object. -/
  naturality (a b : C) {m n : C} (f : m ⟶ n) :
    G.map ((a ◁ f) ▷ b) ≫ (app a b n).hom = (app a b m).hom ≫ (a ◁ G.map f) ▷ b
  /-- The isomorphism at a product of pairs is the composite of the two. -/
  app_tensor (a a' b b' m : C) :
    G.map ((α_ ((a ⊗ a') ⊗ m) b' b).inv ≫
          ((α_ a a' m).hom ▷ b' ≫ (α_ a (a' ⊗ m) b').hom) ▷ b) ≫
        (app a b ((a' ⊗ m) ⊗ b')).hom ≫ (a ◁ (app a' b' m).hom) ▷ b =
      (app (a ⊗ a') (b' ⊗ b) m).hom ≫ (α_ ((a ⊗ a') ⊗ G.obj m) b' b).inv ≫
          ((α_ a a' _).hom ▷ b' ≫ (α_ a (a' ⊗ _) b').hom) ▷ b

variable {G} (ℓ : ShiftLineator G)

/-- Two lineators in a row are that of a product, with coherence at both ends. -/
theorem ShiftLineator.app_comp {a a' a'' b b' b'' : C} (t : a'' ≅ a ⊗ a') (s : b'' ≅ b' ⊗ b)
    (m : C) {X Y : C} (p : X ⟶ (a ⊗ ((a' ⊗ m) ⊗ b')) ⊗ b)
    (q : (a ⊗ ((a' ⊗ G.obj m) ⊗ b')) ⊗ b ⟶ Y) :
    G.map p ≫ ((ℓ.app a b ((a' ⊗ m) ⊗ b')).hom ≫ (a ◁ (ℓ.app a' b' m).hom) ▷ b) ≫ q =
      G.map (p ≫ (((α_ a (a' ⊗ m) b').inv ≫ (α_ a a' m).inv ▷ b') ▷ b ≫ (α_ _ b' b).hom) ≫
          ((t.inv ▷ m) ⊗ₘ s.inv)) ≫ (ℓ.app a'' b'' m).hom ≫
        ((t.hom ▷ G.obj m) ⊗ₘ s.hom) ≫ ((α_ ((a ⊗ a') ⊗ G.obj m) b' b).inv ≫
          ((α_ a a' _).hom ▷ b' ≫ (α_ a (a' ⊗ _) b').hom) ▷ b) ≫ q := by
  have h := ℓ.app_tensor a a' b b' m
  have h' := ℓ.naturality_pair t.inv s.inv m
  simp only [G.map_comp, Category.assoc]
  rw [reassoc_of% h', tensorHom_comp_tensorHom_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    Iso.inv_hom_id, id_whiskerRight, id_tensorHom_id, Category.id_comp]
  rw [← reassoc_of% h]
  simp only [← G.map_comp_assoc]
  congr 2
  monoidal

/-- The left lineator. -/
def ShiftLineator.left (c m : C) : G.obj (c ⊗ m) ≅ c ⊗ G.obj m :=
  G.mapIso (ρ_ (c ⊗ m)).symm ≪≫ ℓ.app c (𝟙_ C) m ≪≫ ρ_ _

/-- The right lineator. -/
def ShiftLineator.right (m d : C) : G.obj (m ⊗ d) ≅ G.obj m ⊗ d :=
  G.mapIso (whiskerRightIso (λ_ m).symm d) ≪≫ ℓ.app (𝟙_ C) d m ≪≫ whiskerRightIso (λ_ _) d

/-- The left lineator is natural in the acting object. -/
theorem ShiftLineator.left_naturality_left {c c' : C} (f : c ⟶ c') (m : C) :
    G.map (f ▷ m) ≫ (ℓ.left c' m).hom = (ℓ.left c m).hom ≫ f ▷ G.obj m := by
  have h := ℓ.naturality_pair f (𝟙 (𝟙_ C)) m
  simp only [tensorHom_id] at h
  simp only [left, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← G.map_comp_assoc, rightUnitor_inv_naturality, G.map_comp_assoc, reassoc_of% h,
    rightUnitor_naturality]

/-- The left lineator is natural in the object acted on. -/
theorem ShiftLineator.left_naturality (c : C) {m n : C} (f : m ⟶ n) :
    G.map (c ◁ f) ≫ (ℓ.left c n).hom = (ℓ.left c m).hom ≫ c ◁ G.map f := by
  simp only [left, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← G.map_comp_assoc, rightUnitor_inv_naturality, G.map_comp_assoc,
    reassoc_of% ℓ.naturality c (𝟙_ C) f, rightUnitor_naturality]

/-- The right lineator is natural in the acting object. -/
theorem ShiftLineator.right_naturality (m : C) {d d' : C} (h : d ⟶ d') :
    G.map (m ◁ h) ≫ (ℓ.right m d').hom = (ℓ.right m d).hom ≫ G.obj m ◁ h := by
  have e := ℓ.naturality_pair (𝟙 (𝟙_ C)) h m
  simp only [id_whiskerRight, id_tensorHom] at e
  simp only [right, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [← G.map_comp_assoc, whisker_exchange, G.map_comp_assoc, reassoc_of% e, whisker_exchange]

/-- The right lineator is natural in the object acted on. -/
theorem ShiftLineator.right_naturality_left {m n : C} (f : m ⟶ n) (d : C) :
    G.map (f ▷ d) ≫ (ℓ.right n d).hom = (ℓ.right m d).hom ≫ G.map f ▷ d := by
  simp only [right, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [← G.map_comp_assoc, ← comp_whiskerRight, leftUnitor_inv_naturality, comp_whiskerRight,
    G.map_comp_assoc, reassoc_of% ℓ.naturality (𝟙_ C) d f, ← comp_whiskerRight,
    ← comp_whiskerRight, leftUnitor_naturality]

/-- The left lineator is associative. -/
theorem ShiftLineator.left_assoc (c c' m : C) :
    (ℓ.left (c ⊗ c') m).hom ≫ (α_ c c' (G.obj m)).hom =
      G.map (α_ c c' m).hom ≫ (ℓ.left c (c' ⊗ m)).hom ≫ c ◁ (ℓ.left c' m).hom := by
  simp only [left, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]
  rw [← rightUnitor_naturality_assoc, ← reassoc_of% ℓ.naturality c (𝟙_ C) (ρ_ (c' ⊗ m)).inv,
    ← rightUnitor_naturality_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc,
    ← Category.assoc (ℓ.app c (𝟙_ C) _).hom,
    ℓ.app_comp (Iso.refl (c ⊗ c')) (λ_ (𝟙_ C)).symm m]
  congr 1
  · congr 1
    dsimp
    monoidal
  · congr 1
    dsimp
    monoidal

/-- The right lineator is associative. -/
theorem ShiftLineator.right_assoc (m d d' : C) :
    (ℓ.right m (d ⊗ d')).hom ≫ (α_ (G.obj m) d d').inv =
      G.map (α_ m d d').inv ≫ (ℓ.right (m ⊗ d) d').hom ≫ (ℓ.right m d).hom ▷ d' := by
  simp only [right, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc, comp_whiskerRight]
  have e : ∀ {X Y : C} (f : X ⟶ Y), (λ_ X).hom ▷ d' ≫ f ▷ d' = (𝟙_ C ◁ f) ▷ d' ≫ (λ_ Y).hom ▷ d' :=
    fun f => by rw [← comp_whiskerRight, ← comp_whiskerRight, leftUnitor_naturality]
  rw [reassoc_of% e, ← reassoc_of% ℓ.naturality (𝟙_ C) d' ((λ_ m).inv ▷ d), reassoc_of% e,
    ← G.map_comp_assoc, ← G.map_comp_assoc, ← Category.assoc (ℓ.app (𝟙_ C) d' _).hom,
    ℓ.app_comp (λ_ (𝟙_ C)).symm (Iso.refl (d ⊗ d')) m]
  congr 1
  · congr 1
    dsimp
    monoidal
  · congr 1
    dsimp
    monoidal

/-- The lineator is the right one followed by the left one. -/
theorem ShiftLineator.app_eq (a b m : C) :
    (ℓ.app a b m).hom = (ℓ.right (a ⊗ m) b).hom ≫ (ℓ.left a m).hom ▷ b := by
  simp only [left, right, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc, comp_whiskerRight]
  have e : ∀ {X Y : C} (f : X ⟶ Y), (λ_ X).hom ▷ b ≫ f ▷ b = (𝟙_ C ◁ f) ▷ b ≫ (λ_ Y).hom ▷ b :=
    fun f => by rw [← comp_whiskerRight, ← comp_whiskerRight, leftUnitor_naturality]
  rw [reassoc_of% e, ← reassoc_of% ℓ.naturality (𝟙_ C) b (ρ_ (a ⊗ m)).inv, reassoc_of% e,
    ← G.map_comp_assoc, ← Category.assoc (ℓ.app (𝟙_ C) b _).hom,
    ℓ.app_comp (λ_ a).symm (λ_ b).symm m]
  conv_lhs => rw [← Category.id_comp (ℓ.app a b m).hom, ← G.map_id,
    ← Category.comp_id (ℓ.app a b m).hom]
  congr 1
  · congr 1
    dsimp
    monoidal
  · congr 1
    dsimp
    monoidal

/-- The two one-sided lineators commute. -/
theorem ShiftLineator.middle (a m b : C) :
    G.map (α_ a m b).hom ≫ (ℓ.left a (m ⊗ b)).hom ≫ a ◁ (ℓ.right m b).hom =
      (ℓ.right (a ⊗ m) b).hom ≫ (ℓ.left a m).hom ▷ b ≫ (α_ a (G.obj m) b).hom := by
  rw [← Category.assoc (ℓ.right _ _).hom, ← ℓ.app_eq]
  simp only [left, right, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← rightUnitor_naturality_assoc, ← reassoc_of% ℓ.naturality a (𝟙_ C) ((λ_ m).inv ▷ b),
    ← rightUnitor_naturality_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc,
    ← Category.assoc (ℓ.app a (𝟙_ C) _).hom,
    ℓ.app_comp (ρ_ a).symm (ρ_ b).symm m]
  conv_rhs => rw [← Category.id_comp (ℓ.app a b m).hom, ← G.map_id, Category.assoc]
  congr 1
  · congr 1
    dsimp
    monoidal
  · congr 1
    dsimp
    monoidal

/-- The left lineator is unital. -/
theorem ShiftLineator.left_unit (m : C) :
    (λ_ (G.obj m)).inv = G.map (λ_ m).inv ≫ (ℓ.left (𝟙_ C) m).hom := by
  have h := ℓ.left_assoc (𝟙_ C) (𝟙_ C) m
  have h₁ := ℓ.left_naturality_left (λ_ (𝟙_ C)).inv m
  have h₂ := ℓ.left_naturality (𝟙_ C) (λ_ m).inv
  let L := ℓ.left (𝟙_ C) m
  suffices e : L.hom ≫ 𝟙_ C ◁ (λ_ (G.obj m)).inv =
      L.hom ≫ 𝟙_ C ◁ (G.map (λ_ m).inv ≫ L.hom) from
    (whiskerLeft_iff _ _).1 ((cancel_epi L.hom).1 e)
  rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% h₂]
  have h₃ : (ℓ.left (𝟙_ C) (𝟙_ C ⊗ m)).hom ≫ 𝟙_ C ◁ L.hom =
      G.map (α_ (𝟙_ C) (𝟙_ C) m).inv ≫ (ℓ.left (𝟙_ C ⊗ 𝟙_ C) m).hom ≫
        (α_ (𝟙_ C) (𝟙_ C) (G.obj m)).hom := by
    rw [h, ← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp]
  rw [h₃, ← G.map_comp_assoc,
    show 𝟙_ C ◁ (λ_ m).inv ≫ (α_ (𝟙_ C) (𝟙_ C) m).inv = (λ_ (𝟙_ C)).inv ▷ m by monoidal,
    reassoc_of% h₁]
  congr 1
  monoidal

/-- The right lineator is unital. -/
theorem ShiftLineator.right_unit (m : C) :
    (ρ_ (G.obj m)).inv = G.map (ρ_ m).inv ≫ (ℓ.right m (𝟙_ C)).hom := by
  have h := ℓ.right_assoc m (𝟙_ C) (𝟙_ C)
  have h₁ := ℓ.right_naturality m (ρ_ (𝟙_ C)).inv
  have h₂ := ℓ.right_naturality_left (ρ_ m).inv (𝟙_ C)
  let R := ℓ.right m (𝟙_ C)
  suffices e : R.hom ≫ (ρ_ (G.obj m)).inv ▷ 𝟙_ C =
      R.hom ≫ (G.map (ρ_ m).inv ≫ R.hom) ▷ 𝟙_ C from
    (whiskerRight_iff _ _).1 ((cancel_epi R.hom).1 e)
  rw [comp_whiskerRight, ← reassoc_of% h₂]
  have h₃ : (ℓ.right (m ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ R.hom ▷ 𝟙_ C =
      G.map (α_ m (𝟙_ C) (𝟙_ C)).hom ≫ (ℓ.right m (𝟙_ C ⊗ 𝟙_ C)).hom ≫
        (α_ (G.obj m) (𝟙_ C) (𝟙_ C)).inv := by
    rw [h, ← G.map_comp_assoc, Iso.hom_inv_id, G.map_id, Category.id_comp]
  rw [h₃, ← G.map_comp_assoc,
    show (ρ_ m).inv ▷ 𝟙_ C ≫ (α_ m (𝟙_ C) (𝟙_ C)).hom = m ◁ (ρ_ (𝟙_ C)).inv by monoidal,
    reassoc_of% h₁]
  congr 1
  monoidal

end FusionFieldTheory.Boundary
