/-
Duals of objects from a decomposable copairing.
-/
import Canon.Lemmas.CategoryTheory.ZigzagDual
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Data.Fintype.BigOperators

/-!
# Duals from the right adjoint of the multiplication

Let `C` be an additive monoidal category in which idempotents split, `box : C ⥤ C ⥤ P` a
functor of two variables and `M : P ⥤ C` an additive functor with `M (box p q) ≅ p ⊗ q`.
If the multiplication `M` has a right adjoint that commutes with the action of `C` on either
side, every object of `C` has duals, as soon as the value of the adjoint at the unit is a
retract of a finite sum of pure tensors and the morphisms between pure tensors are sums of
pure tensors of morphisms. This is the step from adjoints of the multiplication to rigidity
in Freed and Teleman's characterisation of fusion categories.

* `HigherFusion.nonempty_hasLeftDual_of_sum_zigzag`,
  `HigherFusion.nonempty_hasRightDual_of_sum_zigzag`: a dual from finite families of morphisms
  with one zigzag identity.
* `HigherFusion.nonempty_hasLeftDual_of_copairing`,
  `HigherFusion.nonempty_hasRightDual_of_copairing`: a dual from an object of `P` over the unit
  through which a pure tensor factors.
* `HigherFusion.nonempty_hasLeftDual_of_adjunction`,
  `HigherFusion.nonempty_hasRightDual_of_adjunction`: the case of a right adjoint of `M` whose
  comparison with the action is invertible.
-/

universe v v' u u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HigherFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C] [IsIdempotentComplete C]

/-- Finite families `f j : a ⟶ p j`, `g j : 𝟙 ⟶ q j ⊗ a` and `e j : p j ⊗ q j ⟶ 𝟙` whose
zigzags through `a` sum to the canonical isomorphism give a left dual of `a`. -/
theorem nonempty_hasLeftDual_of_sum_zigzag {J : Type} [Fintype J] {a : C} {p q : J → C}
    (f : ∀ j, a ⟶ p j) (g : ∀ j, 𝟙_ C ⟶ q j ⊗ a) (e : ∀ j, p j ⊗ q j ⟶ 𝟙_ C)
    (h : ∑ j, a ◁ g j ≫ (α_ a (q j) a).inv ≫ (f j ▷ q j ≫ e j) ▷ a =
      (ρ_ a).hom ≫ (λ_ a).inv) :
    Nonempty (HasLeftDual a) := by
  classical
  let η : 𝟙_ C ⟶ (⨁ q) ⊗ a := ∑ j, g j ≫ biproduct.ι q j ▷ a
  let ε : a ⊗ ⨁ q ⟶ 𝟙_ C := ∑ j, a ◁ biproduct.π q j ≫ f j ▷ q j ≫ e j
  have hε : ∀ j, a ◁ biproduct.ι q j ≫ ε = f j ▷ q j ≫ e j := by
    intro j
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [← whiskerLeft_comp_assoc, biproduct.ι_π_self, whiskerLeft_id, Category.id_comp]
    · intro k _ hk
      rw [← whiskerLeft_comp_assoc, biproduct.ι_π_ne q hk.symm,
          MonoidalPreadditive.whiskerLeft_zero,
        zero_comp]
    · simp
  have hz : a ◁ η ≫ (α_ a (⨁ q) a).inv ≫ ε ▷ a = (ρ_ a).hom ≫ (λ_ a).inv := by
    rw [← h, whiskerLeft_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight, hε]
  obtain ⟨D, -, -, -, ⟨hD⟩⟩ := exists_retract_exactPairing_of_zigzag_left hz
  exact ⟨{ leftDual := D, exact := hD }⟩

/-- Finite families `f j : 𝟙 ⟶ a ⊗ p j`, `g j : a ⟶ q j` and `e j : p j ⊗ q j ⟶ 𝟙` whose
zigzags through `a` sum to the canonical isomorphism give a right dual of `a`. -/
theorem nonempty_hasRightDual_of_sum_zigzag {J : Type} [Fintype J] {a : C} {p q : J → C}
    (f : ∀ j, 𝟙_ C ⟶ a ⊗ p j) (g : ∀ j, a ⟶ q j) (e : ∀ j, p j ⊗ q j ⟶ 𝟙_ C)
    (h : ∑ j, f j ▷ a ≫ (α_ a (p j) a).hom ≫ a ◁ (p j ◁ g j ≫ e j) =
      (λ_ a).hom ≫ (ρ_ a).inv) :
    Nonempty (HasRightDual a) := by
  classical
  let η : 𝟙_ C ⟶ a ⊗ ⨁ p := ∑ j, f j ≫ a ◁ biproduct.ι p j
  let ε : (⨁ p) ⊗ a ⟶ 𝟙_ C := ∑ j, biproduct.π p j ▷ a ≫ p j ◁ g j ≫ e j
  have hε : ∀ j, biproduct.ι p j ▷ a ≫ ε = p j ◁ g j ≫ e j := by
    intro j
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [← comp_whiskerRight_assoc, biproduct.ι_π_self, id_whiskerRight, Category.id_comp]
    · intro k _ hk
      rw [← comp_whiskerRight_assoc, biproduct.ι_π_ne p hk.symm,
          MonoidalPreadditive.zero_whiskerRight,
        zero_comp]
    · simp
  have hz : η ▷ a ≫ (α_ a (⨁ p) a).hom ≫ a ◁ ε = (λ_ a).hom ≫ (ρ_ a).inv := by
    rw [← h, sum_whiskerRight, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, hε]
  obtain ⟨D, -, -, -, ⟨hD⟩⟩ := exists_retract_exactPairing_of_zigzag hz
  exact ⟨{ rightDual := D, exact := hD }⟩

section Copairing

variable {P : Type u'} [Category.{v'} P] [Preadditive P] (box : C ⥤ C ⥤ P) (M : P ⥤ C)
  [M.Additive]
  (t : ∀ p q, M.obj ((box.obj p).obj q) ≅ p ⊗ q)
  (ht : ∀ {x y p q : C} (f : x ⟶ p) (g : y ⟶ q),
    M.map ((box.map f).app y ≫ (box.obj p).map g) ≫ (t p q).hom = (t x y).hom ≫ (f ⊗ₘ g))
  (hspan : ∀ {x y p q : C} (u : (box.obj x).obj y ⟶ (box.obj p).obj q),
    ∃ (n : ℕ) (f : Fin n → (x ⟶ p)) (g : Fin n → (y ⟶ q)),
      u = ∑ i, (box.map (f i)).app y ≫ (box.obj p).map (g i))
  {D : P} (ε : M.obj D ⟶ 𝟙_ C) {n : ℕ} {p q : Fin n → C}
  (ι : ∀ i, D ⟶ (box.obj (p i)).obj (q i)) (π : ∀ i, (box.obj (p i)).obj (q i) ⟶ D)
  (hD : ∑ i, ι i ≫ π i = 𝟙 D) {a : C} (R : P ⥤ P) [R.Additive]

include ht hspan hD

/-- If the pure tensor of `a` and the unit factors through the translate by `a` on the right of
an object `D` over the unit, `D` being a retract of a finite sum of pure tensors, then `a` has a
left dual. -/
theorem nonempty_hasLeftDual_of_copairing
    (c : ∀ x y, R.obj ((box.obj x).obj y) ⟶ (box.obj x).obj (y ⊗ a))
    (m : R ⋙ M ⟶ M ⋙ tensorRight a)
    (hc : ∀ x y, M.map (c x y) ≫ (t x (y ⊗ a)).hom ≫ (α_ x y a).inv =
      m.app ((box.obj x).obj y) ≫ (t x y).hom ▷ a)
    (u : (box.obj a).obj (𝟙_ C) ⟶ R.obj D)
    (hu : M.map u ≫ m.app D ≫ ε ▷ a =
      (t a (𝟙_ C)).hom ≫ (ρ_ a).hom ≫ (λ_ a).inv) :
    Nonempty (HasLeftDual a) := by
  choose N f g hfg using fun i => hspan (u ≫ R.map (ι i) ≫ c (p i) (q i))
  refine nonempty_hasLeftDual_of_sum_zigzag (J := Σ i, Fin (N i)) (p := fun j => p j.1)
    (q := fun j => q j.1) (fun j => f j.1 j.2) (fun j => g j.1 j.2)
    (fun j => (t (p j.1) (q j.1)).inv ≫ M.map (π j.1) ≫ ε) ?_
  rw [← cancel_epi (t a (𝟙_ C)).hom, ← hu]
  have hm : ∀ {z w : P} (k : z ⟶ w), M.map (R.map k) ≫ m.app w = m.app z ≫ M.map k ▷ a :=
    fun k => m.naturality k
  have hsplit : m.app D = ∑ i, M.map (R.map (ι i)) ≫ m.app _ ≫ M.map (π i) ▷ a := by
    conv_rhs => enter [2, i]; rw [← hm (π i), ← Functor.map_comp_assoc, ← R.map_comp]
    rw [← Preadditive.sum_comp, ← M.map_sum, ← R.map_sum, hD, R.map_id, M.map_id,
      Category.id_comp]
  rw [hsplit]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm' : m.app ((box.obj (p i)).obj (q i)) = M.map (c (p i) (q i)) ≫
      (t (p i) (q i ⊗ a)).hom ≫ (α_ (p i) (q i) a).inv ≫ (t (p i) (q i)).inv ▷ a := by
    rw [← cancel_mono ((t (p i) (q i)).hom ▷ a), ← hc]
    simp
  have hv := congrArg (fun z => M.map z ≫ (t (p i) (q i ⊗ a)).hom) (hfg i)
  simp only [M.map_sum, Preadditive.sum_comp, ht] at hv
  simp only [Functor.map_comp, Category.assoc] at hv
  rw [hm']
  simp only [Category.assoc]
  rw [reassoc_of% hv, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorHom_def', Category.assoc, Category.assoc,
    associator_inv_naturality_left_assoc]
  simp only [comp_whiskerRight]

/-- If the pure tensor of the unit and `a` factors through the translate by `a` on the left of
an object `D` over the unit, `D` being a retract of a finite sum of pure tensors, then `a` has a
right dual. -/
theorem nonempty_hasRightDual_of_copairing
    (c : ∀ x y, R.obj ((box.obj x).obj y) ⟶ (box.obj (a ⊗ x)).obj y)
    (m : R ⋙ M ⟶ M ⋙ tensorLeft a)
    (hc : ∀ x y, M.map (c x y) ≫ (t (a ⊗ x) y).hom ≫ (α_ a x y).hom =
      m.app ((box.obj x).obj y) ≫ a ◁ (t x y).hom)
    (u : (box.obj (𝟙_ C)).obj a ⟶ R.obj D)
    (hu : M.map u ≫ m.app D ≫ a ◁ ε =
      (t (𝟙_ C) a).hom ≫ (λ_ a).hom ≫ (ρ_ a).inv) :
    Nonempty (HasRightDual a) := by
  choose N f g hfg using fun i => hspan (u ≫ R.map (ι i) ≫ c (p i) (q i))
  refine nonempty_hasRightDual_of_sum_zigzag (J := Σ i, Fin (N i)) (p := fun j => p j.1)
    (q := fun j => q j.1) (fun j => f j.1 j.2) (fun j => g j.1 j.2)
    (fun j => (t (p j.1) (q j.1)).inv ≫ M.map (π j.1) ≫ ε) ?_
  rw [← cancel_epi (t (𝟙_ C) a).hom, ← hu]
  have hm : ∀ {z w : P} (k : z ⟶ w), M.map (R.map k) ≫ m.app w = m.app z ≫ a ◁ M.map k :=
    fun k => m.naturality k
  have hsplit : m.app D = ∑ i, M.map (R.map (ι i)) ≫ m.app _ ≫ a ◁ M.map (π i) := by
    conv_rhs => enter [2, i]; rw [← hm (π i), ← Functor.map_comp_assoc, ← R.map_comp]
    rw [← Preadditive.sum_comp, ← M.map_sum, ← R.map_sum, hD, R.map_id, M.map_id,
      Category.id_comp]
  rw [hsplit]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm' : m.app ((box.obj (p i)).obj (q i)) = M.map (c (p i) (q i)) ≫
      (t (a ⊗ p i) (q i)).hom ≫ (α_ a (p i) (q i)).hom ≫ a ◁ (t (p i) (q i)).inv := by
    rw [← cancel_mono (a ◁ (t (p i) (q i)).hom), ← hc]
    simp
  have hv := congrArg (fun z => M.map z ≫ (t (a ⊗ p i) (q i)).hom) (hfg i)
  simp only [M.map_sum, Preadditive.sum_comp, ht] at hv
  simp only [Functor.map_comp, Category.assoc] at hv
  rw [hm']
  simp only [Category.assoc]
  rw [reassoc_of% hv, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tensorHom_def, Category.assoc, Category.assoc, associator_naturality_right_assoc]
  simp only [whiskerLeft_comp]

end Copairing

section Adjunction

variable {P : Type u'} [Category.{v'} P] [Preadditive P] (box : C ⥤ C ⥤ P) {M : P ⥤ C}
  [M.Additive]
  (t : ∀ p q, M.obj ((box.obj p).obj q) ≅ p ⊗ q)
  (ht : ∀ {x y p q : C} (f : x ⟶ p) (g : y ⟶ q),
    M.map ((box.map f).app y ≫ (box.obj p).map g) ≫ (t p q).hom = (t x y).hom ≫ (f ⊗ₘ g))
  (hspan : ∀ {x y p q : C} (u : (box.obj x).obj y ⟶ (box.obj p).obj q),
    ∃ (n : ℕ) (f : Fin n → (x ⟶ p)) (g : Fin n → (y ⟶ q)),
      u = ∑ i, (box.map (f i)).app y ≫ (box.obj p).map (g i))
  {Δ : C ⥤ P} (adj : M ⊣ Δ) {n : ℕ} {p q : Fin n → C}
  (ι : ∀ i, Δ.obj (𝟙_ C) ⟶ (box.obj (p i)).obj (q i))
  (π : ∀ i, (box.obj (p i)).obj (q i) ⟶ Δ.obj (𝟙_ C))
  (hD : ∑ i, ι i ≫ π i = 𝟙 (Δ.obj (𝟙_ C))) {a : C} (R : P ⥤ P) [R.Additive]

include ht hspan hD

/-- If the right adjoint of the multiplication commutes at the unit with the action of `a` on
the right, compatibly with the counit, then `a` has a left dual. -/
theorem nonempty_hasLeftDual_of_adjunction
    (c : ∀ x y, R.obj ((box.obj x).obj y) ⟶ (box.obj x).obj (y ⊗ a))
    (m : R ⋙ M ⟶ M ⋙ tensorRight a)
    (hc : ∀ x y, M.map (c x y) ≫ (t x (y ⊗ a)).hom ≫ (α_ x y a).inv =
      m.app ((box.obj x).obj y) ≫ (t x y).hom ▷ a)
    (Φ : R.obj (Δ.obj (𝟙_ C)) ≅ Δ.obj (𝟙_ C ⊗ a))
    (hΦ : M.map Φ.hom ≫ adj.counit.app (𝟙_ C ⊗ a) =
      m.app (Δ.obj (𝟙_ C)) ≫ adj.counit.app (𝟙_ C) ▷ a) :
    Nonempty (HasLeftDual a) := by
  refine nonempty_hasLeftDual_of_copairing box M t ht hspan (adj.counit.app (𝟙_ C)) ι π hD R c m
    hc (adj.homEquiv _ _ ((t a (𝟙_ C)).hom ≫ (ρ_ a).hom ≫ (λ_ a).inv) ≫ Φ.inv) ?_
  rw [← hΦ, Functor.map_comp_assoc, ← Functor.map_comp_assoc M Φ.inv, Iso.inv_hom_id, M.map_id,
    Category.id_comp, ← Adjunction.homEquiv_counit]
  exact Equiv.symm_apply_apply _ _

/-- If the right adjoint of the multiplication commutes at the unit with the action of `a` on
the left, compatibly with the counit, then `a` has a right dual. -/
theorem nonempty_hasRightDual_of_adjunction
    (c : ∀ x y, R.obj ((box.obj x).obj y) ⟶ (box.obj (a ⊗ x)).obj y)
    (m : R ⋙ M ⟶ M ⋙ tensorLeft a)
    (hc : ∀ x y, M.map (c x y) ≫ (t (a ⊗ x) y).hom ≫ (α_ a x y).hom =
      m.app ((box.obj x).obj y) ≫ a ◁ (t x y).hom)
    (Φ : R.obj (Δ.obj (𝟙_ C)) ≅ Δ.obj (a ⊗ 𝟙_ C))
    (hΦ : M.map Φ.hom ≫ adj.counit.app (a ⊗ 𝟙_ C) =
      m.app (Δ.obj (𝟙_ C)) ≫ a ◁ adj.counit.app (𝟙_ C)) :
    Nonempty (HasRightDual a) := by
  refine nonempty_hasRightDual_of_copairing box M t ht hspan (adj.counit.app (𝟙_ C)) ι π hD R c m
    hc (adj.homEquiv _ _ ((t (𝟙_ C) a).hom ≫ (λ_ a).hom ≫ (ρ_ a).inv) ≫ Φ.inv) ?_
  rw [← hΦ, Functor.map_comp_assoc, ← Functor.map_comp_assoc M Φ.inv, Iso.inv_hom_id, M.map_id,
    Category.id_comp, ← Adjunction.homEquiv_counit]
  exact Equiv.symm_apply_apply _ _

end Adjunction

end HigherFusion
