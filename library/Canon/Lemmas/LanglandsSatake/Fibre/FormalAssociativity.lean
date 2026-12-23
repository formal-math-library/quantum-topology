/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.MuMonoidal
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# A monoidal structure on cohomology from the pairs of windows

For a monoidal category `C` and a functor `F` to modules let every object have modules of classes
on windows `a ≤ b`, with products of classes on two and three consecutive windows, classes
`F A → cl A 0 b` on the bottom windows and maps `pair` of the classes of `A ⊗ B` to those of the
pair, natural and associative from some gap between the levels on.  Lift `F A` to the other windows
by the pairs with the unit, and suppose that on the bottom windows of the unit on the left the
pairing is the product with the lift of the unit.  If the classes of `A ⊗ B` on a bottom window are
the products of the lifts of `A` and the classes of `B`, then the resulting identifications
`F A ⊗ F B ≅ F (A ⊗ B)` do not depend on the windows and make `F` monoidal: only pairs are used,
the associativity of the pairing for a unit among three objects giving the rest.

## Main definitions

* `LanglandsSatake.PairClasses`: these data.
* `LanglandsSatake.PairClasses.IsLeftNormalised`: the condition on the unit on the left.

## Main results

* `LanglandsSatake.PairClasses.pair_lift`: the pairing of the lifts on any window.
* `LanglandsSatake.PairClasses.exists_prod`: independence of the windows.
* `LanglandsSatake.PairClasses.exists_monoidal`: the monoidal structure with its formula.
* `LanglandsSatake.injective_lift_compl₁₂`: the injectivity of products of injective maps, for
  the injectivity on triples.
-/

noncomputable section

universe u w v v'

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

/-- Over a field a product of classes that is injective on tensors stays so after injective maps
into both factors; so injectivity on triples follows from that on pairs and of the lifts. -/
theorem injective_lift_compl₁₂ {K : Type*} [Field K] {V W V' W' P : Type*} [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] [AddCommGroup P] [Module K P] {b : V →ₗ[K] W →ₗ[K] P} {f : V' →ₗ[K] V}
    {g : W' →ₗ[K] W} (hb : Function.Injective (TensorProduct.lift b)) (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (TensorProduct.lift (b.compl₁₂ f g)) := by
  rw [show TensorProduct.lift (b.compl₁₂ f g) = TensorProduct.lift b ∘ₗ TensorProduct.map f g from
    TensorProduct.ext' fun x y => by simp]
  exact hb.comp (TensorProduct.map_injective_of_flat_flat f g hf hg)

/-- Classes on windows with products, pairings, bottom classes and lifts, satisfying the laws from
some gap between the levels on. -/
structure PairClasses {k : Type u} [CommRing k] {C : Type v'} [Category.{v} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{u} k) where
  /-- The classes of an object on a window. -/
  cl : C → ℕ → ℕ → ModuleCat.{w} k
  /-- The classes of a pair on two consecutive windows. -/
  cl₂ : C → C → ℕ → ℕ → ℕ → ModuleCat.{w} k
  /-- The classes of a triple on three consecutive windows. -/
  cl₃ : C → C → C → ℕ → ℕ → ℕ → ℕ → ModuleCat.{w} k
  /-- The product of classes on consecutive windows. -/
  box (A B : C) (a b c : ℕ) : cl A b c →ₗ[k] cl B a b →ₗ[k] cl₂ A B a b c
  /-- The product of the classes of a pair with those of a third object below. -/
  boxL (A B D : C) (a b c e : ℕ) : cl₂ A B b c e →ₗ[k] cl D a b →ₗ[k] cl₃ A B D a b c e
  /-- The product of classes with those of a pair below. -/
  boxR (A B D : C) (a b c e : ℕ) : cl A c e →ₗ[k] cl₂ B D a b c →ₗ[k] cl₃ A B D a b c e
  box_assoc (A B D : C) (a b c e : ℕ) (x : cl A c e) (y : cl B b c) (z : cl D a b) :
    boxR A B D a b c e x (box B D a b c y z) = boxL A B D a b c e (box A B b c e x y) z
  /-- The pairing. -/
  pair (A B : C) (a b c : ℕ) : cl (A ⊗ B) a c →ₗ[k] cl₂ A B a b c
  /-- The pairing in the upper factor. -/
  pairL (A B D : C) (a b c e : ℕ) : cl₂ (A ⊗ B) D a b e →ₗ[k] cl₃ A B D a b c e
  /-- The pairing in the lower factor. -/
  pairR (A B D : C) (a b c e : ℕ) : cl₂ A (B ⊗ D) a c e →ₗ[k] cl₃ A B D a b c e
  pairL_box (A B D : C) (a b c e : ℕ) (x : cl (A ⊗ B) b e) (z : cl D a b) :
    pairL A B D a b c e (box (A ⊗ B) D a b e x z) = boxL A B D a b c e (pair A B b c e x) z
  pairR_box (A B D : C) (a b c e : ℕ) (x : cl A c e) (z : cl (B ⊗ D) a c) :
    pairR A B D a b c e (box A (B ⊗ D) a c e x z) = boxR A B D a b c e x (pair B D a b c z)
  /-- The action of a map on classes. -/
  map {A B : C} (f : A ⟶ B) (a b : ℕ) : cl A a b →ₗ[k] cl B a b
  /-- The action of two maps on the classes of a pair. -/
  map₂ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (a b c : ℕ) :
    cl₂ A B a b c →ₗ[k] cl₂ A' B' a b c
  map₂_box {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (a b c : ℕ) (x : cl A b c) (y : cl B a b) :
    map₂ f g a b c (box A B a b c x y) = box A' B' a b c (map f b c x) (map g a b y)
  /-- The classes on the bottom windows. -/
  bottom (A : C) (b : ℕ) : F.obj A →ₗ[k] cl A 0 b
  /-- The element of the unit. -/
  unit : F.obj (𝟙_ C)
  unit_bijective : Function.Bijective fun r : k => r • unit
  /-- The lifts to the other windows. -/
  lift (A : C) (b c : ℕ) : F.obj A →ₗ[k] cl A b c
  bottom_natural {A B : C} (f : A ⟶ B) :
    ∃ n, ∀ b, n ≤ b → ∀ x, map f 0 b (bottom A b x) = bottom B b ((F.map f).hom x)
  pair_natural {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ z,
      pair A' B' 0 b c (map (f ⊗ₘ g) 0 c z) = map₂ f g 0 b c (pair A B 0 b c z)
  pair_assoc (A B D : C) : ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e → ∀ z,
    pairL A B D 0 b c e (pair (A ⊗ B) D 0 b e z) =
      pairR A B D 0 b c e (pair A (B ⊗ D) 0 c e (map (α_ A B D).hom 0 e z))
  lift_spec (A : C) : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
    pair A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
      box A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit)
  cancel_box (A : C) : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    Function.Injective fun x => box A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit)
  cancel_boxL (A B : C) : ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
    Function.Injective fun x => boxL A B (𝟙_ C) 0 b c e x (bottom (𝟙_ C) b unit)
  decomposition (A B : C) : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
    Function.Injective (pair A B 0 b c ∘ₗ bottom (A ⊗ B) c) ∧
      Function.Injective (TensorProduct.lift ((box A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) ∧
      LinearMap.range (TensorProduct.lift ((box A B 0 b c).compl₁₂ (lift A b c) (bottom B b))) =
        LinearMap.range (pair A B 0 b c ∘ₗ bottom (A ⊗ B) c)
  triple_injective (A B D : C) : ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
    Function.Injective (TensorProduct.lift ((boxR A B D 0 b c e).compl₁₂ (lift A c e)
      (TensorProduct.lift ((box B D 0 b c).compl₁₂ (lift B b c) (bottom D b)))))

namespace PairClasses

variable {k : Type u} [CommRing k] {C : Type v'} [Category.{v} C] [MonoidalCategory C]
  {F : C ⥤ ModuleCat.{u} k} (S : PairClasses.{u, w} F)

/-- On the bottom windows of the unit on the left the pairing is the product with the lift of the
unit. -/
def IsLeftNormalised : Prop :=
  ∀ A : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
    S.pair (𝟙_ C) A 0 b c (S.bottom (𝟙_ C ⊗ A) c ((F.map (λ_ A).inv).hom x)) =
      S.box (𝟙_ C) A 0 b c (S.lift (𝟙_ C) b c S.unit) (S.bottom A b x)

omit [MonoidalCategory C] in
private theorem map_comp_apply {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A) :
    (F.map g).hom ((F.map f).hom x) = (F.map (f ≫ g)).hom x := by
  rw [F.map_comp]; rfl

/-- The lifts are natural from some gap on. -/
theorem lift_natural {A B : C} (f : A ⟶ B) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      S.map f b c (S.lift A b c x) = S.lift B b c ((F.map f).hom x) := by
  obtain ⟨n₁, h₁⟩ := S.pair_natural f (𝟙 (𝟙_ C))
  obtain ⟨n₂, h₂⟩ := S.lift_spec A
  obtain ⟨n₃, h₃⟩ := S.lift_spec B
  obtain ⟨n₄, h₄⟩ := S.cancel_box B
  obtain ⟨n₅, h₅⟩ := S.bottom_natural (𝟙 (𝟙_ C))
  obtain ⟨n₆, h₆⟩ := S.bottom_natural (f ⊗ₘ 𝟙 (𝟙_ C))
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆, fun b c hb hc x => ?_⟩
  refine h₄ b c (by omega) (by omega) ?_
  change S.box B (𝟙_ C) 0 b c (S.map f b c (S.lift A b c x)) (S.bottom (𝟙_ C) b S.unit) = _
  have e := h₁ b c (by omega) (by omega) (S.bottom _ c ((F.map (ρ_ A).inv).hom x))
  rw [h₆ c (by omega), h₂ b c (by omega) (by omega), S.map₂_box, h₅ b (by omega),
    map_comp_apply, tensorHom_id, ← rightUnitor_inv_naturality, ← map_comp_apply,
    h₃ b c (by omega) (by omega), F.map_id] at e
  exact e.symm

/-- The product of lifts and bottom classes, on tensors. -/
abbrev tensorClasses (A B : C) (b c : ℕ) : F.obj A ⊗[k] F.obj B →ₗ[k] S.cl₂ A B 0 b c :=
  TensorProduct.lift ((S.box A B 0 b c).compl₁₂ (S.lift A b c) (S.bottom B b))

/-- An element of `F (A ⊗ B)` whose class on a window is that of a tensor. -/
def IsProduct (A B : C) (b c : ℕ) (t : F.obj A ⊗[k] F.obj B) (w : F.obj (A ⊗ B)) : Prop :=
  S.pair A B 0 b c (S.bottom (A ⊗ B) c w) = S.tensorClasses A B b c t

/-- **The pairing of the lift of a product** to any window is the product of the lifts. -/
theorem pair_lift (A B : C) : ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
    ∀ (x : F.obj A) (y : F.obj B) (w : F.obj (A ⊗ B)), S.IsProduct A B c e (x ⊗ₜ y) w →
      S.pair A B b c e (S.lift (A ⊗ B) b e w) =
        S.box A B b c e (S.lift A c e x) (S.lift B b c y) := by
  obtain ⟨n₁, h₁⟩ := S.pair_assoc A B (𝟙_ C)
  obtain ⟨n₂, h₂⟩ := S.lift_spec (A ⊗ B)
  obtain ⟨n₃, h₃⟩ := S.lift_spec B
  obtain ⟨n₄, h₄⟩ := S.cancel_boxL A B
  obtain ⟨n₅, h₅⟩ := S.pair_natural (𝟙 A) (ρ_ B).inv
  obtain ⟨n₆, h₆⟩ := S.bottom_natural (α_ A B (𝟙_ C)).hom
  obtain ⟨n₇, h₇⟩ := S.bottom_natural (𝟙 A ⊗ₘ (ρ_ B).inv)
  obtain ⟨n₈, h₈⟩ := S.bottom_natural (ρ_ B).inv
  obtain ⟨n₉, h₉⟩ := S.lift_natural (𝟙 A)
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈ + n₉, fun b c e hb hc he x y w hw => ?_⟩
  refine h₄ b c e (by omega) (by omega) (by omega) ?_
  have hα : (ρ_ (A ⊗ B)).inv ≫ (α_ A B (𝟙_ C)).hom = 𝟙 A ⊗ₘ (ρ_ B).inv := by
    rw [id_tensorHom]
    monoidal
  have e₁ := h₁ b c e (by omega) (by omega) (by omega)
    (S.bottom _ e ((F.map (ρ_ (A ⊗ B)).inv).hom w))
  rw [h₂ b e (by omega) (by omega), S.pairL_box, h₆ e (by omega), map_comp_apply, hα,
    ← h₇ e (by omega), h₅ c e (by omega) (by omega), show _ = _ from hw, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply, S.map₂_box, S.pairR_box, h₈ c (by omega),
    h₉ c e (by omega) (by omega), F.map_id, h₃ b c (by omega) (by omega), S.box_assoc] at e₁
  exact e₁

/-- The trilinear product of lifts and bottom classes. -/
abbrev tripleClasses (A B D : C) (b c e : ℕ) :
    F.obj A ⊗[k] (F.obj B ⊗[k] F.obj D) →ₗ[k] S.cl₃ A B D 0 b c e :=
  TensorProduct.lift ((S.boxR A B D 0 b c e).compl₁₂ (S.lift A c e) (S.tensorClasses B D b c))

/-- The element of the unit as an equivalence from the scalars. -/
def unitEquiv : k ≃ₗ[k] F.obj (𝟙_ C) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ S.unit) S.unit_bijective

theorem unitEquiv_one : S.unitEquiv 1 = S.unit :=
  one_smul k S.unit

/-- Tensoring with the element of the unit is an equivalence. -/
def unitTmulEquiv (M : Type*) [AddCommGroup M] [Module k M] : M ≃ₗ[k] F.obj (𝟙_ C) ⊗[k] M :=
  (TensorProduct.lid k M).symm ≪≫ₗ S.unitEquiv.rTensor M

theorem unitTmulEquiv_apply (M : Type*) [AddCommGroup M] [Module k M] (m : M) :
    S.unitTmulEquiv M m = S.unit ⊗ₜ m := by
  simp [unitTmulEquiv, unitEquiv_one]

/-- Two bottom windows with the same upper level give the same tensor, by the unit in the
middle. -/
theorem product_unique_of_upper (hleft : S.IsLeftNormalised) (A B : C) :
    ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
    ∀ t t' w, S.IsProduct A B b e t w → S.IsProduct A B c e t' w → t = t' := by
  obtain ⟨n₁, h₁⟩ := S.pair_assoc A (𝟙_ C) B
  obtain ⟨n₂, h₂⟩ := S.pair_lift A (𝟙_ C)
  obtain ⟨n₃, h₃⟩ := S.triple_injective A (𝟙_ C) B
  obtain ⟨n₄, h₄⟩ := S.lift_spec A
  obtain ⟨n₅, h₅⟩ := hleft B
  obtain ⟨n₆, h₆⟩ := S.pair_natural (ρ_ A).inv (𝟙 B)
  obtain ⟨n₇, h₇⟩ := S.pair_natural (𝟙 A) (λ_ B).inv
  obtain ⟨n₈, h₈⟩ := S.lift_natural (ρ_ A).inv
  obtain ⟨n₉, h₉⟩ := S.lift_natural (𝟙 A)
  obtain ⟨m₁, g₁⟩ := S.bottom_natural (𝟙 B)
  obtain ⟨m₂, g₂⟩ := S.bottom_natural (λ_ B).inv
  obtain ⟨m₃, g₃⟩ := S.bottom_natural ((ρ_ A).inv ⊗ₘ 𝟙 B)
  obtain ⟨m₄, g₄⟩ := S.bottom_natural (𝟙 A ⊗ₘ (λ_ B).inv)
  obtain ⟨m₅, g₅⟩ := S.bottom_natural (α_ A (𝟙_ C) B).hom
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈ + n₉ + m₁ + m₂ + m₃ + m₄ + m₅,
    fun b c e hb hc he t t' w ht ht' => ?_⟩
  let φ : F.obj A ⊗[k] F.obj B →ₗ[k] F.obj A ⊗[k] (F.obj (𝟙_ C) ⊗[k] F.obj B) :=
    ((S.unitTmulEquiv (F.obj B)).lTensor (F.obj A)).toLinearMap
  have hφ : Function.Injective φ := ((S.unitTmulEquiv (F.obj B)).lTensor (F.obj A)).injective
  refine hφ (h₃ b c e (by omega) (by omega) (by omega) ?_)
  change S.tripleClasses A (𝟙_ C) B b c e _ = S.tripleClasses A (𝟙_ C) B b c e _
  have hL : ∀ s, S.pairL A (𝟙_ C) B 0 b c e (S.map₂ (ρ_ A).inv (𝟙 B) 0 b e
      (S.tensorClasses A B b e s)) = S.tripleClasses A (𝟙_ C) B b c e (φ s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' h h' => simp only [map_add, h, h']
    | tmul x y =>
      rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, S.map₂_box,
        h₈ b e (by omega) (by omega), g₁ b (by omega), S.pairL_box,
        h₂ b c e (by omega) (by omega) (by omega) x S.unit _
          ((h₄ c e (by omega) (by omega) x).trans (by simp)),
        ← S.box_assoc, F.map_id]
      simp [φ, unitTmulEquiv_apply]
  have hR : ∀ s, S.pairR A (𝟙_ C) B 0 b c e (S.map₂ (𝟙 A) (λ_ B).inv 0 c e
      (S.tensorClasses A B c e s)) = S.tripleClasses A (𝟙_ C) B b c e (φ s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' h h' => simp only [map_add, h, h']
    | tmul x y =>
      rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, S.map₂_box,
        h₉ c e (by omega) (by omega), g₂ c (by omega), S.pairR_box,
        h₅ b c (by omega) (by omega), F.map_id]
      simp [φ, unitTmulEquiv_apply]
  rw [← hL, ← hR, ← ht, ← ht', ← h₆ b e (by omega) (by omega), ← h₇ c e (by omega) (by omega),
    g₃ e (by omega), g₄ e (by omega), h₁ b c e (by omega) (by omega) (by omega),
    g₅ e (by omega), map_comp_apply]
  congr 6
  simp only [tensorHom_id, id_tensorHom]
  monoidal

/-- The bottom windows of two consecutive gaps give the same tensor, by the unit on the left. -/
theorem product_unique_of_lower (hleft : S.IsLeftNormalised) (A B : C) :
    ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
    ∀ t t' w, S.IsProduct A B b e t w → S.IsProduct A B b c t' w → t = t' := by
  obtain ⟨n₁, h₁⟩ := S.pair_assoc (𝟙_ C) A B
  obtain ⟨n₂, h₂⟩ := S.pair_lift (𝟙_ C) A
  obtain ⟨n₃, h₃⟩ := S.triple_injective (𝟙_ C) A B
  obtain ⟨n₄, h₄⟩ := hleft A
  obtain ⟨n₅, h₅⟩ := hleft (A ⊗ B)
  obtain ⟨n₆, h₆⟩ := S.pair_natural (λ_ A).inv (𝟙 B)
  obtain ⟨n₇, h₇⟩ := S.lift_natural (λ_ A).inv
  obtain ⟨m₁, g₁⟩ := S.bottom_natural (𝟙 B)
  obtain ⟨m₂, g₂⟩ := S.bottom_natural ((λ_ A).inv ⊗ₘ 𝟙 B)
  obtain ⟨m₃, g₃⟩ := S.bottom_natural (α_ (𝟙_ C) A B).hom
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + m₁ + m₂ + m₃,
    fun b c e hb hc he t t' w ht ht' => ?_⟩
  refine (S.unitTmulEquiv _).injective (h₃ b c e (by omega) (by omega) (by omega) ?_)
  change S.tripleClasses (𝟙_ C) A B b c e _ = S.tripleClasses (𝟙_ C) A B b c e _
  have hL : ∀ s, S.pairL (𝟙_ C) A B 0 b c e (S.map₂ (λ_ A).inv (𝟙 B) 0 b e
      (S.tensorClasses A B b e s)) = S.tripleClasses (𝟙_ C) A B b c e (S.unitTmulEquiv _ s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' h h' => simp only [map_add, h, h']
    | tmul x y =>
      rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, S.map₂_box,
        h₇ b e (by omega) (by omega), g₁ b (by omega), S.pairL_box,
        h₂ b c e (by omega) (by omega) (by omega) S.unit x _
          ((h₄ c e (by omega) (by omega) x).trans (by simp)),
        ← S.box_assoc, F.map_id]
      simp [unitTmulEquiv_apply]
  rw [← hL, ← ht, ← h₆ b e (by omega) (by omega), g₂ e (by omega),
    h₁ b c e (by omega) (by omega) (by omega), g₃ e (by omega), map_comp_apply,
    show ((λ_ A).inv ⊗ₘ 𝟙 B) ≫ (α_ (𝟙_ C) A B).hom = (λ_ (A ⊗ B)).inv by
      rw [tensorHom_id]; monoidal,
    h₅ c e (by omega) (by omega), S.pairR_box, show _ = _ from ht']
  simp [unitTmulEquiv_apply]

/-- **The products do not depend on the windows**: one linear equivalence gives them all. -/
theorem exists_prod (hleft : S.IsLeftNormalised) (A B : C) :
    ∃ e : F.obj A ⊗[k] F.obj B ≃ₗ[k] F.obj (A ⊗ B),
      ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ t, S.IsProduct A B b c t (e t) := by
  obtain ⟨n₁, h₁⟩ := S.product_unique_of_upper hleft A B
  obtain ⟨n₂, h₂⟩ := S.product_unique_of_lower hleft A B
  obtain ⟨n₃, h₃⟩ := S.decomposition A B
  let n := n₁ + n₂ + n₃
  let E (b c : ℕ) (hb : n ≤ b) (hc : b + n ≤ c) : F.obj A ⊗[k] F.obj B ≃ₗ[k] F.obj (A ⊗ B) :=
    have h := h₃ b c (by omega) (by omega)
    (LinearEquiv.ofInjective _ h.2.1).trans ((LinearEquiv.ofEq _ _ h.2.2).trans
      (LinearEquiv.ofInjective _ h.1).symm)
  have hE : ∀ b c hb hc t, S.IsProduct A B b c t (E b c hb hc t) := fun b c hb hc t =>
    LinearEquiv.ofInjective_symm_apply _ (h := (h₃ b c (by omega) (by omega)).1) _
  have upper : ∀ b c e (hb : n ≤ b) (hc : b + n ≤ c) (he : c + n ≤ e),
      E b e hb (by omega) = E c e (by omega) he := fun b c e hb hc he =>
    LinearEquiv.ext fun t => by
      obtain ⟨t', ht'⟩ := (E c e (by omega) he).surjective (E b e hb (by omega) t)
      obtain rfl := h₁ b c e (by omega) (by omega) (by omega) t t' _ (hE b e hb (by omega) t)
        (ht' ▸ hE c e (by omega) he t')
      exact ht'.symm
  have lower : ∀ b c e (hb : n ≤ b) (hc : b + n ≤ c) (he : c + n ≤ e),
      E b e hb (by omega) = E b c hb hc := fun b c e hb hc he => LinearEquiv.ext fun t => by
    obtain ⟨t', ht'⟩ := (E b c hb hc).surjective (E b e hb (by omega) t)
    obtain rfl := h₂ b c e (by omega) (by omega) (by omega) t t' _ (hE b e hb (by omega) t)
      (ht' ▸ hE b c hb hc t')
    exact ht'.symm
  refine ⟨E n (n + n) le_rfl le_rfl, n, fun b c hb hc t => ?_⟩
  let m := b + c + n + n
  let M := m + m + n + n
  rw [show E n (n + n) le_rfl le_rfl = E b c hb hc by
    rw [← lower n (n + n) M le_rfl le_rfl (by omega), upper n m M le_rfl (by omega) (by omega),
      ← upper b m M hb (by omega) (by omega), lower b c M hb hc (by omega)]]
  exact hE b c hb hc t

/-- Two elements of a product with one class on the windows are equal. -/
theorem IsProduct.eq {A B : C} {b c : ℕ} {t : F.obj A ⊗[k] F.obj B} {w w' : F.obj (A ⊗ B)}
    (h : Function.Injective (S.pair A B 0 b c ∘ₗ S.bottom (A ⊗ B) c))
    (hw : S.IsProduct A B b c t w) (hw' : S.IsProduct A B b c t w') : w = w' :=
  h (hw.trans hw'.symm)

/-- **The monoidal structure**: on every pair of windows from some gap on its product has the
class of the product of the lift and the bottom class, and its unit is the element of the unit. -/
theorem exists_monoidal (hleft : S.IsLeftNormalised) :
    ∃ M : F.Monoidal, M.toLaxMonoidal.ε.hom (1 : k) = S.unit ∧
      ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ (x : F.obj A) (y : F.obj B),
        S.pair A B 0 b c (S.bottom (A ⊗ B) c ((M.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
          S.box A B 0 b c (S.lift A b c x) (S.bottom B b y) := by
  choose μ hμ using fun A B : C => S.exists_prod hleft A B
  let ε := S.unitEquiv
  have hε : ε 1 = S.unit := S.unitEquiv_one
  have natural : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (x : F.obj A) (y : F.obj B),
      (F.map (f ⊗ₘ g)).hom (μ A B (x ⊗ₜ y)) = μ A' B' ((F.map f).hom x ⊗ₜ (F.map g).hom y) := by
    intro A A' B B' f g x y
    obtain ⟨n₁, h₁⟩ := hμ A B
    obtain ⟨n₂, h₂⟩ := hμ A' B'
    obtain ⟨n₃, h₃⟩ := S.decomposition A' B'
    obtain ⟨n₄, h₄⟩ := S.pair_natural f g
    obtain ⟨n₅, h₅⟩ := S.bottom_natural (f ⊗ₘ g)
    obtain ⟨n₆, h₆⟩ := S.lift_natural f
    obtain ⟨n₇, h₇⟩ := S.bottom_natural g
    let n := n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇
    refine IsProduct.eq S (h₃ n (n + n) (by omega) (by omega)).1 ?_
      (h₂ n (n + n) (by omega) (by omega) _)
    change S.pair A' B' 0 n (n + n) _ = _
    rw [← h₅ (n + n) (by omega), h₄ n (n + n) (by omega) (by omega),
      show _ = _ from h₁ n (n + n) (by omega) (by omega) (x ⊗ₜ y), TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, S.map₂_box, h₆ n (n + n) (by omega) (by omega), h₇ n (by omega)]
    rfl
  obtain ⟨M, hM, hMε⟩ := exists_monoidal_of_transports μ ε
    (fun {A A'} f B x y => by simpa [tensorHom_id] using natural f (𝟙 B) x y)
    (fun A {B B'} g x y => by simpa [id_tensorHom] using natural (𝟙 A) g x y)
    (fun A B D x y z => by
      obtain ⟨n₁, h₁⟩ := S.pair_assoc A B D
      obtain ⟨n₂, h₂⟩ := hμ A B
      obtain ⟨n₃, h₃⟩ := hμ (A ⊗ B) D
      obtain ⟨n₄, h₄⟩ := hμ B D
      obtain ⟨n₅, h₅⟩ := hμ A (B ⊗ D)
      obtain ⟨n₆, h₆⟩ := S.bottom_natural (α_ A B D).hom
      obtain ⟨n₇, h₇⟩ := S.pair_lift A B
      obtain ⟨n₈, h₈⟩ := S.triple_injective A B D
      let n := n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈
      obtain ⟨t, ht⟩ := (μ A (B ⊗ D)).surjective
        ((F.map (α_ A B D).hom).hom (μ (A ⊗ B) D (μ A B (x ⊗ₜ y) ⊗ₜ z)))
      rw [← ht]
      congr 1
      obtain ⟨t', rfl⟩ := ((μ B D).lTensor (F.obj A)).surjective t
      suffices t' = x ⊗ₜ (y ⊗ₜ z) by subst this; simp
      refine h₈ n (n + n) (n + n + n) (by omega) (by omega) (by omega) ?_
      change S.tripleClasses A B D n (n + n) (n + n + n) _ = _
      have hR : ∀ s, S.pairR A B D 0 n (n + n) (n + n + n) (S.tensorClasses A (B ⊗ D) (n + n)
          (n + n + n) ((μ B D).lTensor (F.obj A) s)) =
          S.tripleClasses A B D n (n + n) (n + n + n) s := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s s' h h' => simp only [map_add, h, h']
        | tmul a p =>
          rw [LinearEquiv.lTensor_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
            S.pairR_box, show _ = _ from h₄ n (n + n) (by omega) (by omega) p]
          rfl
      rw [← hR, ← show _ = _ from h₅ (n + n) (n + n + n) (by omega) (by omega) _, ht,
        ← h₆ (n + n + n) (by omega), ← h₁ n (n + n) (n + n + n) (by omega) (by omega) (by omega),
        show _ = _ from h₃ n (n + n + n) (by omega) (by omega) (μ A B (x ⊗ₜ y) ⊗ₜ z),
        TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, S.pairL_box,
        h₇ n (n + n) (n + n + n) (by omega) (by omega) (by omega) x y _
          (h₂ (n + n) (n + n + n) (by omega) (by omega) _), ← S.box_assoc]
      rfl)
    (fun A x => by
      rw [hε]
      obtain ⟨n₁, h₁⟩ := hμ (𝟙_ C) A
      obtain ⟨n₂, h₂⟩ := S.decomposition (𝟙_ C) A
      obtain ⟨n₃, h₃⟩ := hleft A
      let n := n₁ + n₂ + n₃
      rw [show μ (𝟙_ C) A (S.unit ⊗ₜ x) = (F.map (λ_ A).inv).hom x from
        IsProduct.eq S (h₂ n (n + n) (by omega) (by omega)).1
          (h₁ n (n + n) (by omega) (by omega) _)
          ((h₃ n (n + n) (by omega) (by omega) x).trans (by simp)),
        map_comp_apply, Iso.inv_hom_id, F.map_id]
      rfl)
    (fun A x => by
      rw [hε]
      obtain ⟨n₁, h₁⟩ := hμ A (𝟙_ C)
      obtain ⟨n₂, h₂⟩ := S.decomposition A (𝟙_ C)
      obtain ⟨n₃, h₃⟩ := S.lift_spec A
      let n := n₁ + n₂ + n₃
      rw [show μ A (𝟙_ C) (x ⊗ₜ S.unit) = (F.map (ρ_ A).inv).hom x from
        IsProduct.eq S (h₂ n (n + n) (by omega) (by omega)).1
          (h₁ n (n + n) (by omega) (by omega) _)
          ((h₃ n (n + n) (by omega) (by omega) x).trans (by simp)),
        map_comp_apply, Iso.inv_hom_id, F.map_id]
      rfl)
  refine ⟨M, hMε.trans hε, fun A B => ?_⟩
  obtain ⟨n, hn⟩ := hμ A B
  exact ⟨n, fun b c hb hc x y =>
    (congrArg (fun w => S.pair A B 0 b c (S.bottom (A ⊗ B) c w)) (hM A B x y)).trans
      ((hn b c hb hc (x ⊗ₜ y)).trans (by simp))⟩

end PairClasses

end LanglandsSatake

end
