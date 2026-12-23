/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homology.ExtExternalProduct
import Canon.Lemmas.Homology.ExtInterchange
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Classes that factor through objects of a property

The sums of composites of classes through objects with a property `P` form a subgroup of every
group of extensions. External products of such sums are sums of composites through external
products of the objects.

## Main definitions

* `ExtExternal.through`: the sums of composites through objects of `P`.

## Main results

* `ExtExternal.comp_eq_zero_of_mem_through`, `ExtExternal.comp_shift_map_comp_eq_zero`: maps that
  kill the objects kill these sums.
* `ExtExternal.mem_through_of_sum_source`, `ExtExternal.mem_through_of_sum_target`: finite sums.
* `ExtExternal.pairing_mem_through`, `ExtExternal.comp_mem_through_of_product`: external products.
-/

universe w w₁ w₂ w₃ t v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian

noncomputable section

namespace ExtExternal

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w₁} C₁]

/-- The sums of composites of two classes through objects of `P`. -/
def through (P : ObjectProperty C₁) (X Y : C₁) (n : ℕ) : AddSubgroup (Ext.{w₁} X Y n) :=
  AddSubgroup.closure {c | ∃ (A : C₁) (p q : ℕ) (h : p + q = n) (a : Ext.{w₁} X A p)
    (b : Ext.{w₁} A Y q), P A ∧ a.comp b h = c}

variable {P : ObjectProperty C₁}

/-- A composite through an object of `P`. -/
theorem comp_mem_through {A X Y : C₁} (hA : P A) {p q n : ℕ} (h : p + q = n) (a : Ext.{w₁} X A p)
    (b : Ext.{w₁} A Y q) : a.comp b h ∈ through P X Y n :=
  AddSubgroup.subset_closure ⟨A, p, q, h, a, b, hA, rfl⟩

/-- Classes that factor still do after precomposition. -/
theorem precomp_mem_through {X Y T : C₁} {p q n : ℕ} (h : p + q = n) (e : Ext.{w₁} X Y p)
    {c : Ext.{w₁} Y T q} (hc : c ∈ through P Y T q) : e.comp c h ∈ through P X T n := by
  induction hc using AddSubgroup.closure_induction with
  | zero => rw [Ext.comp_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Ext.comp_add]; exact add_mem hx hy
  | neg x _ hx => rw [Ext.comp_neg]; exact neg_mem hx
  | mem x hx =>
    obtain ⟨A, p', q', hpq, a, b, hA, rfl⟩ := hx
    rw [← Ext.comp_assoc e a b rfl hpq (by omega)]
    exact comp_mem_through hA _ _ _

/-- Classes that factor still do after postcomposition. -/
theorem postcomp_mem_through {X Y T : C₁} {p q n : ℕ} (h : p + q = n) {c : Ext.{w₁} X Y p}
    (hc : c ∈ through P X Y p) (e : Ext.{w₁} Y T q) : c.comp e h ∈ through P X T n := by
  induction hc using AddSubgroup.closure_induction with
  | zero => rw [Ext.zero_comp]; exact zero_mem _
  | add x y _ _ hx hy => rw [Ext.add_comp]; exact add_mem hx hy
  | neg x _ hx => rw [Ext.neg_comp]; exact neg_mem hx
  | mem x hx =>
    obtain ⟨A, p', q', hpq, a, b, hA, rfl⟩ := hx
    rw [Ext.comp_assoc a b e hpq rfl (by omega)]
    exact comp_mem_through hA _ _ _

/-- Classes out of a finite sum factor when those out of the summands do. -/
theorem mem_through_of_sum_source {ι : Type*} {s : Finset ι} {X Y : C₁} {A : ι → C₁}
    {r : ∀ n, X ⟶ A n} {i : ∀ n, A n ⟶ X} (h : ∑ n ∈ s, r n ≫ i n = 𝟙 X) {q : ℕ}
    {y : Ext.{w₁} X Y q} (hy : ∀ n, (Ext.mk₀ (i n)).comp y (zero_add q) ∈ through P (A n) Y q) :
    y ∈ through P X Y q := by
  have key : ∑ n ∈ s, (Ext.mk₀ (r n)).comp ((Ext.mk₀ (i n)).comp y (zero_add q)) (zero_add q) =
      y := by
    conv_rhs => rw [← Ext.mk₀_id_comp y, ← h, ← Finset.sum_coe_sort s, Ext.mk₀_sum, Ext.sum_comp]
    simp [← Finset.sum_coe_sort s]
  exact key ▸ sum_mem fun n _ => precomp_mem_through _ _ (hy n)

/-- Classes to a finite sum factor when those to the summands do. -/
theorem mem_through_of_sum_target {ι : Type*} {s : Finset ι} {X Y : C₁} {A : ι → C₁}
    {r : ∀ n, Y ⟶ A n} {i : ∀ n, A n ⟶ Y} (h : ∑ n ∈ s, r n ≫ i n = 𝟙 Y) {q : ℕ}
    {y : Ext.{w₁} X Y q} (hy : ∀ n, y.comp (Ext.mk₀ (r n)) (add_zero q) ∈ through P X (A n) q) :
    y ∈ through P X Y q := by
  have key : ∑ n ∈ s, (y.comp (Ext.mk₀ (r n)) (add_zero q)).comp (Ext.mk₀ (i n)) (add_zero q) =
      y := by
    conv_rhs => rw [← Ext.comp_mk₀_id y, ← h, ← Finset.sum_coe_sort s, Ext.mk₀_sum, Ext.comp_sum]
    simp [← Finset.sum_coe_sort s]
  exact key ▸ sum_mem fun n _ => postcomp_mem_through _ (hy n) _

section Derived

variable [HasDerivedCategory.{w} C₁] {E T : C₁} {K O : DerivedCategory C₁}
  {κ : (DerivedCategory.singleFunctor C₁ 0).obj E ⟶ K}
  (hP : ∀ A, P A → ∀ i : ℤ, Function.Surjective
    fun g : K ⟶ ((DerivedCategory.singleFunctor C₁ 0).obj A)⟦i⟧ => κ ≫ g)
  (hT : ∀ i : ℤ, Function.Bijective
    fun g : K ⟶ ((DerivedCategory.singleFunctor C₁ 0).obj T)⟦i⟧ => κ ≫ g)
  {a : ℤ} {z : O ⟶ K⟦a⟧}
  (hz : ∀ A, P A → ∀ (i : ℤ) (g : K ⟶ ((DerivedCategory.singleFunctor C₁ 0).obj A)⟦i⟧),
    z ≫ g⟦a⟧' = 0)

include hP hT hz in
/-- **A map that kills the maps to the shifts of some objects** kills what factors through them. -/
theorem comp_eq_zero_of_mem_through {r : ℕ} {c : Ext.{w₁} E T r} (hc : c ∈ through P E T r)
    (g : K ⟶ ((DerivedCategory.singleFunctor C₁ 0).obj T)⟦(r : ℤ)⟧) (hg : κ ≫ g = c.hom) :
    z ≫ g⟦a⟧' = 0 := by
  induction hc using AddSubgroup.closure_induction generalizing g with
  | zero =>
    obtain rfl : g = 0 := (hT _).1 (hg.trans (by simp))
    simp
  | add x y _ _ hx hy =>
    obtain ⟨g₁, hg₁⟩ := (hT _).2 x.hom
    obtain ⟨g₂, hg₂⟩ := (hT _).2 y.hom
    obtain rfl : g = g₁ + g₂ := (hT _).1 (hg.trans (by simp_all))
    rw [Functor.map_add, Preadditive.comp_add, hx g₁ hg₁, hy g₂ hg₂, add_zero]
  | neg x _ hx =>
    obtain ⟨g₁, hg₁⟩ := (hT _).2 x.hom
    obtain rfl : g = -g₁ := (hT _).1 (hg.trans (by simp_all [Ext.neg_hom]))
    rw [Functor.map_neg, Preadditive.comp_neg, hx g₁ hg₁, neg_zero]
  | mem x hx =>
    obtain ⟨A, p, q, hpq, x₁, x₂, hA, rfl⟩ := hx
    obtain ⟨g₁, hg₁⟩ := hP A hA _ x₁.hom
    dsimp only at hg₁
    obtain rfl : g = ShiftedHom.comp g₁ x₂.hom (by omega) :=
      (hT _).1 (hg.trans ((Ext.comp_hom x₁ x₂ hpq).trans (by
        rw [← hg₁]
        simp [ShiftedHom.comp])))
    simp only [ShiftedHom.comp, Functor.map_comp]
    rw [reassoc_of% hz A hA _ g₁, zero_comp]

include hP hT hz in
/-- **A map that kills the maps to the shifts of some objects** dies in a complex whose maps to `T`
become sums of composites through these objects. -/
theorem comp_shift_map_comp_eq_zero {E₁ : C₁} {K₁ : DerivedCategory C₁} {f : E ⟶ E₁} {r : K ⟶ K₁}
    {κ₁ : (DerivedCategory.singleFunctor C₁ 0).obj E₁ ⟶ K₁}
    (hr : κ ≫ r = (DerivedCategory.singleFunctor C₁ 0).map f ≫ κ₁)
    (hf : ∀ (n : ℕ) (y : Ext.{w₁} E₁ T n), (Ext.mk₀ f).comp y (zero_add n) ∈ through P E T n)
    {m : ℤ} (g : K₁⟦a⟧ ⟶ ((DerivedCategory.singleFunctor C₁ 0).obj T)⟦m⟧) :
    (z ≫ r⟦a⟧' ) ≫ g = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + a := ⟨m - a, by omega⟩
  obtain ⟨β, hβ⟩ := (shiftFunctor (DerivedCategory C₁) a).map_surjective
    (g ≫ (shiftFunctorAdd' (DerivedCategory C₁) j a _ rfl).hom.app _)
  rw [← cancel_mono ((shiftFunctorAdd' (DerivedCategory C₁) j a _ rfl).hom.app _), zero_comp,
    Category.assoc, ← hβ, Category.assoc, ← Functor.map_comp]
  rcases lt_or_ge j 0 with hj | hj
  · have := (DerivedCategory.TStructure.t (C := C₁)).isGE_shift
      ((DerivedCategory.singleFunctor C₁ 0).obj T) 0 j (-j) (by omega)
    obtain h : r ≫ β = 0 := (hT j).1 ((DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ 0 (-j)
      (by omega) inferInstance this).trans comp_zero.symm)
    rw [h, Functor.map_zero, comp_zero]
  · lift j to ℕ using hj
    obtain ⟨y, hy⟩ := Ext.homEquiv.surjective (κ₁ ≫ β)
    refine comp_eq_zero_of_mem_through hP hT hz (hf j y) _ ?_
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
    change _ = _ ≫ Ext.homEquiv y
    rw [hy, reassoc_of% hr]

end Derived

variable {k : Type t} [Field k] [Linear k C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w₂} C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D]
  [HasExt.{w₃} D] (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  [EnoughInjectives C₁] [EnoughInjectives C₂] {X X' : C₁} {Y Y' : C₂} {p q n : ℕ}
  (h : p + q = n)

/-- The external product of two composites is the composite of the external products, up to
sign. -/
theorem pairing_comp {A : C₁} {A' : C₂} {p₁ p₂ q₁ q₂ l m : ℕ} (hp : p₁ + p₂ = p)
    (hq : q₁ + q₂ = q) (hl : p₁ + q₁ = l) (hm : p₂ + q₂ = m) (a : Ext.{w₁} X A p₁)
    (b : Ext.{w₁} A X' p₂) (a' : Ext.{w₂} Y A' q₁) (b' : Ext.{w₂} A' Y' q₂) :
    pairing (k := k) B h (a.comp b hp) (a'.comp b' hq) =
      (-1 : ℤ) ^ (p₂ * q₁) • (pairing (k := k) B hl a a').comp (pairing (k := k) B hm b b')
        (by omega) := by
  have key := interchange B (n := p₂ + q₁) rfl b a'
  simp only [pairing_apply, Ext.mapExactFunctor_comp]
  rw [Ext.comp_assoc _ _ _ hp rfl (by omega), ← Ext.comp_assoc _ _ _ rfl hq (by omega), key,
    zsmul_comp, comp_zsmul, Ext.comp_assoc _ _ _ _ hm (by omega), ← Ext.comp_assoc _ _ _ hl _ _]
  omega

variable {Q : ObjectProperty C₂} {R : ObjectProperty D}

/-- **External products of classes that factor** factor through external products. -/
theorem pairing_mem_through (hR : ∀ A A', P A → Q A' → R ((B.obj A).obj A'))
    {a : Ext.{w₁} X X' p} (ha : a ∈ through P X X' p) {b : Ext.{w₂} Y Y' q}
    (hb : b ∈ through Q Y Y' q) : pairing (k := k) B h a b ∈
      through R ((B.obj X).obj Y) ((B.obj X').obj Y') n := by
  induction ha using AddSubgroup.closure_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mem x hx =>
    obtain ⟨A, p₁, p₂, hp, x₁, x₂, hA, rfl⟩ := hx
    induction hb using AddSubgroup.closure_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
    | mem y hy =>
      obtain ⟨A', q₁, q₂, hq, y₁, y₂, hA', rfl⟩ := hy
      rw [pairing_comp (k := k) B h hp hq rfl rfl]
      exact zsmul_mem (comp_mem_through (hR A A' hA hA') _ _ _) _

/-- **The classes that factor after restriction**, for an external product with a Künneth formula:
if `f` and `g` carry the extensions of two objects to classes that factor, so does their external
product. -/
theorem comp_mem_through_of_product {X₁ : C₁} {Y₁ : C₂} (f : X₁ ⟶ X) (g : Y₁ ⟶ Y)
    (hR : ∀ A A', P A → Q A' → R ((B.obj A).obj A'))
    (hf : ∀ (p : ℕ) (a : Ext.{w₁} X X' p), (Ext.mk₀ f).comp a (zero_add p) ∈ through P X₁ X' p)
    (hg : ∀ (q : ℕ) (b : Ext.{w₂} Y Y' q), (Ext.mk₀ g).comp b (zero_add q) ∈ through Q Y₁ Y' q)
    (hB : Function.Surjective (product (k := k) B X' Y Y' X n))
    (c : Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n) :
    (Ext.mk₀ ((B.map f).app Y₁ ≫ (B.obj X).map g)).comp c (zero_add n) ∈
      through R ((B.obj X₁).obj Y₁) ((B.obj X').obj Y') n := by
  obtain ⟨x, rfl⟩ := hB c
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, Ext.comp_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add, Ext.comp_add]; exact add_mem hx hy
  | of pq x =>
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, Ext.comp_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, map_add, Ext.comp_add]; exact add_mem hx hy
    | tmul a b =>
      have h₀ : pairing (k := k) B (zero_add 0) (Ext.mk₀ f) (Ext.mk₀ g) =
          Ext.mk₀ ((B.map f).app Y₁ ≫ (B.obj X).map g) := by
        rw [pairing_apply, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
        rfl
      have h := pairing_comp (k := k) B pq.2 (zero_add _) (zero_add _) (zero_add 0) pq.2
        (Ext.mk₀ f) a (Ext.mk₀ g) b
      rw [mul_zero, pow_zero, one_smul, h₀] at h
      rw [← DirectSum.lof_eq_of k, product_lof]
      exact h ▸ pairing_mem_through B pq.2 hR (hf _ a) (hg _ b)

end ExtExternal

end
