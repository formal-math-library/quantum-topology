import Canon.Lemmas.FusionTheory.LinearCategory
import Canon.Lemmas.LatticeConjectures.Skein.Loop.Units
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Sums of labels as objects of a category with splittings

An object of the category of a fusion theory is a family of finite sets indexed by the labels; its
realisation in a category with splittings is the sum of as many copies of the objects of the
labels. Products are regrouped by the fusions and the splittings.

## Main definitions

* `LatticeConjectures.Skein.realObj`: the realisation of an object.
* `LatticeConjectures.Skein.realIncl`, `realProj`: the copies.
* `LatticeConjectures.Skein.pairCopy`: the copies in a product.
* `LatticeConjectures.Skein.realMap`, `realFunctor`: the realisation of a morphism.
* `LatticeConjectures.Skein.Splittings.realTensorIso`: the regrouping of a product.

## Main results

* `LatticeConjectures.Skein.sum_realProj_realIncl`: the copies resolve the identity.
* `LatticeConjectures.Skein.Splittings.realIncl_realFuse`,
  `LatticeConjectures.Skein.Splittings.realIncl_realSplit`: the regrouping on the copies.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits FusionTheory

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C]

/-- A premodular category has finite biproducts. -/
theorem hasFiniteBiproducts_of_isPremodular [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hC : TensorCat.IsPremodular ℂ θ) : HasFiniteBiproducts C := by
  have := hC.1
  obtain ⟨_, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := ℂ) (C := C)
  exact Abelian.hasFiniteBiproducts

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  [Preadditive C] [HasFiniteBiproducts C] {S : M → C}

/-- The sum of the copies of the labels of an object. -/
def realObj (S : M → C) (X : T.Obj) : C :=
  ⨁ fun k : Σ a, X.carrier a => S k.1

/-- The inclusion of a copy. -/
def realIncl (S : M → C) {X : T.Obj} {a : M} (x : X.carrier a) : S a ⟶ realObj S X :=
  biproduct.ι (fun k : Σ a, X.carrier a => S k.1) ⟨a, x⟩

/-- The projection onto a copy. -/
def realProj (S : M → C) {X : T.Obj} {a : M} (x : X.carrier a) : realObj S X ⟶ S a :=
  biproduct.π (fun k : Σ a, X.carrier a => S k.1) ⟨a, x⟩

/-- A copy projects to itself and to no other copy of its label. -/
theorem realIncl_realProj (S : M → C) {X : T.Obj} {a : M} (x y : X.carrier a) :
    realIncl S x ≫ realProj S y = if x = y then 𝟙 (S a) else 0 := by
  split_ifs with h
  · subst h
    exact biproduct.ι_π_self _ _
  · exact biproduct.ι_π_ne (fun k : Σ a, X.carrier a => S k.1) (by simpa using h)

/-- A copy projects to no copy of another label. -/
theorem realIncl_realProj_of_ne (S : M → C) {X : T.Obj} {a b : M} (h : a ≠ b) (x : X.carrier a)
    (y : X.carrier b) : realIncl S x ≫ realProj S y = 0 :=
  biproduct.ι_π_ne (fun k : Σ a, X.carrier a => S k.1) fun e => h (congrArg Sigma.fst e)

/-- The copies resolve the identity. -/
theorem sum_realProj_realIncl (S : M → C) (X : T.Obj) :
    ∑ a, ∑ x : X.carrier a, realProj S x ≫ realIncl S x = 𝟙 (realObj S X) := by
  refine biproduct.hom_ext' _ _ fun ⟨a, x⟩ => ?_
  change realIncl S x ≫ _ = realIncl S x ≫ 𝟙 _
  simp only [Preadditive.comp_sum, ← Category.assoc, Category.comp_id]
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single x]
  · rw [realIncl_realProj, if_pos rfl, Category.id_comp]
  · exact fun y hy => by rw [realIncl_realProj, if_neg (Ne.symm hy), zero_comp]
  · intro b hb
    exact Finset.sum_eq_zero fun y _ => by
      rw [realIncl_realProj_of_ne S (Ne.symm hb), zero_comp]

/-- The copy of `c` in a product given by copies of `a` and `b` and a splitting. -/
def pairCopy {X Y : T.Obj} {a b c : M} (x : X.carrier a) (y : Y.carrier b) (i : T.V a b c) :
    (tensor X Y).carrier c :=
  ⟨(a, b), (x, y), i⟩

/-- A morphism out of a realisation is determined on the copies. -/
theorem hom_ext_realIncl {X : T.Obj} {Z : C} {f g : realObj S X ⟶ Z}
    (h : ∀ a (x : X.carrier a), realIncl S x ≫ f = realIncl S x ≫ g) : f = g :=
  biproduct.hom_ext' _ _ fun k => h k.1 k.2

variable [Linear ℂ C]

/-- The realisation of a morphism. -/
def realMap (S : M → C) {X Y : T.Obj} (f : X ⟶ Y) : realObj S X ⟶ realObj S Y :=
  ∑ a, ∑ x : X.carrier a, ∑ y : Y.carrier a, f a x y • (realProj S x ≫ realIncl S y)

/-- The realisation of a morphism on a copy. -/
@[reassoc]
theorem realIncl_realMap {X Y : T.Obj} (f : X ⟶ Y) {a : M} (x : X.carrier a) :
    realIncl S x ≫ realMap S f = ∑ y : Y.carrier a, f a x y • realIncl S y := by
  simp only [realMap, Preadditive.comp_sum, Linear.comp_smul, ← Category.assoc]
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single x]
  · simp [realIncl_realProj]
  · exact fun x' hx => by simp [realIncl_realProj, Ne.symm hx]
  · intro b hb
    simp [realIncl_realProj_of_ne S (Ne.symm hb)]

variable (T) in
/-- The realisation as a functor. -/
@[simps map]
def realFunctor (S : M → C) : T.Obj ⥤ C where
  obj := realObj S
  map := realMap S
  map_id X := hom_ext_realIncl fun a x => by
    rw [realIncl_realMap, Category.comp_id]
    simp [Matrix.one_apply]
  map_comp f g := hom_ext_realIncl fun a x => by
    simp only [realIncl_realMap, realIncl_realMap_assoc, Preadditive.sum_comp, Linear.smul_comp,
      Obj.comp_apply, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm

namespace Splittings

variable [MonoidalCategory C] [BraidedCategory C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C}
  (σ : Splittings B θ S) [MonoidalPreadditive C]

omit [Linear ℂ C] [BraidedCategory C] in
/-- Morphisms out of a product of two sums, from their values on the products of the copies. -/
theorem hom_ext_realIncl₂ {X Y : T.Obj} {Z : C}
    {f g : realObj S X ⊗ realObj S Y ⟶ Z}
    (h : ∀ a b (x : X.carrier a) (y : Y.carrier b),
      (realIncl S x ⊗ₘ realIncl S y) ≫ f = (realIncl S x ⊗ₘ realIncl S y) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← MonoidalCategory.id_tensorHom_id,
    ← sum_realProj_realIncl S X, ← sum_realProj_realIncl S Y]
  simp only [sum_tensor, tensor_sum, Preadditive.sum_comp, ← tensorHom_comp_tensorHom,
    Category.assoc, h]

omit [Linear ℂ C] [BraidedCategory C] in
/-- Morphisms out of a product of three sums, from their values on the products of the copies. -/
theorem hom_ext_realIncl₃ {X Y W : T.Obj} {Z : C}
    {f g : (realObj S X ⊗ realObj S Y) ⊗ realObj S W ⟶ Z}
    (h : ∀ a b c (x : X.carrier a) (y : Y.carrier b) (z : W.carrier c),
      ((realIncl S x ⊗ₘ realIncl S y) ⊗ₘ realIncl S z) ≫ f =
        ((realIncl S x ⊗ₘ realIncl S y) ⊗ₘ realIncl S z) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← MonoidalCategory.id_tensorHom_id,
    ← MonoidalCategory.id_tensorHom_id, ← sum_realProj_realIncl S X, ← sum_realProj_realIncl S Y,
    ← sum_realProj_realIncl S W]
  simp only [sum_tensor, tensor_sum, Preadditive.sum_comp, ← tensorHom_comp_tensorHom,
    Category.assoc, h]

/-- A product of two sums is regrouped by the fusions of the products of their copies. -/
def realFuse (X Y : T.Obj) : realObj S X ⊗ realObj S Y ⟶ realObj S (tensor X Y) :=
  ∑ a, ∑ b, ∑ x : X.carrier a, ∑ y : Y.carrier b, ∑ c, ∑ i : T.V a b c,
    (realProj S x ⊗ₘ realProj S y) ≫ σ.fuse i ≫
      realIncl S (pairCopy x y i)

/-- The regrouping on the product of two copies. -/
@[reassoc]
theorem realIncl_realFuse {X Y : T.Obj} {a b : M} (x : X.carrier a) (y : Y.carrier b) :
    (realIncl S x ⊗ₘ realIncl S y) ≫ σ.realFuse X Y =
      ∑ c, ∑ i : T.V a b c, σ.fuse i ≫ realIncl S (pairCopy x y i) := by
  simp only [realFuse, Preadditive.comp_sum, tensorHom_comp_tensorHom_assoc]
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b, Fintype.sum_eq_single x,
    Fintype.sum_eq_single y]
  · simp [realIncl_realProj]
  · exact fun y' hy => by simp [realIncl_realProj, Ne.symm hy]
  · exact fun x' hx => by simp [realIncl_realProj, Ne.symm hx]
  · intro b' hb
    simp [realIncl_realProj_of_ne S (Ne.symm hb)]
  · intro a' ha
    simp [realIncl_realProj_of_ne S (Ne.symm ha)]

/-- A sum over a product is broken up by the splittings. -/
def realSplit (X Y : T.Obj) : realObj S (tensor X Y) ⟶ realObj S X ⊗ realObj S Y :=
  biproduct.desc fun k : Σ c, (tensor X Y).carrier c =>
    σ.split k.2.1.1 k.2.1.2 k.1 k.2.2.2 ≫ (realIncl S k.2.2.1.1 ⊗ₘ realIncl S k.2.2.1.2)

omit [MonoidalPreadditive C] in
/-- The break-up on a copy. -/
@[reassoc]
theorem realIncl_realSplit {X Y : T.Obj} {a b c : M} (x : X.carrier a) (y : Y.carrier b)
    (i : T.V a b c) :
    realIncl S (pairCopy x y i) ≫ σ.realSplit X Y =
      σ.split a b c i ≫ (realIncl S x ⊗ₘ realIncl S y) :=
  biproduct.ι_desc _ _

/-- The regrouping of a product is an isomorphism. -/
def realTensorIso (X Y : T.Obj) : realObj S X ⊗ realObj S Y ≅ realObj S (tensor X Y) where
  hom := σ.realFuse X Y
  inv := σ.realSplit X Y
  hom_inv_id := hom_ext_realIncl₂ fun a b x y => by
    rw [σ.realIncl_realFuse_assoc, Category.comp_id]
    simp only [Preadditive.sum_comp, Category.assoc, σ.realIncl_realSplit]
    simp only [← Category.assoc, ← Preadditive.sum_comp, σ.sum_fuse_split, Category.id_comp]
  inv_hom_id := hom_ext_realIncl fun c k => by
    obtain ⟨⟨a, b⟩, ⟨x, y⟩, i⟩ := k
    change realIncl S (pairCopy x y i) ≫ _ = realIncl S (pairCopy x y i) ≫ _
    rw [← Category.assoc, realIncl_realSplit, Category.assoc, realIncl_realFuse, Category.comp_id]
    simp only [Preadditive.comp_sum, ← Category.assoc]
    rw [Fintype.sum_eq_single c, Fintype.sum_eq_single i]
    · rw [σ.split_fuse, if_pos rfl, Category.id_comp]
    · exact fun j hj => by rw [σ.split_fuse, if_neg (Ne.symm hj), zero_comp]
    · intro d hd
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [σ.hom_eq_zero (Ne.symm hd) (σ.split a b c i ≫ σ.fuse j), zero_comp]

end Splittings

end LatticeConjectures.Skein
