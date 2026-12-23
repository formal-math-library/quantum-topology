/-
Strong transformations cut out by pointwise splittings.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.SquareCalculus
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Transformations cut out by pointwise splittings

Let `θ j : F ⟶ G` be finitely many strong transformations and `e j l : θ j ⟶ θ l` modifications
whose components factor at each object as `p j ≫ i l` through a 1-morphism `q` with
`∑ i j ≫ p j = 𝟙 q`. The 1-morphisms `q` form a strong transformation and `i`, `p` modifications.

* `HigherFusion.Reduction.SplitData`: the data.
* `HigherFusion.Reduction.SplitData.trans`: the transformation.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable (k : Type w) [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

include k

/-- Left whiskering of a finite sum. -/
theorem whiskerLeft_finset_sum {a b c : D} (f : a ⟶ b) {g h : b ⟶ c} {ι : Type*} (s : Finset ι)
    (η : ι → (g ⟶ h)) : f ◁ (∑ j ∈ s, η j) = ∑ j ∈ s, f ◁ η j :=
  map_sum (AddMonoidHom.mk' (fun x : g ⟶ h => f ◁ x) (LocallyLinear.whiskerLeft_add (k := k) f))
    η s

/-- Right whiskering of a finite sum. -/
theorem finset_sum_whiskerRight {a b c : D} {f g : a ⟶ b} (h : b ⟶ c) {ι : Type*} (s : Finset ι)
    (η : ι → (f ⟶ g)) : (∑ j ∈ s, η j) ▷ h = ∑ j ∈ s, η j ▷ h :=
  map_sum (AddMonoidHom.mk' (fun x : f ⟶ g => x ▷ h)
    (fun x y => LocallyLinear.add_whiskerRight (k := k) x y h)) η s

omit k

variable {F G : B ⥤ᵖ D}

/-- A pointwise splitting of a matrix of modifications. -/
structure SplitData {ι : Type*} [Fintype ι] (θ : ι → (F ⟶ G)) where
  /-- The modifications. -/
  e (j l : ι) : θ j ⟶ θ l
  /-- The 1-morphism at an object. -/
  q (a : B) : F.obj a ⟶ G.obj a
  /-- The 2-morphisms into the components. -/
  i (j : ι) (a : B) : q a ⟶ (θ j).app a
  /-- The 2-morphisms out of the components. -/
  p (j : ι) (a : B) : (θ j).app a ⟶ q a
  /-- They present `q a` as a summand of the sum of the components. -/
  sum_eq (a : B) : ∑ j, i j a ≫ p j a = 𝟙 (q a)
  /-- They split the matrix. -/
  e_app (j l : ι) (a : B) : (e j l).as.app a = p j a ≫ i l a

namespace SplitData

variable {ι : Type*} [Fintype ι] {θ : ι → (F ⟶ G)} (S : SplitData θ)

include k in
/-- 2-morphisms into a composite through `q a` agree if they agree in all the components. -/
theorem hom_ext {a : B} {x y : D} (f : x ⟶ F.obj a) (g : G.obj a ⟶ y) {z : x ⟶ y}
    {u v : z ⟶ f ≫ S.q a ≫ g} (h : ∀ j, u ≫ f ◁ S.i j a ▷ g = v ≫ f ◁ S.i j a ▷ g) : u = v := by
  have e : 𝟙 (f ≫ S.q a ≫ g) = ∑ j, f ◁ S.i j a ▷ g ≫ f ◁ S.p j a ▷ g := by
    rw [← whiskerLeft_id, ← id_whiskerRight, ← S.sum_eq, finset_sum_whiskerRight k,
      whiskerLeft_finset_sum k]
    simp
  rw [← Category.comp_id u, ← Category.comp_id v, e, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [reassoc_of% (h j)]

include k in
/-- 2-morphisms into `q a ≫ g` agree if they agree in all the components. -/
theorem hom_ext' {a : B} {y : D} (g : G.obj a ⟶ y) {z : F.obj a ⟶ y}
    {u v : z ⟶ S.q a ≫ g} (h : ∀ j, u ≫ S.i j a ▷ g = v ≫ S.i j a ▷ g) : u = v := by
  have e : 𝟙 (S.q a ≫ g) = ∑ j, S.i j a ▷ g ≫ S.p j a ▷ g := by
    rw [← id_whiskerRight, ← S.sum_eq, finset_sum_whiskerRight k]
    simp
  rw [← Category.comp_id u, ← Category.comp_id v, e, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [reassoc_of% (h j)]

include k in
/-- 2-morphisms into `f ≫ q a` agree if they agree in all the components. -/
theorem hom_ext'' {a : B} {x : D} (f : x ⟶ F.obj a) {z : x ⟶ G.obj a}
    {u v : z ⟶ f ≫ S.q a} (h : ∀ j, u ≫ f ◁ S.i j a = v ≫ f ◁ S.i j a) : u = v := by
  have e : 𝟙 (f ≫ S.q a) = ∑ j, f ◁ S.i j a ≫ f ◁ S.p j a := by
    rw [← whiskerLeft_id, ← S.sum_eq, whiskerLeft_finset_sum k]
    simp
  rw [← Category.comp_id u, ← Category.comp_id v, e, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [reassoc_of% (h j)]

/-- The squares of the cut transformation. -/
def natHom {a b : B} (f : a ⟶ b) : F.map f ≫ S.q b ⟶ S.q a ≫ G.map f :=
  ∑ j, F.map f ◁ S.i j b ≫ ((θ j).naturality f).hom ≫ S.p j a ▷ G.map f

/-- Their inverses. -/
def natInv {a b : B} (f : a ⟶ b) : S.q a ≫ G.map f ⟶ F.map f ≫ S.q b :=
  ∑ j, S.i j a ▷ G.map f ≫ ((θ j).naturality f).inv ≫ F.map f ◁ S.p j b

include k in
/-- The squares commute with the maps into the components. -/
theorem natHom_i {a b : B} (f : a ⟶ b) (l : ι) :
    S.natHom f ≫ S.i l a ▷ G.map f = F.map f ◁ S.i l b ≫ ((θ l).naturality f).hom := by
  have h (j : ι) : (F.map f ◁ S.i j b ≫ ((θ j).naturality f).hom ≫ S.p j a ▷ G.map f) ≫
      S.i l a ▷ G.map f =
      F.map f ◁ (S.i j b ≫ S.p j b) ≫ F.map f ◁ S.i l b ≫ ((θ l).naturality f).hom := by
    have := (S.e j l).as.naturality f
    rw [S.e_app, S.e_app, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at this
    simp only [Category.assoc, ← this, ← Bicategory.whiskerLeft_comp_assoc]
  simp only [natHom, Preadditive.sum_comp, h]
  rw [← Preadditive.sum_comp, ← whiskerLeft_finset_sum k, S.sum_eq]
  simp

include k in
/-- The inverse squares commute with the maps into the components. -/
theorem natInv_i {a b : B} (f : a ⟶ b) (l : ι) :
    S.natInv f ≫ F.map f ◁ S.i l b = S.i l a ▷ G.map f ≫ ((θ l).naturality f).inv := by
  have h (j : ι) : (S.i j a ▷ G.map f ≫ ((θ j).naturality f).inv ≫ F.map f ◁ S.p j b) ≫
      F.map f ◁ S.i l b =
      (S.i j a ≫ S.p j a) ▷ G.map f ≫ S.i l a ▷ G.map f ≫ ((θ l).naturality f).inv := by
    have := (S.e j l).as.naturality f
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq, S.e_app, S.e_app,
      Bicategory.whiskerLeft_comp] at this
    simp only [Category.assoc, this, comp_whiskerRight]
  simp only [natInv, Preadditive.sum_comp, h]
  rw [← Preadditive.sum_comp, ← finset_sum_whiskerRight k, S.sum_eq]
  simp

/-- The square of the cut transformation at a 1-morphism. -/
def natIso {a b : B} (f : a ⟶ b) : F.map f ≫ S.q b ≅ S.q a ≫ G.map f where
  hom := S.natHom f
  inv := S.natInv f
  hom_inv_id := S.hom_ext'' k (F.map f) fun l => by
    rw [Category.assoc, natInv_i k, reassoc_of% (S.natHom_i k f l)]
    simp
  inv_hom_id := S.hom_ext' k (G.map f) fun l => by
    rw [Category.assoc, natHom_i k, reassoc_of% (S.natInv_i k f l)]
    simp

/-- **The transformation cut out by the data.** -/
def trans : F ⟶ G where
  app := S.q
  naturality f := S.natIso k f
  naturality_naturality {a b f g} η := S.hom_ext' k (G.map g) fun l => by
    change (F.map₂ η ▷ S.q b ≫ S.natHom g) ≫ _ = (S.natHom f ≫ S.q a ◁ G.map₂ η) ≫ _
    rw [Category.assoc, natHom_i k, ← whisker_exchange_assoc, Category.assoc, whisker_exchange,
      reassoc_of% (S.natHom_i k f l), (θ l).naturality_naturality]
  naturality_id a := S.hom_ext' k (𝟙 (G.obj a)) fun l => by
    change (S.natHom (𝟙 a) ≫ S.q a ◁ (G.mapId a).hom) ≫ _ = _
    rw [Category.assoc, whisker_exchange, reassoc_of% (S.natHom_i k (𝟙 a) l),
      (θ l).naturality_id, whisker_exchange_assoc]
    simp
  naturality_comp {a b c} f g := S.hom_ext' k (G.map f ≫ G.map g) fun l => by
    change (S.natHom (f ≫ g) ≫ S.q a ◁ (G.mapComp f g).hom) ≫ _ =
      (_ ≫ _ ≫ F.map f ◁ S.natHom g ≫ _ ≫ S.natHom f ▷ G.map g ≫ _) ≫ _
    rw [Category.assoc, whisker_exchange, reassoc_of% (S.natHom_i k (f ≫ g) l),
      (θ l).naturality_comp, whisker_exchange_assoc]
    simp only [Category.assoc]
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc, natHom_i k]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp_assoc,
      natHom_i k]
    simp

/-- The modification into a component. -/
def incl (j : ι) : S.trans k ⟶ θ j :=
  ⟨⟨fun a => S.i j a, fun f => (S.natHom_i k f j).symm⟩⟩

/-- The modification out of a component. -/
def proj (j : ι) : θ j ⟶ S.trans k :=
  ⟨⟨fun a => S.p j a, fun {a b} f => S.hom_ext' k (G.map f) fun l => by
    have := (S.e j l).as.naturality f
    rw [S.e_app, S.e_app, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at this
    change (F.map f ◁ S.p j b ≫ S.natHom f) ≫ _ = (_ ≫ _) ≫ _
    rw [Category.assoc, natHom_i k, this]
    exact (Category.assoc _ _ _).symm⟩⟩

end SplitData

end HigherFusion.Reduction
