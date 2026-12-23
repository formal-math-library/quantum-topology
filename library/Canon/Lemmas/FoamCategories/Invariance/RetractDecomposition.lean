/-
Decompositions of shifted 1-morphisms from retracts.
-/
import Canon.Bicategory.Shifted
import Canon.Lemmas.Bicategory.Hcomp
import Canon.Lemmas.FoamCategories.Invariance.Summands

/-!
# Decompositions of shifted 1-morphisms from retracts

In a graded bicategory, 2-morphisms that split `f` into `g` and shifts of `u`, whiskered by
1-morphisms on both sides, give a decomposition of `x ≫ f ≫ y` in the category of shifted
1-morphisms, and so in every category to which an additive functor leads.

## Main results

* `FoamCat.Decomposition.map`: an additive functor carries decompositions to decompositions.
* `FoamCat.retractDecomposition`: the decomposition of `(x ≫ f ≫ y){t}`.
-/

open CategoryTheory CategoryTheory.Bicategory

universe w v u v₁ u₁ v₂ u₂

namespace FoamCat

/-- An additive functor carries a decomposition to a decomposition. -/
def Decomposition.map {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂}
    [Category.{v₂} D] [Preadditive D] (G : C ⥤ D) [G.Additive] {T : Type*} [DecidableEq T]
    {S : Finset T} {Z : T → C} {X : C} {q : X ⟶ X} (d : Decomposition S Z q) :
    Decomposition S (fun a => G.obj (Z a)) (G.map q) where
  incl a := G.map (d.incl a)
  proj a := G.map (d.proj a)
  incl_proj_self a ha := by rw [← G.map_comp, d.incl_proj_self a ha, G.map_id]
  incl_proj_of_ne a ha b hb h := by
    rw [← G.map_comp, d.incl_proj_of_ne a ha b hb h, G.map_zero]
  sum_proj_incl := by simp only [← G.map_comp, ← G.map_sum, d.sum_proj_incl]

/-- An additive functor carries a decomposition of an object to one of its image. -/
def Decomposition.mapId {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂}
    [Category.{v₂} D] [Preadditive D] (G : C ⥤ D) [G.Additive] {T : Type*} [DecidableEq T]
    {S : Finset T} {Z : T → C} {X : C} (d : Decomposition S Z (𝟙 X)) :
    Decomposition S (fun a => G.obj (Z a)) (𝟙 (G.obj X)) where
  incl := (d.map G).incl
  proj := (d.map G).proj
  incl_proj_self := (d.map G).incl_proj_self
  incl_proj_of_ne := (d.map G).incl_proj_of_ne
  sum_proj_incl := (d.map G).sum_proj_incl.trans (G.map_id X)

/-- A decomposition with the summands replaced by isomorphic ones. -/
def Decomposition.congrObj {C : Type u₁} [Category.{v₁} C] [Preadditive C] {T : Type*}
    [DecidableEq T] {S : Finset T} {Z Z' : T → C} {X : C} {q : X ⟶ X} (d : Decomposition S Z q)
    (e : ∀ a, Z a ≅ Z' a) : Decomposition S Z' q where
  incl a := (e a).inv ≫ d.incl a
  proj a := d.proj a ≫ (e a).hom
  incl_proj_self a ha := by simp [reassoc_of% (d.incl_proj_self a ha)]
  incl_proj_of_ne a ha b hb h := by simp [reassoc_of% (d.incl_proj_of_ne a ha b hb h)]
  sum_proj_incl := by simp [d.sum_proj_incl]

/-- An additive functor carries a decomposition into one summand and a family to a decomposition
into the image of the summand and the images of the family. -/
def Decomposition.mapOption {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂}
    [Category.{v₂} D] [Preadditive D] (G : C ⥤ D) [G.Additive] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {A W : C} {Z : κ → C}
    (d : Decomposition (Finset.univ : Finset (Option κ)) (fun o => o.elim A Z) (𝟙 W)) :
    Decomposition (Finset.univ : Finset (Option κ))
      (fun o => o.elim (G.obj A) fun j => G.obj (Z j)) (𝟙 (G.obj W)) where
  incl o := match o with
    | none => (d.mapId G).incl none
    | some j => (d.mapId G).incl (some j)
  proj o := match o with
    | none => (d.mapId G).proj none
    | some j => (d.mapId G).proj (some j)
  incl_proj_self := by
    rintro (_ | j) -
    exacts [(d.mapId G).incl_proj_self none (Finset.mem_univ _),
      (d.mapId G).incl_proj_self (some j) (Finset.mem_univ _)]
  incl_proj_of_ne := by
    rintro (_ | j) - (_ | l) - hne
    exacts [(d.mapId G).incl_proj_of_ne none (Finset.mem_univ _) none (Finset.mem_univ _) hne,
      (d.mapId G).incl_proj_of_ne none (Finset.mem_univ _) (some l) (Finset.mem_univ _) hne,
      (d.mapId G).incl_proj_of_ne (some j) (Finset.mem_univ _) none (Finset.mem_univ _) hne,
      (d.mapId G).incl_proj_of_ne (some j) (Finset.mem_univ _) (some l) (Finset.mem_univ _) hne]
  sum_proj_incl := by
    refine Eq.trans ?_ (d.mapId G).sum_proj_incl
    simp only [Fintype.sum_option]
    rfl

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b a' b' : B} (x : a' ⟶ a) (y : b ⟶ b') {f g u : a ⟶ b} {κ : Type} [Fintype κ]
  [DecidableEq κ] (r : κ → ℤ) (σ : f ⟶ g) (ψ : g ⟶ f) (p : κ → (f ⟶ u)) (q : κ → (u ⟶ f))

/-- If 2-morphisms `σ`, `ψ` of degree zero and `p j`, `q j` of degrees `- r j`, `r j` split `f`
into `g` and copies of `u`, then `(x ≫ f ≫ y){t}` is the sum of `(x ≫ g ≫ y){t}` and of the
`(x ≫ u ≫ y){t + r j}`. -/
noncomputable def retractDecomposition (hσ : σ ∈ Grading.deg f g 0) (hψ : ψ ∈ Grading.deg g f 0)
    (hp : ∀ j, p j ∈ Grading.deg f u (-r j)) (hq : ∀ j, q j ∈ Grading.deg u f (r j))
    (h1 : σ ≫ ψ + ∑ j, p j ≫ q j = 𝟙 f) (h2 : ψ ≫ σ = 𝟙 g)
    (h3 : ∀ j l, q j ≫ p l = if j = l then 𝟙 u else 0) (t : ℤ) :
    Decomposition (Finset.univ : Finset (Option κ))
      (fun o => o.elim
        (Shifted.Hom.mk (a := Shifted.mk a') (b := Shifted.mk b') (x ≫ g ≫ y) t)
        fun j => Shifted.Hom.mk (x ≫ u ≫ y) (t + r j))
      (𝟙 (Shifted.Hom.mk (a := Shifted.mk a') (b := Shifted.mk b') (x ≫ f ≫ y) t)) where
  incl o := match o with
    | none => ⟨x ◁ ψ ▷ y, Grading.mem_of_eq (sub_self t).symm
        (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y hψ))⟩
    | some j => ⟨x ◁ q j ▷ y, Grading.mem_of_eq (add_sub_cancel_left t (r j)).symm
        (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y (hq j)))⟩
  proj o := match o with
    | none => ⟨x ◁ σ ▷ y, Grading.mem_of_eq (sub_self t).symm
        (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y hσ))⟩
    | some j => ⟨x ◁ p j ▷ y, Grading.mem_of_eq (sub_add_cancel_left t (r j)).symm
        (Grading.whiskerLeft_mem x (Grading.whiskerRight_mem y (hp j)))⟩
  incl_proj_self := by
    rintro (_ | j) -
    · refine Subtype.ext ?_
      show x ◁ ψ ▷ y ≫ x ◁ σ ▷ y = 𝟙 (x ≫ g ≫ y)
      rw [← whiskerLeft_comp, ← comp_whiskerRight, h2, id_whiskerRight, whiskerLeft_id]
    · refine Subtype.ext ?_
      show x ◁ q j ▷ y ≫ x ◁ p j ▷ y = 𝟙 (x ≫ u ≫ y)
      rw [← whiskerLeft_comp, ← comp_whiskerRight, h3 j j, if_pos rfl, id_whiskerRight,
        whiskerLeft_id]
  incl_proj_of_ne := by
    have hsum : ψ ≫ ∑ j, p j ≫ q j = 0 ∧ (∑ j, p j ≫ q j) ≫ σ = 0 := by
      have e : ∑ j, p j ≫ q j = 𝟙 f - σ ≫ ψ := by rw [← h1]; abel
      constructor
      · rw [e, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, h2, Category.id_comp,
          sub_self]
      · rw [e, Preadditive.sub_comp, Category.id_comp, Category.assoc, h2, Category.comp_id,
          sub_self]
    have hψp : ∀ l, ψ ≫ p l = 0 := fun l => by
      have e := congrArg (· ≫ p l) hsum.1
      simpa [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, h3, comp_ite] using e
    have hqσ : ∀ l, q l ≫ σ = 0 := fun l => by
      have e := congrArg (q l ≫ ·) hsum.2
      simpa [Preadditive.comp_sum, Preadditive.sum_comp, reassoc_of% h3, ite_comp] using e
    rintro (_ | j) - (_ | l) - hne
    · exact absurd rfl hne
    · refine Subtype.ext ?_
      show x ◁ ψ ▷ y ≫ x ◁ p l ▷ y = 0
      rw [← whiskerLeft_comp, ← comp_whiskerRight, hψp, zero_whiskerRight, whiskerLeft_zero]
    · refine Subtype.ext ?_
      show x ◁ q j ▷ y ≫ x ◁ σ ▷ y = 0
      rw [← whiskerLeft_comp, ← comp_whiskerRight, hqσ, zero_whiskerRight, whiskerLeft_zero]
    · refine Subtype.ext ?_
      show x ◁ q j ▷ y ≫ x ◁ p l ▷ y = 0
      rw [← whiskerLeft_comp, ← comp_whiskerRight, h3 j l, if_neg fun e => hne (congrArg some e),
        zero_whiskerRight, whiskerLeft_zero]
  sum_proj_incl := by
    refine Subtype.ext ?_
    refine (AddSubgroup.val_finsetSum _ _ _).trans ?_
    rw [Fintype.sum_option]
    show x ◁ σ ▷ y ≫ x ◁ ψ ▷ y + ∑ j, x ◁ p j ▷ y ≫ x ◁ q j ▷ y = 𝟙 (x ≫ f ≫ y)
    simp only [← whiskerLeft_comp, ← comp_whiskerRight]
    rw [← Bicategory.whiskerLeft_sum, ← Bicategory.sum_whiskerRight,
        ← LocallyPreadditive.whiskerLeft_add,
      ← LocallyPreadditive.add_whiskerRight, h1,
      id_whiskerRight, whiskerLeft_id]

end FoamCat
