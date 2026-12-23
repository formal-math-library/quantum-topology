/-
Objects that split the regular algebra of a Tannakian category of endomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.EssSurj
import Canon.Lemmas.HigherFusion.FusionTwo.TannakianAlgebra
import Canon.Lemmas.CategoryTheory.Bicategory.AdjunctionMonad
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Splitting the regular algebra in a 2-category

Let the 1-endomorphisms of an object `a` of a finite semisimple 2-category form a Tannakian
category.  Its regular algebra is a separable monad on `a`; a splitting `l : a ⟶ b` of it has
only scalar endomorphisms and every 1-morphism `a ⟶ b` is a sum of copies of it.

* `HigherFusion.sum_retract_of_decomposition`: decompositions of free modules give decompositions
  of 1-morphisms.
* `HigherFusion.exists_splitting_of_isTannakian`: the object `b`.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits Bicategory

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {a b : B}

section Decomposition

variable {p : a ⟶ a} [MonObj p] {l : a ⟶ b} (c : p ≫ l ⟶ l)
  (hc₁ : monadUnit p ▷ l ≫ c = (λ_ l).hom)
  (hc₂ : monadMul p ▷ l ≫ c = (α_ p p l).hom ≫ p ◁ c ≫ c)

include hc₂ in
omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- A term of the decomposition of a free module, acting on a retract. -/
theorem decomposition_term {g : a ⟶ a} {f : a ⟶ b} (e : g ≫ l ⟶ f) (x : g ⟶ p)
    (y : 𝟙 a ⟶ g ≫ p) :
    (x ≫ (λ_ p).inv ≫ y ▷ p ≫ (α_ g p p).hom ≫ g ◁ monadMul p) ▷ l ≫ (α_ g p l).hom ≫
        g ◁ c ≫ e =
      (x ▷ l ≫ c) ≫ (λ_ l).inv ≫ y ▷ l ≫ (α_ g p l).hom ≫ g ◁ c ≫ e := by
  calc _ = x ▷ l ≫ ((λ_ p).inv ≫ y ▷ p) ▷ l ≫ (α_ (g ≫ p) p l).hom ≫ (α_ g p (p ≫ l)).hom ≫
        g ◁ ((α_ p p l).inv ≫ monadMul p ▷ l ≫ c) ≫ e := by bicategory
    _ = x ▷ l ≫ ((λ_ p).inv ≫ y ▷ p) ▷ l ≫ (α_ (g ≫ p) p l).hom ≫ (g ≫ p) ◁ c ≫
        (α_ g p l).hom ≫ g ◁ c ≫ e := by
      rw [hc₂, Iso.inv_hom_id_assoc]; bicategory
    _ = x ▷ l ≫ (λ_ (p ≫ l)).inv ≫ (y ▷ (p ≫ l) ≫ (g ≫ p) ◁ c) ≫
        (α_ g p l).hom ≫ g ◁ c ≫ e := by bicategory
    _ = x ▷ l ≫ ((λ_ (p ≫ l)).inv ≫ 𝟙 a ◁ c) ≫ y ▷ l ≫ (α_ g p l).hom ≫ g ◁ c ≫ e := by
      rw [← whisker_exchange]; simp only [Category.assoc]
    _ = _ := by rw [← leftUnitor_inv_naturality]; simp only [Category.assoc]

variable {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

include hc₁ hc₂ in
/-- A decomposition of the free module on `g` exhibits a retract of `g ≫ l` as a sum of retracts
of `l`, for a module `l`. -/
theorem sum_retract_of_decomposition [LocallyLinear k B] {g : a ⟶ a} {f : a ⟶ b}
    (e : g ≫ l ⟶ f) (σ : f ⟶ g ≫ l) (hσ : σ ≫ e = 𝟙 f) {n : ℕ} (x : Fin n → (g ⟶ p))
    (y : Fin n → (𝟙 a ⟶ g ≫ p))
    (h : ∑ i, x i ≫ (λ_ p).inv ≫ y i ▷ p ≫ (α_ g p p).hom ≫ g ◁ monadMul p =
      (ρ_ g).inv ≫ g ◁ monadUnit p) :
    ∑ i, (σ ≫ x i ▷ l ≫ c) ≫ (λ_ l).inv ≫ y i ▷ l ≫ (α_ g p l).hom ≫ g ◁ c ≫ e = 𝟙 f := by
  let φ : (g ⟶ g ≫ p) →+ (g ≫ l ⟶ (g ≫ p) ≫ l) :=
    AddMonoidHom.mk' (· ▷ l) fun _ _ => LocallyLinear.add_whiskerRight (k := k) _ _ _
  have h' := congrArg (fun z => σ ≫ φ z ≫ (α_ g p l).hom ≫ g ◁ c ≫ e) h
  simp only [map_sum, Preadditive.sum_comp, Preadditive.comp_sum] at h'
  change ∑ i, σ ≫ (x i ≫ (λ_ p).inv ≫ y i ▷ p ≫ (α_ g p p).hom ≫ g ◁ monadMul p) ▷ l ≫
    (α_ g p l).hom ≫ g ◁ c ≫ e = σ ≫ ((ρ_ g).inv ≫ g ◁ monadUnit p) ▷ l ≫
      (α_ g p l).hom ≫ g ◁ c ≫ e at h'
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h'.trans ?_)
  · rw [decomposition_term c hc₂ e, Category.assoc]
  · have h1 : ((ρ_ g).inv ≫ g ◁ monadUnit p) ▷ l ≫ (α_ g p l).hom ≫ g ◁ c = 𝟙 (g ≫ l) := by
      calc _ = (ρ_ g).inv ▷ l ≫ (α_ g (𝟙 a) l).hom ≫ g ◁ (monadUnit p ▷ l ≫ c) := by bicategory
        _ = _ := by rw [hc₁]; bicategory
    rw [reassoc_of% h1, hσ]

end Decomposition

section Splitting

variable {p : a ⟶ a} [MonObj p] {l : a ⟶ b} {r : b ⟶ a} (S : MonadSplitting p l r)

/-- The action of a split monad on the left adjoint of a splitting. -/
abbrev splitAction : p ≫ l ⟶ l :=
  S.ψ.inv ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- The action on the left adjoint is unital. -/
theorem monadUnit_splitAction : monadUnit p ▷ l ≫ splitAction S = (λ_ l).hom := by
  rw [splitAction, ← S.unit_ψ, ← comp_whiskerRight_assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  have h := congrArg (· ≫ (ρ_ l).hom) S.adj.left_triangle
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  rw [← h]
  bicategory

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- The action on the left adjoint is associative. -/
theorem monadMul_splitAction :
    monadMul p ▷ l ≫ splitAction S = (α_ p p l).hom ≫ p ◁ splitAction S ≫ splitAction S := by
  have h : monadMul p ≫ S.ψ.inv = p ◁ S.ψ.inv ≫ S.ψ.inv ▷ (l ≫ r) ≫ S.adj.monadMulHom := by
    rw [← cancel_mono S.ψ.hom, Adjunction.monadMulHom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [S.mul_ψ, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  rw [splitAction, ← comp_whiskerRight_assoc, h, Adjunction.monadMulHom]
  calc _ = (p ◁ S.ψ.inv ≫ S.ψ.inv ▷ (l ≫ r)) ▷ l ≫ (α_ (l ≫ r) (l ≫ r) l).hom ≫
        (α_ l r ((l ≫ r) ≫ l)).hom ≫ l ◁ (r ◁ (α_ l r l).hom ≫ (α_ r l (r ≫ l)).inv ≫
          (S.adj.counit ▷ (r ≫ l) ≫ 𝟙 b ◁ S.adj.counit)) ≫
            l ◁ (λ_ (𝟙 b)).hom ≫ (ρ_ l).hom := by bicategory
    _ = (p ◁ S.ψ.inv ≫ S.ψ.inv ▷ (l ≫ r)) ▷ l ≫ (α_ (l ≫ r) (l ≫ r) l).hom ≫
        (α_ l r ((l ≫ r) ≫ l)).hom ≫ l ◁ (r ◁ (α_ l r l).hom ≫ (α_ r l (r ≫ l)).inv ≫
          ((r ≫ l) ◁ S.adj.counit ≫ S.adj.counit ▷ 𝟙 b)) ≫
            l ◁ (λ_ (𝟙 b)).hom ≫ (ρ_ l).hom := by
      rw [whisker_exchange S.adj.counit S.adj.counit]
    _ = (α_ p p l).hom ≫ p ◁ (S.ψ.inv ▷ l) ≫ (S.ψ.inv ▷ ((l ≫ r) ≫ l) ≫
        (l ≫ r) ◁ ((α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom)) ≫
          (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom := by bicategory
    _ = _ := by
      rw [← whisker_exchange, whiskerLeft_comp p (S.ψ.inv ▷ l)]
      simp only [Category.assoc]

end Splitting

/-- In a finite semisimple 2-category, where the 1-endomorphisms of `a` are Tannakian, a splitting
of the regular algebra is an object `b` with a 1-morphism `l : a ⟶ b` with scalar endomorphisms
of which every 1-morphism `a ⟶ b` is a sum of copies. -/
theorem exists_splitting_of_isTannakian {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    [LocallyLinear k B] (hB : IsFiniteSemisimpleTwoCategory k (B := B))
    [BraidedCategory (EndMonoidal a)]
    (h : IsTannakian k (EndMonoidal a)) :
    ∃ (b : B) (l : a ⟶ b), Module.finrank k (l ⟶ l) = 1 ∧
      ∀ f : a ⟶ b, ∃ (n : ℕ) (t : Fin n → (f ⟶ l)) (s : Fin n → (l ⟶ f)),
        ∑ i, t i ≫ s i = 𝟙 f := by
  obtain ⟨A, hA, _, ⟨s, hs, hsl, hsr⟩, hconn, hdec⟩ := TensorCat.exists_regular_algebra h
  have hsep : IsSeparableMonad (A : a ⟶ a) := ⟨s, hsl.symm, hsr.symm, hs⟩
  obtain ⟨b, l, r, S, hsplit⟩ := hB.separableMonadsSplit a A hsep
  refine ⟨b, l, ?_, fun f => ?_⟩
  · let ev : (l ⟶ l) ≃ₗ[k] (𝟙 a ⟶ (A : a ⟶ a)) :=
      { toFun := fun θ => S.adj.unit ≫ θ ▷ r ≫ S.ψ.hom
        invFun := fun u => (λ_ l).inv ≫ u ▷ l ≫ splitAction S
        left_inv := fun θ => by
          have h := congrArg (· ≫ (ρ_ l).hom) S.adj.left_triangle
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
          change (λ_ l).inv ≫ (S.adj.unit ≫ θ ▷ r ≫ S.ψ.hom) ▷ l ≫ S.ψ.inv ▷ l ≫
            (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom = θ
          rw [← comp_whiskerRight_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
            Category.comp_id, comp_whiskerRight, Category.assoc,
            associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
          have h2 : S.adj.unit ▷ l ≫ (α_ l r l).hom ≫ l ◁ S.adj.counit ≫ (ρ_ l).hom =
              (λ_ l).hom := by
            rw [← h]
            bicategory
          rw [reassoc_of% h2, Iso.inv_hom_id_assoc]
        right_inv := fun u => by
          change S.adj.unit ≫ ((λ_ l).inv ≫ u ▷ l ≫ splitAction S) ▷ r ≫ S.ψ.hom = u
          calc _ = (λ_ (𝟙 a)).inv ≫ (𝟙 a ◁ S.adj.unit ≫ u ▷ (l ≫ r)) ≫
                S.ψ.inv ▷ (l ≫ r) ≫ (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫
                  l ◁ (S.adj.counit ▷ r) ≫ l ◁ (λ_ r).hom ≫ S.ψ.hom := by bicategory
            _ = (λ_ (𝟙 a)).inv ≫ (𝟙 a ◁ S.adj.unit ≫ u ▷ (l ≫ r)) ≫
                S.ψ.inv ▷ (l ≫ r) ≫ S.ψ.hom ▷ (l ≫ r) ≫ A ◁ S.ψ.hom ≫ monadMul A := by
              rw [S.mul_ψ]
            _ = (λ_ (𝟙 a)).inv ≫ u ▷ 𝟙 a ≫ A ◁ monadUnit A ≫ monadMul A := by
              rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
                whisker_exchange, Category.assoc, ← whiskerLeft_comp_assoc, S.unit_ψ]
            _ = (λ_ (𝟙 a)).inv ≫ u ▷ 𝟙 a ≫ (ρ_ (A : a ⟶ a)).hom := by
              erw [MonObj.mul_one (A : EndMonoidal a)]
              rfl
            _ = u := by rw [rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
        map_add' := fun θ θ' => by
          rw [LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp, Preadditive.comp_add]
        map_smul' := fun x θ => by
          rw [LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
            RingHom.id_apply] }
    exact ev.finrank_eq.trans hconn
  · obtain ⟨⟨σ, hσ⟩⟩ := hsplit.exists_splitEpi
    obtain ⟨n, x, y, hxy⟩ := hdec (f ≫ r)
    have he : ((ρ_ f).inv ≫ f ◁ σ ≫ (α_ f r l).inv) ≫
        ((α_ f r l).hom ≫ f ◁ S.adj.counit ≫ (ρ_ f).hom) = 𝟙 f := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, hσ,
        whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    exact ⟨n, _, _, sum_retract_of_decomposition (k := k) (splitAction S)
      (monadUnit_splitAction S) (monadMul_splitAction S) _ _ he x y hxy⟩

end HigherFusion
