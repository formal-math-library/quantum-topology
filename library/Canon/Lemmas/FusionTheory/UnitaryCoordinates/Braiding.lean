/-
The braiding of the fusion theory of a unitary braided fusion category.
-/
import Canon.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.UnitaryCoordinates.Theory

/-!
# The braiding in orthonormal bases of splittings

In orthonormal bases of splittings a unitary braiding of a unitary fusion category has unitary
matrices, which satisfy the two hexagon equations: they form a braiding of its fusion theory.

## Main definitions

* `FusionTheory.OrthonormalSplittings.exchange`: the matrices of a family of exchanges.
* `FusionTheory.OrthonormalSplittings.braiding`: the braiding of the fusion theory.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped Matrix

namespace FusionTheory.OrthonormalSplittings

variable {M : Type w} [Fintype M] {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {S : M → C} (E : OrthonormalSplittings S)

/-- The matrices of a family of exchanges of two objects. -/
noncomputable def exchange (σ : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X) (a b c : M) :
    Matrix (Fin (E.dim a b c)) (Fin (E.dim b a c)) ℂ :=
  fun i j => daggerInner (E.e i ≫ σ (S a) (S b)) (E.e j)

variable [IsFusion ℂ C] [IsUnitaryFusion C] [hsimple : ∀ a, Simple (S a)]
  (hS : ∀ a b, Nonempty (S a ≅ S b) → a = b)
include hS

omit [IsUnitaryFusion C] in
/-- A basis vector is taken to a combination of basis vectors. -/
theorem e_comp_exchange (σ : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X) {a b c : M} (i : Fin (E.dim a b c)) :
    E.e i ≫ σ (S a) (S b) = ∑ j, E.exchange σ a b c i j • E.e j :=
  (E.sum_daggerInner_smul_e hS _).symm

omit [IsUnitaryFusion C] in
/-- Two exchanges in a row act by the product of their matrices. -/
theorem e_comp_exchange_comp_exchange (σ : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X) {a b c : M}
    (i : Fin (E.dim a b c)) : E.e i ≫ σ (S a) (S b) ≫ σ (S b) (S a) =
      ∑ k, (E.exchange σ a b c * E.exchange σ b a c) i k • E.e k := by
  rw [← Category.assoc, E.e_comp_exchange hS, Preadditive.sum_comp]
  simp only [Linear.smul_comp, E.e_comp_exchange hS, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, Matrix.mul_apply]

/-- The hexagon equation for exchanges that are natural and satisfy the hexagon axiom. -/
theorem exchange_hexagon (σ : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X)
    (hσ : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z), X ◁ f ≫ σ X Z = σ X Y ≫ f ▷ X)
    (hex : ∀ X Y Z : C, σ X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ σ X Z =
      (α_ X Y Z).hom ≫ σ X (Y ⊗ Z) ≫ (α_ Y Z X).hom)
    (x y z u p q : M) (i : Fin (E.dim x y p)) (j : Fin (E.dim p z u)) (k : Fin (E.dim y q u))
    (l : Fin (E.dim z x q)) :
    ∑ i' : Fin (E.dim y x p), ∑ m : Fin (E.dim x z q), E.exchange σ x y p i i' *
        E.fSymbol y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * E.exchange σ x z q m l =
      ∑ r : M, ∑ g : Fin (E.dim x r u), ∑ h : Fin (E.dim y z r), ∑ g' : Fin (E.dim r x u),
        E.fSymbol x y z u ⟨p, i, j⟩ ⟨r, g, h⟩ * E.exchange σ x r u g g' *
          E.fSymbol y z x u ⟨r, h, g'⟩ ⟨q, k, l⟩ := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  trans daggerInner (E.leftTree ⟨p, i, j⟩ ≫ σ (S x) (S y) ▷ S z ≫ (α_ (S y) (S x) (S z)).hom ≫
    S y ◁ σ (S x) (S z)) (E.rightTree ⟨q, k, l⟩)
  · have h1 : E.leftTree ⟨p, i, j⟩ ≫ σ (S x) (S y) ▷ S z =
        ∑ i', E.exchange σ x y p i i' • E.leftTree ⟨p, i', j⟩ := by
      simp only [leftTree, Category.assoc]
      rw [← comp_whiskerRight, E.e_comp_exchange hS, sum_whiskerRight, Preadditive.comp_sum]
      simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    have h2 : E.rightTree ⟨q, k, l⟩ ≫ S y ◁ dagger (σ (S x) (S z)) =
        ∑ m, star (E.exchange σ x z q m l) • E.rightTree ⟨q, k, m⟩ := by
      have h3 : E.e l ≫ dagger (σ (S x) (S z)) = ∑ m, star (E.exchange σ x z q m l) • E.e m := by
        rw [← E.sum_daggerInner_smul_e hS (_ ≫ _)]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [daggerInner_comp_left, dagger_dagger, ← conj_daggerInner]
        rfl
      simp only [rightTree, Category.assoc]
      rw [← whiskerLeft_comp, h3, whiskerLeft_sum, Preadditive.comp_sum]
      simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    rw [← Category.assoc, h1, Preadditive.sum_comp, daggerInner_sum_left]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Linear.smul_comp, daggerInner_smul_left, ← Category.assoc, daggerInner_comp_left,
      IsUnitaryFusion.dagger_whiskerLeft, h2, ← conj_daggerInner, daggerInner_sum_left, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [daggerInner_smul_left, map_mul, conj_daggerInner, fSymbol, mul_assoc,
      mul_comm (daggerInner _ _)]
    exact congrArg (_ * ·) (congrArg (· * _) (star_star _).symm)
  · rw [hex, ← Category.assoc, E.leftTree_associator hS, Preadditive.sum_comp, daggerInner_sum_left,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    have h1 : E.rightTree ⟨r, g, h⟩ ≫ σ (S x) (S y ⊗ S z) =
        ∑ g', E.exchange σ x r u g g' • E.leftTree ⟨r, h, g'⟩ := by
      simp only [rightTree, leftTree, Category.assoc]
      rw [hσ, ← Category.assoc, E.e_comp_exchange hS, Preadditive.sum_comp]
      simp only [Linear.smul_comp]
    rw [Linear.smul_comp, ← Category.assoc, h1, Preadditive.sum_comp, daggerInner_smul_left,
      daggerInner_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [Linear.smul_comp, daggerInner_smul_left, fSymbol, fSymbol, mul_assoc]

omit [IsUnitaryFusion C] in
/-- The matrices of unitary exchanges have orthonormal rows. -/
theorem exchange_mul_conjTranspose (σ : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X) {a b : M}
    (h : σ (S a) (S b) ≫ dagger (σ (S a) (S b)) = 𝟙 _) (c : M) :
    E.exchange σ a b c * (E.exchange σ a b c)ᴴ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, ← daggerInner_eq_ite (E.e_comp_dagger i i')]
  trans daggerInner (E.e i ≫ σ (S a) (S b)) (E.e i' ≫ σ (S a) (S b))
  · rw [E.e_comp_exchange hS, daggerInner_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [daggerInner_smul_left, ← conj_daggerInner]
    rfl
  · rw [daggerInner_comp_left, Category.assoc, h, Category.comp_id]

omit [IsUnitaryFusion C] in
/-- The matrices of unitary exchanges have orthonormal columns. -/
theorem conjTranspose_mul_exchange (σ : ∀ X Y : C, X ⊗ Y ⟶ Y ⊗ X) {a b : M}
    (h : dagger (σ (S a) (S b)) ≫ σ (S a) (S b) = 𝟙 _) (c : M) :
    (E.exchange σ a b c)ᴴ * E.exchange σ a b c = 1 := by
  ext j j'
  rw [Matrix.mul_apply, Matrix.one_apply, ← daggerInner_eq_ite (E.e_comp_dagger j j')]
  trans daggerInner (E.e j ≫ dagger (σ (S a) (S b))) (E.e j' ≫ dagger (σ (S a) (S b)))
  · rw [← E.sum_daggerInner_smul_e hS (E.e j ≫ dagger (σ (S a) (S b))), daggerInner_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [daggerInner_smul_left, daggerInner_comp_left, dagger_dagger, ← conj_daggerInner,
      ← daggerInner_comp_left (E.e i)]
    rfl
  · rw [daggerInner_comp_left, dagger_dagger, Category.assoc, h, Category.comp_id]

/-- The hexagon equation for the inverse braiding. -/
theorem exchange_hexagon_clockwise [BraidedCategory C]
    (hβ : ∀ X Y : C, dagger (β_ X Y).hom = (β_ X Y).inv) (x y z u p q : M) (i : Fin (E.dim x y p))
    (j : Fin (E.dim p z u)) (k : Fin (E.dim y q u)) (l : Fin (E.dim z x q)) :
    let R := E.exchange fun X Y => (β_ X Y).hom
    ∑ i' : Fin (E.dim y x p), ∑ m : Fin (E.dim x z q), (R y x p)ᴴ i i' *
        E.fSymbol y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * (R z x q)ᴴ m l =
      ∑ r : M, ∑ g : Fin (E.dim x r u), ∑ h : Fin (E.dim y z r), ∑ g' : Fin (E.dim r x u),
        E.fSymbol x y z u ⟨p, i, j⟩ ⟨r, g, h⟩ * (R r x u)ᴴ g g' *
          E.fSymbol y z x u ⟨r, h, g'⟩ ⟨q, k, l⟩ := by
  have h (a b c : M) : (E.exchange (fun X Y => (β_ X Y).hom) b a c)ᴴ =
      E.exchange (fun X Y => (β_ Y X).inv) a b c := by
    ext i j
    change star (daggerInner (E.e j ≫ _) _) = daggerInner (E.e i ≫ _) _
    rw [daggerInner_comp_left, hβ]
    exact conj_daggerInner _ _
  simp only [h]
  refine E.exchange_hexagon hS _ (fun X Y Z f => ?_)
    (fun X Y Z => (BraidedCategory.hexagon_reverse_inv Y Z X).symm) x y z u p q i j k l
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, BraidedCategory.braiding_naturality_left]

/-- **The braiding of the fusion theory** of a unitary braided fusion category. -/
noncomputable def braiding [DecidableEq M] [BraidedCategory C]
    (hβ : ∀ X Y : C, dagger (β_ X Y).hom = (β_ X Y).inv) (d : M → M)
    (hd : ∀ a, Nonempty (ExactPairing (S a) (S (d a)))) : (E.theory hS d hd).Braiding where
  R := E.exchange fun X Y => (β_ X Y).hom
  R_mul_conjTranspose a b := E.exchange_mul_conjTranspose hS _ (by rw [hβ, Iso.hom_inv_id])
  conjTranspose_mul_R a b := E.conjTranspose_mul_exchange hS _ (by rw [hβ, Iso.inv_hom_id])
  hexagon := E.exchange_hexagon hS _ (fun _ _ _ f => BraidedCategory.braiding_naturality_right _ f)
    fun X Y Z => (BraidedCategory.hexagon_forward X Y Z).symm
  hexagon_clockwise := E.exchange_hexagon_clockwise hS hβ

end FusionTheory.OrthonormalSplittings
