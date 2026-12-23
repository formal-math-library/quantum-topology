/-
The representations of the Hecke algebras on the tensor powers of an object of a ∗-category.
-/
import Canon.Hecke.Star
import Canon.Lemmas.Hecke.Basic
import Canon.Lemmas.Links3.TensorCat.MonoidalStar
import Canon.Published3.KazhdanWenzl.HeckeRepresentation

/-!
# Hecke algebras on the tensor powers of an object of a ∗-category

The representation of the Hecke algebra that is given by a projection of `X ⊗ X` carries the star
operation of the Hecke algebra to the adjoint.

* `dagger_adjacent`: the adjoint of an endomorphism on two neighbouring factors.
* `idempotentRep_star`: the representation given by a projection preserves the star.
-/

namespace Published3.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep HeckeAlgebraB IsMonoidalStarCategory
open TensorCat TensorCat.DaggerCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsMonoidalStarCategory C] {X : C}

/-- The adjoint of an endomorphism of `X ⊗ X` on two neighbouring factors of a tensor power. -/
theorem dagger_adjacent (a : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin (n - 1)),
    dagger (adjacent a n i : tensorPow X n ⟶ tensorPow X n) = adjacent (dagger a) n i
  | 0, i => i.elim0
  | 1, i => i.elim0
  | n + 2, i => by
    induction i using Fin.cases with
    | zero =>
      change dagger ((α_ _ _ _).inv ≫ a ▷ _ ≫ (α_ _ _ _).hom) =
        (α_ _ _ _).inv ≫ dagger a ▷ _ ≫ (α_ _ _ _).hom
      rw [dagger_comp, dagger_comp, dagger_whiskerRight, dagger_associator, dagger_associator_inv,
        Category.assoc]
    | succ j => exact (dagger_whiskerLeft X _).trans (congrArg (X ◁ ·) (dagger_adjacent a (n + 1) j))

omit [MonoidalCategory C] [IsMonoidalStarCategory C] in
/-- A representation of the Hecke algebra preserves the star if it sends the idempotent generators
to self-adjoint endomorphisms. -/
theorem map_star_of_idem {Y : C} {q : ℂ} (hq : 1 + q ≠ 0) {n : ℕ}
    {s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n} (hs : IsStarStructure q s)
    (θ : HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ] End Y)
    (hθ : ∀ i, dagger (θ (idem q i) : Y ⟶ Y) = θ (idem q i)) (x : HeckeAlgebraB ℂ (q - 1) q n) :
    θ (s x) = dagger (θ x : Y ⟶ Y) := by
  have h1 : s 1 = 1 := by simpa [hs.2.2.2.1 1] using (hs.2.2.1 (s 1) 1).symm
  have hsmul (c : ℂ) : θ (s (c • 1)) = dagger (θ (c • 1) : Y ⟶ Y) := by
    rw [hs.2.1, h1, map_smul, map_smul, map_one]
    exact ((dagger_smul c (𝟙 Y)).trans (congrArg _ (dagger_id Y))).symm
  have hadd {x y} (hx : θ (s x) = dagger (θ x : Y ⟶ Y)) (hy : θ (s y) = dagger (θ y : Y ⟶ Y)) :
      θ (s (x + y)) = dagger (θ (x + y) : Y ⟶ Y) := by
    rw [hs.1, map_add, map_add, hx, hy]
    exact (map_add dagger _ _).symm
  induction x using induction_on with
  | scalar c => rw [Algebra.algebraMap_eq_smul_one, hsmul]
  | gen i =>
    have hT : T (q - 1) q i = q • 1 + (-(1 + q)) • idem q i := by
      rw [idem, smul_smul, neg_mul, mul_inv_cancel₀ hq, neg_one_smul]
      abel
    rw [hT]
    refine hadd (hsmul q) ?_
    rw [hs.2.1, hs.2.2.2.2, map_smul, map_smul]
    exact ((dagger_smul _ _).trans (congrArg _ (hθ i))).symm
  | add x y hx hy => exact hadd hx hy
  | mul x y hx hy =>
    rw [hs.2.2.1, map_mul, map_mul, hx, hy]
    exact (dagger_comp (θ y : Y ⟶ Y) (θ x : Y ⟶ Y)).symm

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The representation of the Hecke algebra given by a projection preserves the star.** -/
theorem idempotentRep_star {q γ : ℂ} (hγ : γ * (1 + q) ^ 2 = q) {a : X ⊗ X ⟶ X ⊗ X}
    (ha : a ≫ a = a) (hrel : BraidRelation γ a) (had : dagger a = a) {n : ℕ}
    {s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n} (hs : IsStarStructure q s)
    (x : HeckeAlgebraB ℂ (q - 1) q n) :
    idempotentRep q γ hγ a ha hrel n (s x) =
      dagger (idempotentRep q γ hγ a ha hrel n x : tensorPow X n ⟶ tensorPow X n) := by
  have hq : 1 + q ≠ 0 := fun h => by
    have h0 : q = 0 := by rw [← hγ, h, zero_pow two_ne_zero, mul_zero]
    exact one_ne_zero (by rw [← h, h0, add_zero])
  refine map_star_of_idem hq hs _ (fun i => ?_) x
  rw [show idempotentRep q γ hγ a ha hrel n (idem q i) = adjacent a n i by
    rw [idem, map_smul, map_sub, map_smul, map_one, idempotentRep, heckeRep, lift_T,
      adjacent_generator, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hq, one_smul],
    dagger_adjacent, had]

end Published3.KazhdanWenzl
