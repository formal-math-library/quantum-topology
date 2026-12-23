/-
Completed products of categories with one generator.
-/
import Canon.HandleCalculus.CompletedTensor

/-!
# Completed products of categories with one generator

If `x` generates `C` and `y` generates `D` under finite sums and direct summands, then `x ⊠ y`
generates the completed product of `C` and `D`: for the module categories of two algebras, the
pure tensor of the free modules of rank one generates.

## Main results

* `HandleCalculus.CompletedTensor.CompletedBox.exists_retract_pure_generators`.
-/

universe u w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory TensorProduct
open scoped CategoryTheory.Prod

noncomputable section

namespace HandleCalculus.CompletedTensor.CompletedBox

variable {k : Type u} [Field k] {S : TensorAssociator (TwoVect.{u, u, u + 1} k)}
  (B : CompletedBox S) {C D : TwoVect.{u, u, u + 1} k} (x : Ob C) (y : Ob D)

/-- A finite sum of composites through one object is such a sum over some `Fin n`. -/
theorem exists_retract_of_fintype {E : Type w} [Category E] [Preadditive E] {Z p : E}
    {ι : Type*} [Fintype ι] (into : ι → (Z ⟶ p)) (back : ι → (p ⟶ Z))
    (h : ∑ i, into i ≫ back i = 𝟙 Z) :
    ∃ (n : ℕ) (into : Fin n → (Z ⟶ p)) (back : Fin n → (p ⟶ Z)),
      ∑ i, into i ≫ back i = 𝟙 Z :=
  ⟨Fintype.card ι, fun i => into ((Fintype.equivFin ι).symm i),
    fun i => back ((Fintype.equivFin ι).symm i),
    ((Fintype.equivFin ι).symm.sum_comp fun i => into i ≫ back i).trans h⟩

/-- If `x` and `y` generate their categories under finite sums and summands, then `x ⊠ y`
generates the completed product. -/
theorem exists_retract_pure_generators
    (hx : ∀ z : Ob C, ∃ (n : ℕ) (into : Fin n → (z ⟶ x)) (back : Fin n → (x ⟶ z)),
      ∑ i, into i ≫ back i = 𝟙 z)
    (hy : ∀ z : Ob D, ∃ (n : ℕ) (into : Fin n → (z ⟶ y)) (back : Fin n → (y ⟶ z)),
      ∑ i, into i ≫ back i = 𝟙 z)
    (Z : Ob (S.tensorObj C D)) :
    ∃ (n : ℕ) (into : Fin n → (Z ⟶ B.pure x y)) (back : Fin n → (B.pure x y ⟶ Z)),
      ∑ i, into i ≫ back i = 𝟙 Z := by
  obtain ⟨n, X, Y, into, back, hsum⟩ := (B.isCompletedProduct C D).exists_retract Z
  choose p a a' ha using fun i => hx (X i)
  choose q b b' hb using fun i => hy (Y i)
  refine exists_retract_of_fintype (ι := Σ i, Fin (p i) × Fin (q i))
    (fun s => into s.1 ≫ B.pureHom (a s.1 s.2.1) (b s.1 s.2.2))
    (fun s => B.pureHom (a' s.1 s.2.1) (b' s.1 s.2.2) ≫ back s.1) ?_
  have key : ∀ i, ∑ j : Fin (p i) × Fin (q i),
      B.pureHom (a i j.1) (b i j.2) ≫ B.pureHom (a' i j.1) (b' i j.2) =
        𝟙 (B.pure (X i) (Y i)) := by
    intro i
    obtain ⟨e, he⟩ := (B.isCompletedProduct C D).exists_homEquiv (X i) (X i) (Y i) (Y i)
    have hc : ∀ j : Fin (p i) × Fin (q i),
        B.pureHom (a i j.1) (b i j.2) ≫ B.pureHom (a' i j.1) (b' i j.2) =
          e ((a i j.1 ≫ a' i j.1) ⊗ₜ[k] (b i j.2 ≫ b' i j.2)) := fun j =>
      ((B.box C D).map_comp (a i j.1 ×ₘ b i j.2) (a' i j.1 ×ₘ b' i j.2)).symm.trans (he _ _).symm
    rw [Finset.sum_congr rfl fun j _ => hc j, ← map_sum, Fintype.sum_prod_type]
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, ha, hb]
    exact (he _ _).trans ((B.box C D).map_id (X i, Y i))
  rw [Fintype.sum_sigma]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
  have h1 : ∀ j : Fin (p i) × Fin (q i),
      (into i ≫ B.pureHom (a i j.1) (b i j.2)) ≫ B.pureHom (a' i j.1) (b' i j.2) ≫ back i =
        into i ≫ (B.pureHom (a i j.1) (b i j.2) ≫ B.pureHom (a' i j.1) (b' i j.2)) ≫ back i :=
    fun j => by simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    key i, Category.id_comp]

end HandleCalculus.CompletedTensor.CompletedBox
