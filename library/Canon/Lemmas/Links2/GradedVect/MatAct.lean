import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.VecG.Untwisted

/-!
# Matrices that act on families of vectors

The matrix of a morphism of graded vector spaces acts on families of vectors indexed by the
homogeneous bases (`TensorCat.VecG.matAct`). Here are the rules for families of families, for
tensor products with a fixed vector and for tensor products of morphisms.
-/

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u v

variable {k : Type u} {m : Type u} [AddCommGroup m]

/-- A matrix acts on families of families in each place separately. -/
theorem matAct_pi [CommRing k] [Module k m] {ι κ μ : Type} [Fintype ι] (A : Matrix ι κ k)
    (v : ι → μ → m) (j : κ) (l : μ) :
    matAct (μ → m) A v j l = matAct m A (fun i => v i l) j := by
  simp [matAct_apply]

/-- The tensor product with a vector `y` commutes with the action of a matrix `A`, also when `y` is
replaced by another vector in each place `i` where the entry of `A` vanishes. -/
theorem tmul_matAct [CommRing k] [Module k m] {ι κ : Type} [Fintype ι] {X : Type u}
    [AddCommGroup X] [Module k X] (A : Matrix ι κ k) (x : ι → X) (y : X) (w : ι → m) (j : κ)
    (h : ∀ i, A i j ≠ 0 → x i = y) :
    y ⊗ₜ[k] matAct m A w j = matAct (X ⊗[k] m) A (fun i => x i ⊗ₜ[k] w i) j := by
  rw [matAct_apply, matAct_apply, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : A i j = 0
  · rw [hi, zero_smul, zero_smul, TensorProduct.tmul_zero]
  · rw [h i hi, TensorProduct.tmul_smul]

variable [Field k] [Module k m] {G : Type v} [Group G] {V W : UntwistedVecG k G}

/-- The tensor product of a morphism with an object on the right acts on the first index. -/
theorem matAct_whiskerRight (f : V ⟶ W) (U : UntwistedVecG k G) (w : V.1.ι × U.1.ι → m)
    (p : W.1.ι × U.1.ι) :
    matAct m (mat (f ▷ U)) w p = matAct m (mat f) (fun i => w (i, p.2)) p.1 := by
  have h := matAct_kronecker m (mat f) (1 : Matrix U.1.ι U.1.ι k) w p.1 p.2
  rw [matAct_one] at h
  exact h.trans (matAct_pi _ _ _ _)

/-- The tensor product of a morphism with an object on the left acts on the second index. -/
theorem matAct_whiskerLeft (f : V ⟶ W) (U : UntwistedVecG k G) (w : U.1.ι × V.1.ι → m)
    (p : U.1.ι × W.1.ι) :
    matAct m (mat (U ◁ f)) w p = matAct m (mat f) (fun i => w (p.1, i)) p.2 := by
  have h := matAct_kronecker m (1 : Matrix U.1.ι U.1.ι k) (mat f) w p.1 p.2
  rw [matAct_one] at h
  exact h

end TensorCat.VecG
