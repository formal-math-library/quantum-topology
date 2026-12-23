/-
Two forms have one signature when their difference has large isotropic subspaces.
-/
import Canon.Lemmas.GordonLitherland.FormAlgebra
import Canon.Lemmas.Inertia.Gram

/-!
# Equal signatures from the block sum

If the block sum of an integral symmetric matrix and the negative of another one has, over the
rationals, isotropic subspaces as in `Matrix.signature_map_ratCast_eq_zero_of_isotropic_sup`,
then the two matrices have the same signature.

## Main results

* `Matrix.signature_eq_of_isotropic_sup`.
-/

namespace Matrix

open Module

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Equal signatures.**  The difference of two integral symmetric forms with isotropic
subspaces whose sum contains the orthogonal complement of their common part has signature zero,
so the forms have one signature. -/
theorem signature_eq_of_isotropic_sup {G : Matrix ι ι ℤ} {G' : Matrix κ κ ℤ} (hG : G.IsSymm)
    (hG' : G'.IsSymm) {P : Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ}
    (hP : P = fromBlocks (G.map (Int.cast : ℤ → ℚ)) 0 0 (-G'.map (Int.cast : ℤ → ℚ)))
    (N R R' : Submodule ℚ (ι ⊕ κ → ℚ)) (hNR : N ≤ R) (hNR' : N ≤ R')
    (hR : ∀ u ∈ R, ∀ v ∈ R, u ⬝ᵥ P *ᵥ v = 0) (hR' : ∀ u ∈ R', ∀ v ∈ R', u ⬝ᵥ P *ᵥ v = 0)
    (hN : ∀ u, (∀ v ∈ N, v ⬝ᵥ P *ᵥ u = 0) → u ∈ R ⊔ R') :
    (G.map (Int.cast : ℤ → ℝ)).signature = (G'.map (Int.cast : ℤ → ℝ)).signature := by
  have hsymm : P.IsSymm := by
    rw [hP]
    exact (hG.map _).fromBlocks (by simp) (hG'.map _).neg
  have h := signature_map_ratCast_eq_zero_of_isotropic_sup hsymm N R R' hNR hNR' hR hR' hN
  have hmap : P.map (algebraMap ℚ ℝ) =
      fromBlocks (G.map (Int.cast : ℤ → ℝ)) 0 0 (-G'.map (Int.cast : ℤ → ℝ)) := by
    rw [hP]
    ext (i | i) (j | j) <;> simp
  rw [hmap, signature, posInertia_fromBlocks_zero, negInertia_fromBlocks_zero,
    ← negInertia_eq_posInertia_neg, ← posInertia_eq_negInertia_neg] at h
  simp only [signature]
  push_cast at h ⊢
  linarith

end Matrix
