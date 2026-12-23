/-
Dual bases of the sections of a self-paired bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GeneralizedInverse
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramRange

/-!
# Dual sections

The bundle of a self-paired matrix of coefficients over an affine base has finitely many sections
and as many dual ones: the inner products with the dual ones are the coordinates of a vector in the
sections.

## Main results

* `HopfAlgebra.AffineTorsor.exists_dual_rows`
-/

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}

/-- **Sections and dual sections.** -/
theorem exists_dual_rows (P : AffineTorsor k H B) (hc : FDComod.IsComatrix (k := k) c)
    (hσ : IsSelfPairing c σ) : ∃ (a : ℕ) (v w : Fin a → P.rows c),
      ∀ i l, ∑ p, (w p : Fin n → P) (σ i) * (v p : Fin n → P) l = if i = l then 1 else 0 := by
  have : Module.Finite B (P.rows c) := P.isTorsor.finite_equivariantRows hc
  obtain ⟨a, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Module.Finite.fg_top (R := B) (M := P.rows c))
  choose G hG using fun i j ↦ P.exists_algebraMap_eq_pairing hσ (v i) (v j)
  obtain ⟨K, hK⟩ := Matrix.exists_mul_mul_eq_self_of_minors (Matrix.of G) n
    (span_det_gram_eq_top (fun i j ↦ hG i j) hc hv) (det_gram_submatrix_eq_zero fun i j ↦ hG i j)
  refine ⟨a, v, fun p ↦ ∑ q, K q p • v q, fun i l ↦ ?_⟩
  obtain ⟨W, hW⟩ := P.exists_inverse_rows v hc hv
  obtain ⟨W', hW'⟩ := exists_inverse_paired (σ := σ) hc hv
  set V := Matrix.of fun i l ↦ (v i : Fin n → P) l
  set U := Matrix.of fun l j ↦ (v j : Fin n → P) (σ l)
  have h1 : (Matrix.of G).map (algebraMap B P) = V * U := map_gram_eq_mul fun i j ↦ hG i j
  have h2 : U * K.map (algebraMap B P) * V = 1 := by
    have h3 := congrArg (fun M ↦ W * M.map (algebraMap B P) * W') hK
    simp only [Matrix.map_mul, h1] at h3
    calc U * K.map (algebraMap B P) * V
        = W * V * (U * K.map (algebraMap B P) * V) * (U * W') := by rw [hW, hW', one_mul, mul_one]
      _ = W * (V * U * K.map (algebraMap B P) * (V * U)) * W' := by simp only [Matrix.mul_assoc]
      _ = W * V * (U * W') := by rw [h3]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW, hW', one_mul]
  have h3 := congrFun (congrFun h2 i) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Matrix.mul_apply, U, V, Algebra.smul_def, mul_comm]

end HopfAlgebra.AffineTorsor
