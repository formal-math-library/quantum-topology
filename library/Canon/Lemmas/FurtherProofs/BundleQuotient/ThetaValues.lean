/-
The determinant is not zero where sections are determined by their values at the marked points.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Theta
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Determinants and values at points of a torsor

For a bundle over a field with points `p i` over the marked points, `theta l l` is not zero exactly
if `r`-tuples of combinations of the sections are determined by their values at the points `p i` for
the covectors `l`.

## Main statements

* `BundleQuotient.Setting.theta_ne_zero_iff`
-/

open TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace BundleQuotient.Setting

variable {k H K : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  (D : Setting C H) [Field K] [Algebra k K] {T : TwoChartTorsor H C K}
  {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {G₀ G₁}

/-- The determinant is not zero exactly if the values at points of the torsor determine the
combinations of the sections. -/
theorem theta_ne_zero_iff (hG : T.IsGram D.σ w G₀ G₁) {p : Fin (D.r * D.e) → T.P₀ →ₐ[k] K}
    (hp : ∀ i b, p i (algebraMap _ T.P₀ b) = D.eval i b) (l : Fin (D.r * D.e) → Fin D.r → k) :
    D.theta l l G₀ ≠ 0 ↔ ∀ u : Fin D.r → Fin D.a → K,
      (∀ i s, ∑ t, ∑ j, algebraMap k K (l i t) * u t j * p i ((w j).1.1 s) = 0) → u = 0 := by
  obtain ⟨ε, s, h⟩ := D.exists_map_theta_eq hG (f := RingHom.id K)
    (y := fun i ↦ (p i : T.P₀ →+* K)) hp
  have hs : ((s : ℤ) : K) ≠ 0 := ((Units.map (Int.castRingHom K : ℤ →* K)) s).ne_zero
  have hv (u : Fin D.r → Fin D.a → K) (q) : Matrix.vecMul (fun z : Fin D.r × Fin D.a ↦ u z.1 z.2)
      ((D.valueMatrix (RingHom.id K) (fun i ↦ (p i : T.P₀ →+* K)) w l).submatrix id ε) q =
        ∑ t, ∑ j, algebraMap k K (l (ε q).1 t) * u t j * p (ε q).1 ((w j).1.1 (ε q).2) := by
    simp only [Matrix.vecMul, dotProduct, valueMatrix, Fintype.sum_prod_type,
      Matrix.submatrix_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [id, RingHom.id_apply, RingHom.coe_coe]
      ring
  have h1 := h l l
  rw [RingHom.id_apply] at h1
  rw [h1, mul_ne_zero_iff_right hs, mul_self_ne_zero, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  push Not
  refine ⟨fun hN u hu ↦ ?_, fun hu ρ hρ h0 ↦ hρ ?_⟩
  · by_contra hne
    refine hN (fun z ↦ u z.1 z.2) (fun h0 ↦ hne ?_) (funext fun q ↦ (hv u q).trans (hu _ _))
    exact funext fun t ↦ funext fun j ↦ congrFun h0 (t, j)
  · have := hu (fun t j ↦ ρ (t, j)) fun i s ↦ by
      have := hv (fun t j ↦ ρ (t, j)) (ε.symm (i, s))
      rw [ε.apply_symm_apply] at this
      exact this.symm.trans (congrFun h0 _)
    exact funext fun z ↦ congrFun (congrFun this z.1) z.2

end BundleQuotient.Setting
