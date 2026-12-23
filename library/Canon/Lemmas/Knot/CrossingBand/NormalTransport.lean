/-
Transporting a unit normal field by a diffeomorphism and back.
-/
import Canon.Lemmas.Knot.SeifertMatrixTransport

/-!
# Transport of a unit normal by a diffeomorphism and its inverse

`Knot.transportUnitNormal Φ ν` is the unit normal field of the image under a diffeomorphism `Φ`
of `ℝ³` of a surface with unit normal field `ν`.  Transporting by the inverse of `Φ` and then by
`Φ` gives the field back wherever it has length one.

## Main results

* `Knot.transportUnitNormal_of_eq_transportUnitNormal_symm`: if `N` is, at the preimage of `q`,
  the transport of `ν` by the inverse of `Φ`, and `ν q` has length one, then the transport of `N`
  by `Φ` is `ν` at `q`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- Transporting a unit normal back and forth gives it back: if `N` is, at the preimage of `q`,
the transport of `ν` by the inverse of `Φ`, and `ν q` has length one, then the transport of `N`
by `Φ` is `ν` at `q`. -/
theorem transportUnitNormal_of_eq_transportUnitNormal_symm
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    {ν N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {q : EuclideanSpace ℝ (Fin 3)}
    (h1 : ‖ν q‖ = 1) (hN : N (Φ.symm q) = transportUnitNormal Φ.symm ν (Φ.symm q)) :
    transportUnitNormal Φ N q = ν q := by
  have hq : Φ.symm.symm (Φ.symm q) = q := Φ.apply_symm_apply q
  have hν : ‖ν (Φ.symm.symm (Φ.symm q))‖ = 1 := by rw [hq, h1]
  have hM : transportNormal Φ.symm ν (Φ.symm q) ≠ 0 := transportNormal_ne_zero Φ.symm hν
  have hl : 0 < ‖transportNormal Φ.symm ν (Φ.symm q)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hM)
  have hN1 : ‖N (Φ.symm q)‖ = 1 := by rw [hN, norm_transportUnitNormal Φ.symm hν]
  have hT : transportNormal Φ N q = ‖transportNormal Φ.symm ν (Φ.symm q)‖⁻¹ • ν q := by
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_transportNormal, hN, transportUnitNormal_eq Φ.symm hν, inner_smul_left,
      inner_smul_left, inner_transportNormal, hq]
    exact congrArg (fun x => _ * inner ℝ (ν q) x) (fderiv_diffeo_comp_symm Φ q w)
  rw [transportUnitNormal_eq Φ hN1, hT, norm_smul, h1, mul_one, Real.norm_of_nonneg hl.le,
    smul_smul, inv_mul_cancel₀ hl.ne', one_smul]

end Knot
