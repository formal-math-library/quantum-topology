/-
The weights of the torus on the tangent lines of the invariant curves of a toric threefold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.GromovWitten.ToricSpace.Action

/-!
# The weights on the tangent lines at the fixed points

The invariant curves through a fixed point of the toric threefold are the axes of the chart of its
triangle.  The torus that fixes the volume form acts on these lines by the tangent weights.

## Main results

* `GromovWitten.ToricTriangulation.exists_smul_chartMap_tangentWeight`
-/

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- **The torus acts on the invariant curve of a side by the tangent weight.**  A one-parameter
subgroup `z ↦ (z ^ n p)` of the torus that fixes the volume form has the velocity `∑ n p • p`, and it
multiplies the coordinate of the curve by the power of `z` which the weight takes there. -/
theorem exists_smul_chartMap_tangentWeight (σ : Fin X.numTriangles) (i : Fin 3) :
    ∃ w : ℤ × ℤ →ₗ[ℤ] ℤ, X.tangentWeight σ i =
        w (1, 0) * equivariantParameter 0 + w (0, 1) * equivariantParameter 1 ∧
      ∀ n : X.Vertex → ℤ, ∑ p, n p = 0 → ∀ (z : Circle) (u : ℂ),
        (fun p => z ^ n p) • X.chartMap σ (Pi.single (i + 2) u) =
          X.chartMap σ (Pi.single (i + 2) ((z ^ w (∑ p, n p • p.1) : Circle) * u)) := by
  let w : ℤ × ℤ →ₗ[ℤ] ℤ :=
    ((X.vertex σ i).2 - (X.vertex σ (i + 1)).2) • .fst ℤ ℤ ℤ +
      ((X.vertex σ (i + 1)).1 - (X.vertex σ i).1) • .snd ℤ ℤ ℤ
  have hw (q : ℤ × ℤ) : X.bary σ (i + 2) q =
      w q + planeDet (X.vertex σ i) (X.vertex σ (i + 1)) := by
    rw [bary, (by decide : ∀ i : Fin 3, i + 2 + 1 = i) i,
      (by decide : ∀ i : Fin 3, i + 2 + 2 = i + 1) i]
    simp only [w, planeDet, Prod.fst_sub, Prod.snd_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring
  refine ⟨w, ?_, fun n hn z u => ?_⟩
  · simp only [tangentWeight, w, Prod.fst_sub, Prod.snd_sub, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    push_cast
    ring
  · have h : chartCharacter σ (i + 2) (fun p => z ^ n p) = z ^ w (∑ p, n p • p.1) := by
      have h1 : ∑ p : X.Vertex, n p * X.bary σ (i + 2) p.1 = w (∑ p, n p • p.1) := by
        simp only [hw, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hn, zero_mul, add_zero,
          map_sum, map_smul, smul_eq_mul]
      simp only [chartCharacter, MonoidHom.mk'_apply, ← zpow_mul, ← h1]
      exact (map_sum (zmultiplesHom (Additive Circle) (.ofMul z)) _ _).symm
    rw [smul_chartMap, ← h]
    refine congrArg _ (funext fun j => ?_)
    obtain rfl | hj := eq_or_ne j (i + 2)
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]

end GromovWitten.ToricTriangulation
