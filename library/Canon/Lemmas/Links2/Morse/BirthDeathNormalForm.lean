import Canon.Geometry.Manifold.MorseTheory.FramedFunction
import Canon.Lemmas.Links2.FramedFunction.Coordinates
import Canon.Published2.BirthDeath.Singularity

/-!
# Two normal forms of a birth–death singularity

`Manifold.IsBirthDeathPoint` has the coordinate that enters by its cube in the last place, and
`Published2.BirthDeath.IsSingularity` in the first one.

## Main results

* `Published2.BirthDeath.isSingularity_iff_isBirthDeathPoint`: both say the same.
-/

open Set Manifold
open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {p : M}

/-- The two normal forms agree after a cyclic permutation of the coordinates. -/
theorem unfolding_eq_birthDeathNormalForm (n m : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    unfolding n m 0 x = birthDeathNormalForm n m fun i => x (finRotate (n + 1) i) := by
  simp [unfolding, birthDeathNormalForm, morseNormalForm, add_comm]

/-- **The two definitions of a birth–death singularity agree.** -/
theorem isSingularity_iff_isBirthDeathPoint {m : ℕ} :
    IsSingularity I f p m ↔ Manifold.IsBirthDeathPoint I f p m := by
  constructor
  · rintro ⟨n, φ, hm, hp, h0, hf⟩
    let A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] E :=
      ((φ.isLocalDiffeomorphAt _ _ _ hp).mfderivToContinuousLinearEquiv (by simp)).symm
    let e : Module.Basis (Fin (n + 1)) ℝ E := .ofEquivFun (A.symm.toLinearEquiv.trans
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).toLinearEquiv.trans
        (LinearEquiv.funCongrLeft ℝ ℝ (finRotate (n + 1)))))
    refine ⟨n, e, φ.trans A.toDiffeomorph.toPartialDiffeomorph, ⟨hp, trivial⟩,
      (congrArg A h0).trans A.map_zero, hm, fun y hy => ?_⟩
    rw [hf y hy.1, unfolding_eq_birthDeathNormalForm]
    refine congrArg (fun x => f p + birthDeathNormalForm n m x) (funext fun i => ?_)
    change φ y (finRotate (n + 1) i) = A.symm (A (φ y)) (finRotate (n + 1) i)
    rw [A.symm_apply_apply]
  · rintro ⟨n, e, φ, hp, h0, hm, hf⟩
    let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := (e.equivFun.trans
      ((LinearEquiv.funCongrLeft ℝ ℝ (finRotate (n + 1)).symm).trans
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toLinearEquiv)).toContinuousLinearEquiv
    refine ⟨n, φ.trans A.toDiffeomorph.toPartialDiffeomorph, hm, ⟨hp, trivial⟩,
      (congrArg A h0).trans A.map_zero, fun y hy => ?_⟩
    rw [hf y hy.1, unfolding_eq_birthDeathNormalForm]
    refine congrArg (fun x => f p + birthDeathNormalForm n m x) (funext fun i => ?_)
    change e.repr (φ y) i = e.repr (φ y) ((finRotate (n + 1)).symm (finRotate (n + 1) i))
    rw [Equiv.symm_apply_apply]

end Published2.BirthDeath
