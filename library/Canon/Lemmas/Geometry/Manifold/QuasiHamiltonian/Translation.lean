/-
Derivatives for the translation action of the non-zero reals on the plane.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Quaternion
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The non-zero reals translating the plane

`g` moves `(x, y)` to `(x + log |g|, y)`; the map `(x, y) ↦ exp y` is a map to `ℝˣ`.

* `LieGroup.expUnit`: the map `(x, y) ↦ exp y`.
* `LieGroup.hasMFDerivAt_translate`: the derivative at `1` of `g ↦ g • (x, y)`.
* `LieGroup.hasMFDerivAt_expUnit`: the derivative of the map to `ℝˣ`.
* `LieGroup.exists_orthogonalStructure_mul`: `X Y` is an invariant form on the Lie algebra of
  `ℝˣ`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup

/-- The map `(x, y) ↦ exp y` to the non-zero reals. -/
def expUnit (p : ℝ × ℝ) : ℝˣ :=
  Units.mk0 (Real.exp p.2) (Real.exp_ne_zero _)

/-- A map from the units of a normed algebra to a normed space has the derivative of its
extension to the algebra. -/
theorem hasMFDerivAt_of_units {R F : Type} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Rˣ → F} {g : R → F} {g' : R →L[ℝ] F} (x : Rˣ)
    (hf : ∀ u : Rˣ, f u = g u) (hg : HasFDerivAt g g' (x : R)) :
    HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, F) f x g' := by
  obtain rfl : f = g ∘ Units.val := funext hf
  refine ⟨hg.continuousAt.comp Units.continuous_val.continuousAt, ?_⟩
  have key : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, F) x (g ∘ Units.val)) g' (x : R) := by
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
    obtain ⟨u, rfl⟩ := hy
    show g ((extChartAt 𝓘(ℝ, R) x).symm (u : R) : R) = g u
    rw [Units.extChartAt_symm_val]
  exact key.hasFDerivWithinAt

/-- The derivative at `1` of `g ↦ (a + log |g|, b)` is `ξ ↦ (ξ, 0)`. -/
theorem hasMFDerivAt_translate (a b : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun g : ℝˣ => (a + Real.log g, b)) 1
      (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
  refine hasMFDerivAt_of_units 1 (g := fun t : ℝ => (a + Real.log t, b)) (fun _ => rfl) ?_
  have h := ((Real.hasDerivAt_log (one_ne_zero (α := ℝ))).const_add a).hasFDerivAt.prodMk
    (hasFDerivAt_const b (1 : ℝ))
  rw [Units.val_one]
  exact h.congr_fderiv (by ext <;> simp)

/-- The derivative of `(x, y) ↦ exp y` into the non-zero reals is `v ↦ exp y v₂`. -/
theorem hasMFDerivAt_expUnit (p : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) expUnit p
      (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  have hval : Units.val ∘ expUnit = fun p : ℝ × ℝ => Real.exp p.2 := rfl
  refine ⟨?_, ?_⟩
  · rw [Units.isOpenEmbedding_val.isInducing.continuousAt_iff, hval]
    fun_prop
  have h : HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.2)
      (Real.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (p := p)).exp
  exact h.hasFDerivWithinAt

/-- The map `(x, y) ↦ exp y` into the non-zero reals is smooth. -/
theorem contMDiff_expUnit : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ expUnit :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    ((Real.contDiff_exp.comp contDiff_snd).contMDiff)

/-- `X Y` is an inner product on the Lie algebra of `ℝˣ`, invariant since the group is abelian. -/
theorem exists_orthogonalStructure_mul :
    ∃ m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ, ∀ X Y : ℝ, m.form X Y = X * Y := by
  refine ⟨{
    form := LinearMap.mul ℝ ℝ
    nondegenerate := ⟨fun x h => (mul_one (@id ℝ x)).symm.trans (h (1 : ℝ)),
      fun y h => (one_mul (@id ℝ y)).symm.trans (h (1 : ℝ))⟩
    isSymm := ⟨fun x y => mul_comm (@id ℝ x) (@id ℝ y)⟩
    adjoint_invariant := fun P X Y => ?_ }, fun _ _ => rfl⟩
  have e : (fun A : ℝˣ => P * A * P⁻¹) = id := funext fun A => mul_inv_cancel_comm P A
  rw [adjointRep, e, mfderiv_id]
  rfl

end LieGroup
