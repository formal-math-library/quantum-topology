/-
The space of perturbations of a family is a separable Banach space.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The Banach space of a family of perturbations

Multiplying the coefficients by the weights identifies the elements of a family, with the norm
`∑ C i |π i|`, with the space `ℓ¹` of summable sequences; so they form a separable Banach space.

* `InstantonFloer.Closed.PerturbationFamily.completeSpace_element`.
* `InstantonFloer.Closed.PerturbationFamily.separableSpace_element`.
-/

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace InstantonFloer.Closed

/-- The space of summable sequences is separable. -/
theorem separableSpace_lp_one :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ => ℝ) 1) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  set S : Set (lp (fun _ : ℕ => ℝ) 1) := Set.range fun i => lp.single 1 i (1 : ℝ)
  have hS : TopologicalSpace.IsSeparable S := (Set.countable_range _).isSeparable
  refine (hS.span (R := ℝ)).closure.mono fun f _ => ?_
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.one_ne_top f)
    (Filter.Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have he : lp.single (E := fun _ : ℕ => ℝ) 1 i (f i) =
      f i • lp.single (E := fun _ : ℕ => ℝ) 1 i (1 : ℝ) := by
    refine lp.ext (funext fun j => ?_)
    by_cases h : j = i <;> simp [h]
  exact he ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

namespace PerturbationFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- Multiplication by the weights: from the elements to the summable sequences. -/
def toLp : P.Element ≃ lp (fun _ : ℕ => ℝ) 1 where
  toFun π := ⟨fun i => P.weight i * π.1 i, memℓp_gen <| by
    simpa [abs_mul, abs_of_pos (P.weight_pos _)] using Element.summable P π⟩
  invFun f := ⟨fun i => (P.weight i)⁻¹ * f i, by
    have h := (lp.memℓp f).summable (by simp)
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h
    refine (h.congr fun i => ?_ : Summable fun i => P.weight i * |(P.weight i)⁻¹ * f i|)
    rw [abs_mul, abs_inv, abs_of_pos (P.weight_pos i),
      mul_inv_cancel_left₀ (P.weight_pos i).ne']⟩
  left_inv π := Subtype.ext <| funext fun i => inv_mul_cancel_left₀ (P.weight_pos i).ne' _
  right_inv f := lp.ext <| funext fun i => mul_inv_cancel_left₀ (P.weight_pos i).ne' _

/-- Multiplication by the weights preserves distances. -/
theorem isometry_toLp : Isometry P.toLp := by
  refine Isometry.of_dist_eq fun π π' => ?_
  rw [dist_eq_norm, dist_eq_norm, lp.norm_eq_tsum_rpow (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  refine tsum_congr fun i => ?_
  change |P.weight i * π.1 i - P.weight i * π'.1 i| = P.weight i * |(π - π').1 i|
  rw [← mul_sub, abs_mul, abs_of_pos (P.weight_pos i)]
  rfl

/-- **The elements of a family are a Banach space.** -/
theorem completeSpace_element : CompleteSpace P.Element :=
  (IsometryEquiv.mk P.toLp P.isometry_toLp).completeSpace_iff.2 inferInstance

/-- **The elements of a family are separable.** -/
theorem separableSpace_element : TopologicalSpace.SeparableSpace P.Element :=
  have := separableSpace_lp_one
  (IsometryEquiv.mk P.toLp P.isometry_toLp).symm.surjective.denseRange.separableSpace
    (IsometryEquiv.mk P.toLp P.isometry_toLp).symm.continuous

end PerturbationFamily

end InstantonFloer.Closed
