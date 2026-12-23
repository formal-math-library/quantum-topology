/-
The constant trajectory at the trivial connection of the three-sphere.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantData
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularOnto
import Canon.Lemmas.GaugeAnalysis.SphereGeneric

/-!
# A regular trajectory on the three-sphere

The shifted operator at a non-degenerate critical point has no kernel for small shifts, so the
constant path at such a point is transversely cut out; the trivial connection of the three-sphere
is one.

* `GaugeAnalysis.exists_shift_injective`: the small shifts.
* `GaugeAnalysis.isRegular_const`, `GaugeAnalysis.isRegular_zero_sphere`: the constant trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder UniformSpace

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α : Form M}

omit [ConnectedSpace M] in
/-- At a non-degenerate point a small shift of the function row leaves no kernel. -/
theorem exists_shift_injective (hα : IsConnection α) (hαn : IsNondegenerate P π α) :
    ∃ μ > 0, ∀ p : ℝ, p ≠ 0 → |p| < μ →
      Function.Injective (shiftedHessianEnd P π hα p 0) := by
  obtain ⟨μ, hμ, h⟩ := exists_shiftedEndBasis P π hα hαn
  refine ⟨μ, hμ, fun p hp0 hp => (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  obtain ⟨ι, b, ev, lam, hb, heig, hgap, -⟩ :=
    h p 0 |p| le_rfl (by simp [abs_nonneg])
  have hs : (shiftedHessianEnd P π hα p 0).IsSymmetric :=
    (solvableOperator_hessianEnd P π hα).isSymmetric.add
      ((isSymmetric_functionEnd.smul (RCLike.conj_to_real)).add
        (isSymmetric_formPart.smul (RCLike.conj_to_real)))
  have hne : ∀ k, lam k ≠ 0 := fun k hk => (hgap k).elim (fun e => hp0 (e ▸ hk)) fun e => by
    rw [hk, abs_zero] at e
    linarith
  refine Completion.coe_eq_zero_iff.1 ((b.repr.map_eq_zero_iff).1 (lp.ext (funext fun k => ?_)))
  rw [HilbertBasis.repr_apply_apply, ← hb k, toCompletion_apply, Completion.inner_coe]
  refine (mul_eq_zero.1 ?_).resolve_left (hne k)
  rw [← real_inner_smul_left, ← heig, hs, hu, inner_zero_right]

/-- **The constant path at a non-degenerate critical point is transversely cut out.** -/
theorem isRegular_const (hα : α ∈ criticalSet P π) (hαn : IsNondegenerate P π α) :
    IsRegular P π fun _ => α := by
  obtain ⟨μ, hμ, hinj⟩ := exists_shift_injective hα.1 hαn
  have hr : 0 < μ / 4 := by positivity
  have hd : ∀ j, IsBddSmooth j fun t => -2 * (μ / 4) * Real.tanh t := fun j => by
    simpa using (isBddSmooth_tanh j).map ((-2 * (μ / 4)) • ContinuousLinearMap.id ℝ ℝ)
  have h : IsFlowLine P π α α fun _ => α := isFlowLine_const P π hα
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P π hα.1 h.1
    (isBddPairPath_sub_of_isFlowLine h hα.1 hα.1 hα.1) hd
    (fun j => isBddSmooth_const (0 : ℝ) j)
  exact isRegular_of_forall_eq h hα.1 hα.1 hB (exists_rate_tanh (μ / 4)) hαn hαn
    (exists_damping_tanh hr.le)
    (hinj _ (by positivity) (by rw [abs_of_pos (by positivity)]; linarith))
    (hinj _ (by simp [hμ.ne']) (by rw [abs_of_neg (by linarith)]; linarith)) fun _ => rfl

/-- **The constant trajectory at the trivial connection of the three-sphere is transversely cut
out.** -/
theorem isRegular_zero_sphere (π : sphereFamily.Element) :
    IsRegular sphereFamily π fun _ => 0 :=
  have : ConnectedSpace Manifold.RoundThree := isIntegralHomologySphere_unitSphere.2.2.2.2.1
  isRegular_const (hasOnlyTrivialReducible_sphereFamily π).1 (isNondegenerate_zero_sphere π)

end GaugeAnalysis

end
