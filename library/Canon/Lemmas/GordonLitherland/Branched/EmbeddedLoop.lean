/-
Closed curves of an open set of space and embedded ones.
-/
import Canon.Knot.Basic
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Skein.Homotopy.Dense

/-!
# Embedded curves near a closed curve

In an open set of `ℝ³` a closed curve is deformed along segments to a smooth embedded one, as
embedded curves are dense among closed curves.

## Main results

* `Knot.GordonLitherland.exists_link_segment_subset`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot.GordonLitherland

/-- A closed curve in an open set of `ℝ³` is joined inside the set, by segments between points of
one parameter, to a smooth knot. -/
theorem exists_link_segment_subset {O : Set E3} (hO : IsOpen O) {z : ℝ → E3} (hz : Continuous z)
    (hzp : Function.Periodic z (2 * Real.pi)) (hzO : ∀ t, z t ∈ O) :
    ∃ K : Link (𝓡 3) E3 1, ∀ t, segment ℝ (z t) (K 0 t) ⊆ O := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨γ, hγ⟩ := Skein.Homotopy.exists_loop_of_periodic
    (k := fun t => z (2 * Real.pi * t)) (hz.comp (by fun_prop)) fun t => by
      show z (2 * Real.pi * (t + 1)) = _
      rw [mul_add, mul_one, hzp]
  have hγt : ∀ t, γ (Circle.exp t) = z t := fun t => by
    simpa [mul_div_cancel₀ t hpi] using hγ (t / (2 * Real.pi))
  have hγO : range γ ⊆ O := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact hγt t ▸ hzO t
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_range γ.continuous).exists_cthickening_subset_open hO hγO
  obtain ⟨k, κ, ⟨hk, hk1, hkimm, hkinj, -⟩, hκ, hκN, -⟩ :=
    Skein.Homotopy.exists_knot_mem_forall_ne (I := 𝓡 3) (M := E3) finrank_euclideanSpace_fin γ
      (fun _ => BoundarylessManifold.isInteriorPoint) (Metric.isOpen_ball (x := γ) (ε := δ))
      (Metric.mem_ball_self hδ) (n := 0) (fun j => j.elim0) (fun j => j.elim0)
  let K : Link (𝓡 3) E3 1 :=
    { toFun := fun _ t => k (t / (2 * Real.pi))
      contMDiff' := fun _ => (hk 0).comp (contDiff_id.div_const _).contMDiff
      periodic' := fun _ t => by
        show k ((t + 2 * Real.pi) / (2 * Real.pi)) = _
        rw [add_div, div_self hpi]
        exact hk1 0 _
      mfderiv_ne_zero' := fun _ t h => by
        have hd := ((hk 0).contDiff.differentiable (by simp) (t / (2 * Real.pi))).hasFDerivAt
        have h2 := (hd.comp_hasDerivAt t ((hasDerivAt_id t).div_const (2 * Real.pi))).deriv
        rw [mfderiv_eq_fderiv] at h
        rw [← fderiv_apply_one_eq_deriv] at h2
        have h5 := hkimm 0 (t / (2 * Real.pi))
        rw [mfderiv_eq_fderiv] at h5
        refine one_div_ne_zero hpi (h5 (a₂ := 0) ?_)
        refine (h2.symm.trans ?_).trans (map_zero _).symm
        exact congrArg (fun f : ℝ →L[ℝ] E3 => f 1) h
      injective' := fun i j s t h => by
        obtain ⟨-, m, hm⟩ := hkinj 0 0 (s / (2 * Real.pi)) (t / (2 * Real.pi)) h
        refine ⟨Subsingleton.elim i j, -m, ?_⟩
        field_simp at hm
        push_cast
        linarith }
  refine ⟨K, fun t => ?_⟩
  have hKt : K 0 t = κ (Circle.exp t) := by
    show k (t / (2 * Real.pi)) = _
    rw [← hκ, mul_div_cancel₀ t hpi]
  have hball : segment ℝ (z t) (K 0 t) ⊆ Metric.ball (γ (Circle.exp t)) δ := by
    refine (convex_ball _ δ).segment_subset ?_ ?_
    · rw [hγt]
      exact Metric.mem_ball_self hδ
    · rw [hKt, Metric.mem_ball]
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt hκN
  exact hball.trans (Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_cthickening (mem_range_self _) δ).trans hδO))

end Knot.GordonLitherland
