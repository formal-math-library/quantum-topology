/-
The linearised equations of monopoles on a cylinder at a path of pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialLinear
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation

/-!
# The linearised equations at a path

On the cylinder the Seiberg-Witten equations with gauge fixing, linearised at a path of pairs, are
the time derivative plus the extended Hessian of the slices.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.theory_fixing_eq`: the gauge fixing where the metric
  does not change.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasDerivAt_sliceEquation_pathEquiv`: the linearised
  equations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u v : M → PairSpace} {x : M}

/-- The gauge fixing is linear in the variation. -/
theorem SpincBundle.fixing_smul (hv : S.pairs.IsSmooth v) (s : ℝ) :
    fixing T u (s • v) x = s • fixing T u v x := by
  have h : (MetricBundle.trivial T ℝ).divergence (fun y => (s • v y).fst) x =
      s * (MetricBundle.trivial T ℝ).divergence (fun y => (v y).fst) x :=
    (Finset.sum_congr rfl fun i _ => congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℝ => p i)
      (MetricBundle.deriv_const_smul (MetricBundle.isDiffAt_prod.1 (hv.isDiffAt x)).1 s)).trans
        (Finset.mul_sum _ _ _).symm
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (smul_zero s).symm)
  refine Fin.cases ?_ (fun i => (smul_zero s).symm) i
  exact (congrArg₂ (· + ·) h (real_inner_smul_right _ _ s)).trans (mul_add _ _ _).symm

/-- **Where the metric does not change, the gauge fixing stays the same.** -/
theorem SpincBundle.theory_fixing_eq {G : T.Stretch} (hv : S.pairs.IsSmooth v)
    (h : ∀ᶠ y in 𝓝 x, G.toFun y = 1) : S.theory.fixing G u v x = fixing T u v x := by
  obtain ⟨U, hG, hU, hx⟩ := eventually_nhds_iff.1 h
  have h1 := (((MetricBundle.trivial T ℝ).isIdentification_stretch hU
    hG).toIsIdentification.trivial (V := ℝ)).forms
  have h2 : G.components (fun y => (v y).fst) =ᶠ[𝓝 x] fun y => (v y).fst := by
    filter_upwards [h] with y hy
    ext i
    simp [MetricFrame.Stretch.components_apply, hy, Matrix.one_apply]
  have h3 (i : Fin 4) := h1.deriv_comp (f := G.components fun y => (v y).fst) hx
    ((((MetricBundle.trivial T ℝ).isSmooth_components G).2
      (MetricBundle.isSmooth_prod.1 hv).1).isDiffAt x) i
  refine congrArg (fun r : ℝ => WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons (α := fun _ : Fin 4 => ℝ)
    (r + ⟪phase Complex.I (u x).snd, (v x).snd⟫) 0), (0 : ℍ[ℝ])))
      (Finset.sum_congr rfl fun i _ => congrArg (fun b : PiLp 2 fun _ : Fin 4 => ℝ => b i)
        ((h3 i).symm.trans (MetricBundle.deriv_congr_of_eventuallyEq h2 i)))

end

/-- **The linearised equations along a path** in temporal gauge: the time derivative plus the
extended Hessian of the slices. -/
theorem SliceDatum.hasDerivAt_sliceEquation_pathEquiv (D : SliceDatum) {Λ Φ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (C : Λ → (ℝ × D.Slice → PairSpace) → Φ) (l : Λ)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) {c : ℝ → D.Slice → ℝ}
    {w : ℝ → MonopoleFloer.Field D.Slice}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => c p.1 p.2)
    (hw : IsSmoothFamily w) (p : ℝ × D.Slice) :
    let r (t : ℝ) : Extended D.Slice :=
      pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, w t)
    HasDerivAt (fun s : ℝ => ((D.family Λ).problem C).sliceEquation (l, D.pathEquiv (0, z))
      (s • ((0 : Λ), D.pathEquiv (c, w))) p) (D.pathEquiv
        (fun t y => deriv (fun s => c s y) t + (r t).1 y, fun t => timeDeriv 1 w t + (r t).2) p)
          (0 : ℝ) := by
  intro r
  have hzs : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z)) := isSmooth_path.2 ⟨contMDiff_const, hz⟩
  have hws : D.spinc.pairs.IsSmooth (D.pathEquiv (c, w)) := isSmooth_path.2 ⟨hc, hw⟩
  have h1 := hasDerivAt_equation D.isTame.smooth hz hws p
  have h2 := (hasDerivAt_id (0 : ℝ)).smul_const
    (SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, z)) (D.pathEquiv (c, w)) p)
  rw [one_smul] at h2
  refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · rw [show SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, z)) (D.pathEquiv (c, w)) = _ from
      fixing_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
        (hc.prodMk_space (hw.1.prodMk_space hw.2))]
    refine (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero _ _ _ _ p).symm.trans
      (congrArg₂ (fun c z => D.pathEquiv (c, z) p) (zero_add _) (funext fun t => ?_))
    exact (add_zero _).trans (add_assoc _ _ _)
  · have h3 : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z) + s • D.pathEquiv (c, w)) :=
      hzs.add (hws.const_smul s)
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (D.spinc.theory_equation_eq h3
      (.of_forall fun _ => rfl)) (congrFun (D.family_term _ _) p)) ?_
    exact (SpincBundle.theory_fixing_eq (hws.const_smul s) (.of_forall fun _ => rfl)).trans
      (SpincBundle.fixing_smul hws s)

end FurtherProofs.MonopoleKnot
