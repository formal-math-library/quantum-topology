/-
Trajectories which are gauge equivalent on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.OfSolution

/-!
# A trajectory is determined by its start and its class

Two trajectories with the same first limit are equal if they are gauge equivalent on the cylinder
and the critical connections are irreducible and non-degenerate: the gauge transformation does not
depend on the time, and carries the limit to itself.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.eq_of_isGaugeEquivalent`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (pathForm)

open OrbifoldSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

section Slice

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] {T : MetricFrame J N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X Y Y' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A A' : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- A gauge transformation which keeps a regular critical connection keeps all connections. -/
theorem SliceTerm.IsRegular.gaugeTransform_eq (hS : S.IsRegular) (hX : S.IsCritical X)
    {v : N → ℍ[ℝ]} (hv : v ∈ F.gaugeGroup) (h : F.gaugeTransform v X = X)
    (B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : F.gaugeTransform v B = B := by
  have h0 (x : N) : v x ≠ 0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hv x
  have h1 : F.covForm X v = 0 := funext fun x => PiLp.ext fun i => by
    have h2 := QuaternionBundle.covForm_of_gaugeTransform (F := F) (A := X) (a := 0) (b := 0) (h0 x)
      (by rw [add_zero, Pi.zero_apply, add_zero, h]) i
    simpa using h2
  have h2 : (fun x => (v x).im) = 0 := hS.eq_zero_of_covForm hX
    ⟨F.isParallel_im.isSmooth hv.1, .of_compactSpace _, fun x => rfl⟩
    (funext fun x => PiLp.ext fun i => by
      rw [QuaternionBundle.covForm_im (hv.1.isDiffAt x), h1]
      rfl)
  have h3 (x : N) (q : ℍ[ℝ]) : v x * q = q * v x := by
    rw [← Quaternion.re_add_im (v x), show (v x).im = 0 from congrFun h2 x, add_zero]
    exact Quaternion.coe_commutes _ _
  refine funext fun x => PiLp.ext fun i => ?_
  have h4 : F.deriv i v x = 0 := by
    have h5 : F.covForm X v x i = 0 := by rw [h1]; rfl
    rwa [QuaternionBundle.covForm_apply, Ring.lie_def, h3, sub_self, add_zero] at h5
  rw [QuaternionBundle.gaugeTransform_apply, h4, mul_zero, add_zero, mul_assoc, ← h3,
    inv_mul_cancel_left₀ (h0 x)]

/-- **A trajectory is determined by its start and its class.** -/
theorem SliceTerm.IsTrajectory.eq_of_isGaugeEquivalent (h : S.IsTrajectory X Y A)
    (hS : S.IsRegular) (hX : S.IsCritical X) (h' : S.IsTrajectory X Y' A')
    (he : F.cylinder.IsGaugeEquivalent (pathForm A) (pathForm A')) : A = A' := by
  obtain ⟨u, hu, hA⟩ := he
  have h0 (p : ℝ × N) : HasDerivAt (fun t => u (t, p.2)) 0 p.1 := by
    have h1 : (u p)⁻¹ * 0 * u p + (u p)⁻¹ * F.cylinder.deriv 0 u p = 0 :=
      congrArg (fun a : ℝ × N → PropertyP.FormSpace => a p 0) hA
    rw [mul_zero, zero_mul, zero_add, mul_eq_zero_iff_left (inv_ne_zero
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu p))] at h1
    exact h1 ▸ MetricBundle.hasDerivAt_cylinder (hu.1.isDiffAt p)
  set v : N → ℍ[ℝ] := fun y => u (0, y)
  have hv : v ∈ F.gaugeGroup := QuaternionBundle.slice_mem_gaugeGroup hu 0
  have h1 : u = fun p => v p.2 := funext fun p =>
    is_const_of_deriv_eq_zero (f := fun t => u (t, p.2)) (fun t => (h0 (t, p.2)).differentiableAt)
      (fun t => (h0 (t, p.2)).deriv) p.1 0
  rw [h1, QuaternionBundle.gaugeTransform_pathForm hv] at hA
  have h2 (t : ℝ) : F.gaugeTransform v (A t) = A' t := funext fun y => PiLp.ext fun i =>
    congrArg (fun a : ℝ × N → PropertyP.FormSpace => a (t, y) i.succ) hA
  have h3 : F.gaugeTransform v X = X := funext fun y =>
    tendsto_nhds_unique ((h.gaugeTransform hv).tendsto_atBot y)
      (by simpa only [h2] using h'.tendsto_atBot y)
  exact funext fun t => (hS.gaugeTransform_eq hX hv h3 (A t)).symm.trans (h2 t)

end Slice

/-- Trajectories of a datum are determined by their starts and classes. -/
theorem SliceDatum.eq_of_isGaugeEquivalent_pathForm {N : SliceDatum J}
    {X Y : {B // N.term.IsCritical B}} {A A' : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hN : N.term.IsRegular) {Y' : {B // N.term.IsCritical B}} (h : N.term.IsTrajectory X.1 Y.1 A)
    (h' : N.term.IsTrajectory X.1 Y'.1 A')
    (he : N.bundle.cylinder.IsGaugeEquivalent (pathForm A) (pathForm A')) : A = A' :=
  h.eq_of_isGaugeEquivalent hN X.2 h' he

end FurtherProofs.Orbifold
