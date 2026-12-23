import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.ExpFrame
import Canon.SeibergWitten.Dirac
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Two-forms with given components in a frame, and reducible configurations

Tools for the perturbations of the Seiberg-Witten equations in the frame model.

* `Manifold.frameSobolevJetsMap he L`: a continuous linear map of the values induces a linear map of
  the Sobolev spaces `L²_1` of jets.
* `Manifold.frameTwoForm he c`: the two-form with components `c` in the frame, the sum of `c i • θ
  (i + 1) ∧ θ (i + 2)` for the coframe `θ` dual to the frame.
* `SeibergWitten.reducibleConfiguration he a`: the configuration `(0, A₀ + i a)` of a one-form of
  class `L²_1`; `SeibergWitten.oneFormOfConfiguration he c`: the one-form of a configuration;
  `FurtherProofs.DInvariant.SeibergWitten.seibergWittenAt_reducible`: the Seiberg-Witten map on a
  reducible jet.
* On the flat cube `FurtherProofs.DInvariant.Manifold.cubeFrame`: forms with continuously
  differentiable divergence free components are closed
  (`FurtherProofs.DInvariant.Manifold.integral_cubeFrame_sum_frameDeriv_mul`), the form `θ • θ¹ ∧
  θ²` is not
  (`FurtherProofs.DInvariant.Manifold.exists_integral_cubeFrame_frameDeriv_mul_arctan_ne_zero`),
  and bounded continuously differentiable functions with bounded derivatives along the frame are
  elements of `L²_1` (`FurtherProofs.DInvariant.Manifold.cubeJet`).
* Still on the flat cube: integration by parts against a flat coordinate
  (`FurtherProofs.DInvariant.Manifold.integral_cubeFrame_frameDeriv_mul_arctan`), the derivatives
  along the frame commute on smooth functions
  (`FurtherProofs.DInvariant.Manifold.frameDeriv_cubeFrame_comm`), and the exterior derivative of
  a one-form of class `L²_1` is closed in the weak sense, the Bianchi identity
  (`FurtherProofs.DInvariant.Manifold.integral_cubeFrame_sum_frameDeriv_mul_jet`).
* On a compact manifold the constant `1` is a test function, which gives the divergence theorem for
  weak derivatives
  (`FurtherProofs.DInvariant.Manifold.IsWeakFrameDeriv.integral_eq_neg_integral_frameDivergence_smul`).
  On the flat torus: weak derivatives of functions of class `L²_1` have integral zero
  (`FurtherProofs.DInvariant.Manifold.FlatTorus.integral_frameSobolevJets_snd_torusFrame`),
  constant forms are closed
  (`FurtherProofs.DInvariant.Manifold.FlatTorus.integral_torusFrame_sum_frameDeriv_mul_const`)
  and, on the three-torus, not exact unless zero
  (`FurtherProofs.DInvariant.SeibergWitten.not_exists_curvature_add_const_torus`). -/

open scoped Manifold ContDiff

open Set Quaternion MeasureTheory Manifold

noncomputable section

namespace FurtherProofs.DInvariant.SeibergWitten

open _root_.SeibergWitten

open FurtherProofs.DInvariant

section Reducible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
omit [BoundarylessManifold I M] in
/-- The direction of a field of the frame is a vector of the standard basis. -/
theorem direction_frame_eq (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) :
    direction he (e j) = fun _ => Pi.single j 1 := by
  funext x i
  have hc : ∀ i, he.coeff i x (e j x) = if j = i then 1 else 0 :=
    fun i => he.coeff_self (mem_univ x) i j
  simp only [direction, hc, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : j = i <;> simp [h, eq_comm]

end Reducible

end FurtherProofs.DInvariant.SeibergWitten
