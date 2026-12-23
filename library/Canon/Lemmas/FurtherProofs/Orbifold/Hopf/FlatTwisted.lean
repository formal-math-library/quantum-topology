/-
Flat twisted bundles over the quotient of a manifold by two signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegularIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SignBundle

/-!
# Flat twisted bundles

Let pairs of signs act on a manifold.  Each metric of the quotient comes from an invariant metric,
and so has the bundle of two signs, which is flat and twisted at the singular points.

## Main result

* `FurtherProofs.Orbifold.IsFiniteQuotient.exists_isTwistedAt_of_curvature_eq_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.IsFiniteQuotient

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MulAction (ℤˣ × ℤˣ) N] {X : Type*}
  [TopologicalSpace X] {p : N → X} (h : IsFiniteQuotient I (ℤˣ × ℤˣ) p) {n : ℕ}
  [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]

/-- **The quotient by two signs** has a flat bundle which is twisted at the singular points, with
frames of any given metric and orientation. -/
theorem exists_isTwistedAt_of_curvature_eq_zero :
    letI := h.orbifoldSpace
    ∀ T : MetricFrame I X n, ∃ (S : MetricFrame I X n) (G : QuaternionBundle S),
      S.IsPositive T (.refl X) ∧
        (∀ x : X, (OrbifoldSpace.lift x : Cover I X) ∉ regular → G.IsTwistedAt x) ∧
        ∀ i j x, G.curvature 0 i j x = 0 := by
  let _ := h.orbifoldSpace
  intro T
  let T₂ : InstantonKnot.MetricFrame I N n := T.cover
  have hT (g : ℤˣ × ℤˣ) : T₂.IsIsometry T₂ (h.move g) :=
    ((MetricBundle.trivial T ℝ).isIdentificationOn_move g).isIsometry dense_regular
  refine ⟨metricFrame hT, signBundle hT, fun x _ => ⟨_, isLift_refl x, contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, fun (y : N) _ => ⟨spin hT (h.base y) y, ?_, fun i => ?_⟩⟩,
      fun x hx => ?_, curvature_signBundle hT⟩
  · rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (spin_mem hT _ y)).2]
    exact one_pos
  · show mfderiv I I id y ((coverFrame hT).frame i y) = _
    rw [mfderiv_id]
    rfl
  · obtain ⟨g, hg⟩ := not_forall.1 (show ¬ ∀ g : ℤˣ × ℤˣ, g • h.lift x = h.lift x → g = 1 from hx)
    obtain ⟨hg, hg1⟩ := Classical.not_imp.1 hg
    exact isTwistedAt_signBundle hT hg hg1

end FurtherProofs.Orbifold.IsFiniteQuotient
