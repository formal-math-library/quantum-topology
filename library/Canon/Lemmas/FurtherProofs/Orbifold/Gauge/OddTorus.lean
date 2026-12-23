/-
Odd tori in orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# Odd tori in orbifolds

A torus in the regular part of an orbifold is given, over which the bundle is odd.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.apply_eq_zero_of_isOddTorus`: parallel sections vanish
  there if the connection is flat along the torus.
-/

open scoped Quaternion
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **Parallel sections vanish along odd tori** on which the connection is flat. -/
theorem QuaternionBundle.apply_eq_zero_of_isOddTorus {F : QuaternionBundle T}
    {φ : ℝ × ℝ → RegularPart I X} (hφ : F.onRegular.IsOddTorus φ)
    {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) {f : X → ℍ[ℝ]}
    (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0) (h : F.covForm A f = 0)
    (hF : ∀ z i j, F.curvature A i j (φ z).val = 0) (z : ℝ × ℝ) : f (φ z).val = 0 := by
  have hR := F.toMetricBundle.isBelow_onRegular
  have hB := hA.comp_val
  have hc : F.onRegular.covForm (A ∘ RegularPart.val) (f ∘ RegularPart.val) = 0 := by
    funext x
    refine PiLp.ext fun i => ?_
    exact (congrArg (· + ⁅A x.val i, f x.val⁆) (hR.deriv_comp (hf.isDiffAt x.val) i)).trans
      (congrArg (fun p => p.ofLp i) (congrFun h x.val))
  by_contra h0
  have h1 := hφ.pi_le_integral_norm_curvatureAlong hB (hR.isSmooth_comp hf) (fun x => hf0 x.val) hc
    (z := z) h0
  have h2 (z) : F.onRegular.curvatureAlong (A ∘ RegularPart.val) φ z (1, 0) (0, 1) = 0 := by
    have h3 : F.onRegular.curvatureForm (A ∘ RegularPart.val) (φ z) = 0 :=
      PiLp.ext fun i => PiLp.ext fun j => (curvature_comp_val hA i j (φ z)).trans (hF z i j)
    rw [InstantonKnot.QuaternionBundle.curvatureAlong, h3]
    simp [InstantonKnot.MetricFrame.value]
  simp only [h2, norm_zero, MeasureTheory.integral_zero] at h1
  exact Real.pi_pos.not_ge h1

end FurtherProofs.Orbifold
