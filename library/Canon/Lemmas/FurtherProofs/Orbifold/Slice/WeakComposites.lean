/-
Weak gauge transformations over an orbifold one after the other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakGauge

/-!
# Composites of weak gauge transformations

Over an orbifold weak gauge transformations can be composed with each other and with smooth gauge
transformations, and they do not see changes of the connections on null sets.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isWeakGauge_gaugeTransform`: smooth gauge
  transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakGauge.trans`: composites.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakGauge.congr`: connections which are almost
  everywhere equal.
-/

open scoped Quaternion
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {A A' B B' C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {u v : M → ℍ[ℝ]}

/-- **Connections which are almost everywhere equal.** -/
theorem IsWeakGauge.congr (h : F.IsWeakGauge A B u) (hA : A =ᵐ[T.volume] A')
    (hB : B =ᵐ[T.volume] B') : F.IsWeakGauge A' B' u := by
  refine ⟨h.norm_eq_one, h.isLocalJet.congr .rfl ?_⟩
  filter_upwards [hA, hB] with x hx hx'
  rw [hx, hx']

variable [I.Boundaryless] [T2Space M]

/-- **Smooth gauge transformations** are weak ones. -/
theorem isWeakGauge_gaugeTransform (hu : u ∈ F.gaugeGroup) :
    F.IsWeakGauge A (F.gaugeTransform u A) u := by
  refine ⟨hu.2, hu.1.isLocalJet.congr .rfl (ae_of_all _ fun x => PiLp.ext fun i => ?_)⟩
  show F.deriv i u x = u x * F.gaugeTransform u A x i - A x i * u x
  rw [gaugeTransform_apply, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x), one_mul, one_mul, add_sub_cancel_left]

variable [SigmaCompactSpace M]

/-- **Weak gauge transformations one after the other.** -/
theorem IsWeakGauge.trans (h : F.IsWeakGauge A B u) (h' : F.IsWeakGauge B C v) :
    F.IsWeakGauge A C fun x => u x * v x := by
  refine ⟨fun x => by rw [norm_mul, h.norm_eq_one, h'.norm_eq_one, one_mul],
    (h.isLocalJet.pairing F.isParallelPairing_mul h'.isLocalJet (C := 1)
      (fun x => (h.norm_eq_one x).le) fun x => (h'.norm_eq_one x).le).congr .rfl
        (ae_of_all _ fun x => PiLp.ext fun i => ?_)⟩
  show (u x * B x i - A x i * u x) * v x + u x * (v x * C x i - B x i * v x) = _
  noncomm_ring

end FurtherProofs.Orbifold.QuaternionBundle
