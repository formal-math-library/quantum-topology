/-
Automorphisms of bundles over orbifolds on identified parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Transfer

/-!
# Automorphisms on identified parts

If automorphisms of bundles over two orbifolds agree on a part where the bundles are identified,
then they carry connections which agree there to such connections.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_comp`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace J L] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame J L n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph L M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {V : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {b' : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : L}

/-- Regular points. -/
private theorem shift_eq_of_regular (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (h : F.IsTurn F U b) (h' : F'.IsTurn F' V b') (hx : x ∈ j.source)
    (hU : ∀ᶠ y in 𝓝 x, U (j y) = V y) (hr : lift x ∈ (regular : Set (Cover J L))) :
    b (j x) = b' x := by
  refine PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, h.isBundleMap.re_eq_zero, h'.isBundleMap.re_eq_zero, sub_zero]
  have hr' : lift (j x) ∈ (regular : Set (Cover I M)) :=
    (hj.toIsIdentification.isPositive.lift_mem_regular_iff hx).2 hr
  obtain ⟨φ, hφ, h1⟩ := F.exists_read_eventuallyEq hr' (T.cover.mem_source_index _)
    (F.cover.turn (T.cover.index (lift (j x))) (lift (j x)) (V x v))
  have h2 : φ (j x) = V x v := by
    have h3 := (F.cover.turn _ _).injective h1.self_of_nhds
    rwa [Function.comp_apply, proj_lift] at h3
  have h3 : U (j x) = V x := hU.self_of_nhds
  have hφ1 := (hφ.isSmoothAt (j x)).isDiffAt
  have h4 : F.IsSmoothAt (fun z => (U z).symm (φ z)) (j x) :=
    h.isBundleMap.isSmoothAt_comp (x := j x) trivial (hφ.isSmoothAt _)
  have h5 : F.deriv i (fun z => (U z).symm (φ z)) (j x) =
      (V x).symm (F.deriv i φ (j x)) - ⁅b (j x) i, v⁆ :=
    (h.isBundleMap.deriv_comp (x := j x) i trivial hφ1).trans
      (by simp [Matrix.one_apply, h2, h3])
  have h6 : F'.deriv i (fun y => (V y).symm ((φ ∘ j) y)) x =
      (V x).symm (F'.deriv i (φ ∘ j) x) - ⁅b' x i, v⁆ :=
    (h'.isBundleMap.deriv_comp (x := x) i trivial ((hj.isDiffAt_comp_iff hx).2 hφ1)).trans
      (by simp [Matrix.one_apply, h2])
  have h7 : (fun z => (U z).symm (φ z)) ∘ j =ᶠ[𝓝 x] fun y => (V y).symm ((φ ∘ j) y) :=
    hU.mono fun y hy => by rw [Function.comp_apply, hy]; rfl
  rw [← MetricBundle.deriv_congr_of_eventuallyEq h7, hj.deriv_comp hx h4.isDiffAt,
    hj.deriv_comp hx hφ1, h5] at h6
  have h8 := sub_right_inj.1 h6
  rw [Ring.lie_def, Ring.lie_def] at h8
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h8, sub_self]

/-- **Automorphisms which agree on a part** carry connections which agree there to such
connections. -/
theorem IsTurn.carry_comp (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (h : F.IsTurn F U b) (h' : F'.IsTurn F' V b') (hx : x ∈ j.source)
    (hU : ∀ᶠ y in 𝓝 x, U (j y) = V y) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    h.carry A (j x) = h'.carry (A ∘ j) x := by
  suffices h1 : b (j x) = b' x by
    rw [carry_apply, carry_apply, h1, hU.self_of_nhds]
    rfl
  have h1 : F'.forms.IsSmoothAt (b ∘ j) x :=
    (hj.forms.isSmoothAt_comp_iff hx).2 (h.isBundleMap.isSmoothAt_shift trivial)
  have h2 := eq_of_eventually_regular h1.continuousAt
    (h'.isBundleMap.isSmoothAt_shift (x := x) trivial).continuousAt ?_
  · simpa only [Function.comp_apply, proj_lift] using (F'.forms.cover.turn _ _).injective h2
  · have h3 : ∀ᶠ y in 𝓝 x, y ∈ j.source ∧ ∀ᶠ z in 𝓝 y, U (j z) = V z :=
      (j.open_source.eventually_mem hx).and hU.eventually_nhds
    filter_upwards [(continuous_proj.tendsto' _ _ (proj_lift x)).eventually h3] with y hy hr
    exact congrArg _ (shift_eq_of_regular hj h h' hy.1 hy.2 (lift_mem_regular_iff.2 hr))

end FurtherProofs.Orbifold.QuaternionBundle
