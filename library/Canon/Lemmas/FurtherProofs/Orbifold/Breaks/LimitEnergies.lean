/-
The energies of broken limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Near
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitSlices

/-!
# The energies of broken limits

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.energy W A R`: the energy up to the time `R`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.limitEnergy W x q`: the energy of a solution
  with the limits `x` and the charge `q`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.tendsto_energy`: the energy up to a time.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- The function of the slice term at connections which tend to a critical class. -/
theorem SliceDatum.tendsto_function {ι : Type*} {l : Filter ι}
    {A : ι → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : N.CriticalClass}
    (hA : ∀ᶠ n in l, N.bundle.IsConnection (A n)) (h : ∀ δ > 0, ∀ᶠ n in l, N.IsNear δ (A n) s) :
    Tendsto (fun n => N.term.function (A n)) l (𝓝 (N.value s)) := by
  set K := N.term.bound * N.frame.volume.real univ
  have hK : 0 ≤ K := by positivity
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  filter_upwards [hA, h (δ / (K + 1)) (by positivity)] with n hA hn
  refine (hn.abs_function_sub_le hA).trans_lt ?_
  have h3 : (N.term.bound : ℝ) * (δ / (K + 1)) * N.frame.volume.real univ =
      δ * (K / (K + 1)) := by ring
  rw [h3]
  exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (lt_add_one K))

end Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε)

namespace QuaternionBundle.Ends

/-- The energy of a connection up to the time `R`: the charge and the change of the perturbations of
the Chern-Simons functions.  For solutions it does not decrease with `R`, as soon as the equation is
that of the slices. -/
def energy (W : F.Ends N ε) (A : M → FormSpace) (R : ℝ) : ℝ :=
  (∫ x in {x | W.time x ≤ R}, F.chargeDensity A x ∂T.volume) -
    ∑ k, ε k * (N k).term.function ((W.toEnd k).slice A (ε k * R))

/-- The energy of a solution with the limits `x` and the charge `q`. -/
def limitEnergy (_ : F.Ends N ε) (x : ∀ k, (N k).CriticalClass) (q : ℝ) : ℝ :=
  Real.pi ^ 2 * q - ∑ k, ε k * (N k).value (x k)

/-- **The energy up to a time** tends to it. -/
theorem tendsto_energy [T2Space M] [∀ k, ConnectedSpace (N k).Slice] {A : M → FormSpace}
    (hA : F.IsConnection A) {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) (hi : Integrable (F.chargeDensity A) T.volume) :
    Tendsto (W.energy A) atTop (𝓝 (W.limitEnergy x (F.charge A))) := by
  refine Tendsto.sub ?_ (tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ ?_)
  · have hτ := W.isEndSystem.contMDiff.continuous
    have h1 : ⋃ R : ℝ, {p | W.time p ≤ R} = univ :=
      iUnion_eq_univ_iff.2 fun p => ⟨W.time p, le_refl (W.time p)⟩
    have h2 := tendsto_setIntegral_of_monotone (μ := T.volume) (f := F.chargeDensity A)
      (s := fun R : ℝ => {p | W.time p ≤ R}) (fun R => measurableSet_le hτ.measurable
        measurable_const) (fun R R' h p hp => hp.trans h) (h1 ▸ hi.integrableOn)
    rw [h1, setIntegral_univ] at h2
    rwa [QuaternionBundle.charge, mul_inv_cancel_left₀ (by positivity)]
  · have hε (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    refine SliceDatum.tendsto_function ?_ fun δ hδ => ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      refine (W.toEnd k).isConnection_slice hA ?_
      exact (hε t).symm ▸ ht
    · obtain ⟨R, hR⟩ := W.exists_isNearAfter hA hx h hδ
      filter_upwards [eventually_ge_atTop R] with t ht
      exact hR k _ ((hε t).symm ▸ ht)

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
