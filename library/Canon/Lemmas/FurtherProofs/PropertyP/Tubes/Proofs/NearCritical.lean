/-
The distance of slow gradient lines from the critical points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.QuietTimes
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.TwistedCritical

/-!
# The distance from the critical points

Where a gradient line of the perturbed Chern-Simons function has little energy, the square of its
distance from a critical point is bounded by the energy.

## Main result

* `FurtherProofs.PropertyP.IsRegularSystem.exists_l2Inner_sub_le`
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField l2Inner)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {P : PerturbationFamily e} {π : P.Element} {G κ : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {x : κ → Form M} [Finite G] [Finite κ]

/-- **The distance from the critical points** at a time of little energy. -/
theorem IsRegularSystem.exists_l2Inner_sub_le (h : IsRegularSystem P π q x)
    (ht : IsTwist e.toFun q) :
    ∃ ε > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ A, IsConnectionPath (𝓡 3) q A → ∀ t, ∀ E ≤ ε,
      (∀ s ∈ Ioo (t - 1) (t + 1), formVelocity A s = vectorField P π (A s)) →
        ∫ s in Icc (t - 1) (t + 1), l2Inner e (formVelocity A s) (formVelocity A s) ≤ E →
          ∃ j, ∃ w ∈ gaugeGroup (𝓡 3) q, l2Inner e (gaugeTransform e.toFun w (A t) - x j)
            (gaugeTransform e.toFun w (A t) - x j) ≤ D * E := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have := Fintype.ofFinite κ
  choose r hr C hC hdist using fun j => exists_l2Inner_le_vectorField (P := P) (π := π) ht
    (h.isConnection j).closed (h.vectorField_eq j) (h.eq_zero j)
  obtain ⟨S, hS, hSb⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  obtain ⟨η, hη, hη0 : 0 < η⟩ := ((eventually_all.2 fun j =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (show 0 < r j / (S + 1) by
      have := hr j; positivity))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  choose ρ hρ hslice using fun j => exists_twisted_coulombGauge (P := P) (π := π) ht
    (h.isConnection j) (h.vectorField_eq j) hη0
  obtain ⟨ρ₀, hρ₀, hρ₀' : 0 < ρ₀⟩ := ((eventually_all.2 fun j =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hρ j))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨ε₁, hε₁, hnear⟩ := h.exists_near_of_energy ht 3 hρ₀'
  obtain ⟨ε₂, hε₂, K, hK, hslow⟩ := exists_slow_of_energy P π
  set D := ∑ j, C j
  have hCD : ∀ j, C j ≤ D := fun j => Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
    (Finset.mem_univ j)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => (hC j).le
  refine ⟨min ε₁ ε₂, by positivity, D * (3 * K * (frameVolume e.toFun).real univ), by positivity,
    fun A hA t E hEε hflow hE => ?_⟩
  have hA' := fun t => (hA.isConnection t).closed
  obtain ⟨j, u, hu, huj⟩ := hnear A hA t hflow (hE.trans (hEε.trans (min_le_left _ _)))
  obtain ⟨w', hw', hco, hc3⟩ := hslice j _ ((hA.isConnection t).gaugeTransform ht e.isFrame hu)
    fun i => (huj i).trans (hρ₀ j)
  have hw : u * w' ∈ gaugeGroup (𝓡 3) q := mul_mem hu hw'
  rw [← gaugeTransform_mul (hu.1.mdifferentiable (by simp)) (hw'.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hu)] at hco hc3
  set w := u * w'
  have hAw := (hA.isConnection t).gaugeTransform ht e.isFrame hw
  set c := gaugeTransform e.toFun w (A t) - x j with hc
  have hcc : IsConnection (𝓡 3) q c := fun i =>
    ⟨(hAw i).1.sub (h.isConnection j i).1, fun y => by
      simp [c, (hAw i).2.1 y, (h.isConnection j i).2.1 y], (hAw i).2.2.sub (h.isConnection j i).2.2⟩
  refine ⟨j, w, hw, (hdist j c hcc hco fun i y => ?_).trans ?_⟩
  · refine (hSb _ (hcc i).1 y).trans ((mul_le_mul_of_nonneg_left
      ((jetNorm_mono (by norm_num) _).trans ((hc3 i).trans (hη j))) hS).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hr j]
  · have h1 : l2Inner e (vectorField P π (x j + c)) (vectorField P π (x j + c)) =
        l2Inner e (formVelocity A t) (formVelocity A t) := by
      rw [hc, add_sub_cancel, hflow t ⟨by linarith, by linarith⟩]
      simp only [l2Inner, real_inner_self_eq_norm_sq]
      exact integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
        (norm_vectorField_gaugeTransform P π (hA' t) (mem_closed_gaugeGroup hw) i y))
    have h2 := hslow A hA.contMDiff hA' t E hflow (hEε.trans (min_le_right _ _)) hE t (by norm_num)
    have h3 : l2Inner e (formVelocity A t) (formVelocity A t) ≤
        3 * K * (frameVolume e.toFun).real univ * E := by
      have h4 := fun i y => Real.le_sqrt_of_sq_le (h2 i y)
      have h5 : 0 ≤ E := (integral_nonneg fun s => l2Inner_self_nonneg _).trans hE
      refine ((le_abs_self _).trans (abs_l2Inner_le (Real.sqrt_nonneg _) h4 h4)).trans_eq ?_
      rw [mul_assoc 3, Real.mul_self_sqrt (by positivity)]
      ring
    rw [h1, mul_assoc]
    exact mul_le_mul (hCD j) h3 (l2Inner_self_nonneg _) hD

end FurtherProofs.PropertyP
