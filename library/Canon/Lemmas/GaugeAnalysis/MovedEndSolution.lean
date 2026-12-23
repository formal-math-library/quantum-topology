/-
A solution of index zero whose end is a gauge transform of the representative.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedRegauge
import Canon.Lemmas.GaugeAnalysis.ConstantSolutionSign
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance

/-!
# A solution that ends at a moved representative

Two orientation data may represent one generator by different connections.  The constant line at
the first representative is then a solution of index zero of constant interpolating data to the
second, although it ends at a gauge transform of that representative and not at it.

## Main results

* `GaugeAnalysis.exists_orientationData_moved`: orientation data with one representative moved.
* `GaugeAnalysis.exists_indexZero_moved_end_binaryIcosahedral`: the example on the Poincaré sphere.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

/-- **A representative can be moved off itself**: there are orientation data whose representative
of the class `a` is a gauge transform of that of `d` and differs from it. -/
theorem exists_orientationData_moved
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (d : OrientationData P π) (a : IrreducibleCriticalClass P π) :
    ∃ d' : OrientationData P π, ∃ g ∈ gaugeGroup M,
      d.rep a = gaugeTransform e g (d'.rep a) ∧ d'.rep a ≠ d.rep a := by
  classical
  obtain ⟨B, hB, hBa⟩ := (d.representative a).2
  have hBrep : B.1 = d.rep a := hB
  let p : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hp : (fun _ : M => p) ∈ gaugeGroup M := ⟨contMDiff_const, fun _ => by
    have h : ‖p‖ * ‖p‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      norm_num [p]
    nlinarith [norm_nonneg p]⟩
  have hs := star_mem_gaugeGroup hp
  have hback : gaugeTransform e (fun _ => star p) (gaugeTransform e (fun _ => p) B.1) = B.1 := by
    rw [show (fun _ : M => star p) = (fun _ => p)⁻¹ from
      (funext (inv_eq_star_of_mem_gaugeGroup hp)).symm]
    exact Closed.gaugeTransform_inv_gaugeTransform hp B.1
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  have hne : gaugeTransform e (fun _ => p) B.1 ≠ B.1 := fun h => by
    rcases B.2.2 _ hp h with h1 | h1 <;>
      simpa [p] using congrArg QuaternionAlgebra.imI (congrFun h1 x₀)
  have hirr : IsIrreducible e (gaugeTransform e (fun _ => p) B.1) := fun g hg h => by
    have hpg := mul_mem_gaugeGroup hp hg
    have hfix : gaugeTransform e (fun x => p * g x * star p) B.1 = B.1 := by
      rw [gaugeTransform_mul e hpg hs, gaugeTransform_mul e hp hg, h, hback]
    have hps : star p * p = 1 := star_mul_of_mem_gaugeGroup hp x₀
    have hcancel : ∀ x, star p * (p * g x * star p) * p = g x := fun x => by
      calc star p * (p * g x * star p) * p = (star p * p) * g x * (star p * p) := by
            simp only [mul_assoc]
        _ = g x := by rw [hps, one_mul, mul_one]
    rcases B.2.2 _ (mul_mem_gaugeGroup hpg hs) hfix with h1 | h1
    · exact Or.inl <| funext fun x => by
        rw [← hcancel x, congrFun h1 x, Pi.one_apply, mul_one, hps]
    · exact Or.inr <| funext fun x => by
        rw [← hcancel x, congrFun h1 x]
        simp [hps]
  let B' : IrreducibleCriticalPoint P π :=
    ⟨_, gaugeTransform_mem_criticalSet P π hp B.2.1, hirr⟩
  have hB'a : IrreducibleCriticalClass.mk B' = a := hBa ▸
    Subtype.ext (Quot.sound ⟨_, hs, hback.symm⟩)
  have hex : ∀ c : IrreducibleCriticalClass P π, ∃ C : IrreducibleCriticalPoint P π,
      IrreducibleCriticalClass.mk C = c ∧ (c = a → C = B') := fun c => by
    by_cases hc : c = a
    · exact ⟨B', hc ▸ hB'a, fun _ => rfl⟩
    · obtain ⟨C, -, hC⟩ := (d.representative c).2
      exact ⟨C, hC, fun h => absurd h hc⟩
  choose C hC hCa using hex
  choose b hb using fun c => exists_isFraming_endOperator (C c).2.1 (C c).2.2
    (hnd _ (C c).2.1 (C c).2.2)
  let d' : OrientationData P π :=
    { representative := fun c => ⟨(C c).1, C c, rfl, hC c⟩
      orientation := fun c => ⟨b c, hb c⟩ }
  have hrep : d'.rep a = gaugeTransform e (fun _ => p) B.1 :=
    congrArg Subtype.val (hCa a rfl)
  exact ⟨d', _, hs, by rw [hrep, hback, hBrep], by rw [hrep, ← hBrep]; exact hne⟩

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **The end of a solution is a gauge transform of the representative, not the representative
itself**: on the Poincaré sphere two orientation data have different representatives of one
generator, and the constant line at the first is a solution of index zero of constant data from it
to that generator of the second. -/
theorem exists_indexZero_moved_end_binaryIcosahedral
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (π : (loopFreeFamily e).Element) (d d' : OrientationData (loopFreeFamily e) π)
      (a : IrreducibleCriticalClass (loopFreeFamily e) π)
      (H : Homotopy (loopFreeFamily e) π (loopFreeFamily e) π),
      (∀ t, H.frame t = e) ∧ (∀ t, H.coeff t = 0) ∧ d'.rep a ≠ d.rep a ∧
        (fun _ => d.rep a) ∈ Prod.fst '' H.indexZeroSolutions d d' a a := by
  obtain ⟨-, e, he⟩ := exists_binaryIcosahedral_example
  obtain ⟨-, hnd, ⟨a⟩⟩ := he (loopFreeFamily e).zero
  obtain ⟨d⟩ := nonempty_orientationData_of_nondegenerate fun A hA _ => hnd A hA
  obtain ⟨d', g, hg, hrep, hne⟩ := exists_orientationData_moved (fun A hA _ => hnd A hA) d a
  obtain ⟨H, hf, hc⟩ := exists_constantData (loopFreeFamily e) (loopFreeFamily e).zero
  obtain ⟨B, hB, -⟩ := (d.representative a).2
  have hcrit : d.rep a ∈ criticalSet (loopFreeFamily e) (loopFreeFamily e).zero :=
    (show B.1 = d.rep a from hB) ▸ B.2.1
  refine ⟨e, _, d, d', a, H, hf, hc, hne, (fun _ => d.rep a, g),
    ⟨hg, ?_, fun u hu h0 => ?_⟩, rfl⟩
  · rw [← hrep, isFlowLine_constantData_iff hf hc]
    exact FarTopology.InstantonClosed.isFlowLine_const _ _ hcrit
  · exact eq_zero_of_linearizedOperator_const hcrit.1 hu
      (by rw [← linearizedOperator_constantData hf hc]; exact h0)

end GaugeAnalysis

end
