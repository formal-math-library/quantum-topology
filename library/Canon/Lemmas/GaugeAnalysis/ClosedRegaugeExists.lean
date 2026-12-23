/-
Orientation data on other representatives of the generators exist.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.DegreeLowering
import Canon.Lemmas.GaugeAnalysis.ClosedRegauge

/-!
# Moving orientation data to other representatives

Any gauge transformations, one for each class, carry orientation data to orientation data with
the transformed representatives; these have the same differential and homology.

## Main results

* `GaugeAnalysis.Closed.exists_isRegauged`: the moved data exist.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace GaugeAnalysis.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element}

/-- **Orientation data move to every choice of representatives.** -/
theorem exists_isRegauged (d : OrientationData P π)
    (g : IrreducibleCriticalClass P π → M → ℍ[ℝ]) (hg : ∀ a, g a ∈ gaugeGroup M) :
    ∃ d' : OrientationData P π, IsRegauged d d' g := by
  have hmem : ∀ a, ∃ B : IrreducibleCriticalPoint P π,
      B.1 = gaugeTransform e (g a) (d.rep a) ∧ IrreducibleCriticalClass.mk B = a := fun a => by
    obtain ⟨B, hB, hBa⟩ := (d.representative a).2
    refine ⟨⟨gaugeTransform e (g a) B.1, gaugeTransform_mem_criticalSet P π (hg a) B.2.1,
      isIrreducible_gaugeTransform B.2.2 (hg a)⟩, congrArg (gaugeTransform e (g a)) hB, ?_⟩
    exact (Eq.trans (b := IrreducibleCriticalClass.mk B)
      (Subtype.ext (Quot.sound (r := fun A B : {A : Form M // A ∈ criticalSet P π} =>
        ∃ k ∈ gaugeGroup M, B.1 = gaugeTransform e k A.1) ⟨g a, hg a, rfl⟩).symm) hBa)
  have hfr : ∀ a, ((d.framing a).transport (gaugeConj (g a)) (gaugeConj (g a)⁻¹)).IsFraming
      (endOperator P π (gaugeTransform e (g a) (d.rep a))) (orientationSections e)
      (orientationSections e) (evalForms M) := fun a => by
    obtain ⟨B, hB, -⟩ := (d.representative a).2
    have hα : IsConnection (d.rep a) := (show B.1 = d.rep a from hB) ▸ B.2.1.1
    have hd : (d.framing a).IsFraming (endOperator P π (d.rep a)) (orientationSections e)
      (orientationSections e) (evalForms M) := (d.orientation a).2
    rw [← coe_orientationSubmodule] at hd ⊢
    rw [← push_gaugeBorderEquiv (e := e) (hg a)]
    exact ((gaugeBorderEquiv e (hg a)).isFraming_push_on
      (pathOperator_push (hg a) (A := fun _ => d.rep a) (fun _ => hα) _) _).2 hd
  exact ⟨⟨fun a => ⟨_, hmem a⟩, fun a => ⟨_, hfr a⟩⟩, ⟨hg, fun _ => rfl, fun _ => rfl⟩⟩

variable [T2Space M]

/-- **Any transformed representatives give the same differential and the same homology.** -/
theorem exists_rep_differential_eq (d : OrientationData P π)
    (g : IrreducibleCriticalClass P π → M → ℍ[ℝ]) (hg : ∀ a, g a ∈ gaugeGroup M) :
    ∃ d' : OrientationData P π, (∀ a, d'.rep a = gaugeTransform e (g a) (d.rep a)) ∧
      differential d' = differential d ∧ homology d' = homology d := by
  obtain ⟨d', h⟩ := exists_isRegauged d g hg
  exact ⟨d', h.rep, h.differential_eq, h.homology_eq⟩

end GaugeAnalysis.Closed

end
