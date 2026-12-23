/-
The switch squares of the Hessians along paths with ends have models.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantSign
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.MovingSwitchModel

/-!
# Models of the switch squares of the Hessians

The Hessians of a perturbed functional are the operators of the constant interpolating data, so
their switch squares along paths with ends are read as those of these data.

## Main results

* `FarTopology.InstantonClosed.exists_isSwitchModel_hessian`: the model.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

/-- **The switch model of the Hessians along a path with ends**, in every order and every small
weight, where the Hessians at the ends are injective. -/
theorem exists_isSwitchModel_hessian {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    ∃ g > 0, ∀ d ∈ Ioc (0 : ℝ) g, ∀ n, 2 ≤ n → ∀ A, IsEndPath e α β A →
      ∃ B Xm Xp, IsSwitchModel e n d (fun t => hessian P π (A t)) (endOperator P π α)
        (endOperator P π β) (fun _ => e) 1 B Xm Xp := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  obtain ⟨g, hg, h⟩ := exists_isSwitchModel_homotopy H hα hβ hinjα hinjβ
  refine ⟨g, hg, fun d hd n hn A hA => ?_⟩
  rw [← show H.frame = fun _ => e from funext hf,
    ← show (fun t => H.operatorAt t (A t)) = fun t => hessian P π (A t) from
      funext fun t => operatorAt_constantData hf hc t (A t)]
  exact h d hd n hn A hA

end FarTopology.InstantonClosed

end
