/-
Perturbations of the equation of anti-self-duality which lie in a closed set live inside of it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.InsideTerms

/-!
# Perturbations in a closed set

A perturbation which vanishes off a closed set and only depends on the connection there lives inside
of this set, if one takes no averages at the other points.

## Main results

* `FurtherProofs.Orbifold.Perturbation.IsWithin.exists_majorant_eq`,
  `FurtherProofs.Orbifold.Perturbation.IsWithin.exists_isInside`
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **Perturbations in a closed set** live inside of it, if the averages are taken there only. -/
theorem Perturbation.IsWithin.exists_majorant_eq {P : Perturbation F} {C : Set M}
    (h : P.IsWithin C) (hC : IsClosed C) : ∃ Q : Perturbation F, Q.IsInside C ∧
      Q.toFun = P.toFun ∧
        ∀ f, Q.majorant.toFun f = C.indicator (P.majorant.toFun (C.indicator f)) := by
  have h1 : T.IsSharedCutoff T (.refl M) 0 (fun _ => 1) (fun _ => 1) :=
    { toIsIdentification := F.toMetricBundle.isIdentification_refl.toIsIdentification
      contMDiff := contMDiff_const
      contMDiff' := contMDiff_const
      tsupport_subset := subset_univ _
      tsupport_subset' := subset_univ _
      apply_eq := fun _ _ => rfl
      abs_le := fun _ => by simp
      nonneg := le_rfl
      sum_sq_frameDeriv_le := fun y => by simp [MetricFrame.frameDeriv_fun_const] }
  obtain ⟨Q, h2, h3, h4⟩ := h1.exists_perturbation (C := C) (fun _ _ => Filter.EventuallyEq.rfl)
    F.toMetricBundle.isIdentification_refl (fun _ _ => h.eqOn) hC h.support_subset
  have h5 : OpenPartialHomeomorph.refl M '' C = C := image_id C
  rw [h5] at h2
  simp only [h5] at h3
  refine ⟨Q, ⟨h2.subset, fun {f g} hfg => ?_, fun f x hx => ?_⟩, funext₂ fun A x => ?_, h3⟩
  · rw [h3, h3]
    have h6 : C.indicator f = C.indicator g := indicator_congr hfg
    exact congrArg (fun f => C.indicator fun y => P.majorant.toFun f y) h6
  · rw [h3]
    exact indicator_of_notMem hx _
  · rw [h4]
    simp

/-- **Perturbations in a closed set** live inside of it, for smaller averages. -/
theorem Perturbation.IsWithin.exists_isInside {P : Perturbation F} {C : Set M} (h : P.IsWithin C)
    (hC : IsClosed C) : ∃ Q : Perturbation F, Q.IsInside C ∧ Q.toFun = P.toFun :=
  (h.exists_majorant_eq hC).imp fun _ h => ⟨h.1, h.2.1⟩

end FurtherProofs.Orbifold
