/-
Trajectories on one marked bundle.
-/
import Canon.Lemmas.InstantonFloer.Admissible.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Classes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.OneBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory

/-!
# Trajectories on one marked bundle

If the representatives of the generators are connections on one marked bundle, the trajectories of
the instanton complex from one generator to another are those of a slice term, from the
representative of the first to the critical connections of the second class.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.IsOnBundle d c`: the representatives are on the marked
  bundle of `c`.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsOnBundle.mem_trajectories_iff`: the trajectories.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb GaugeAnalysis InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation I M}
  {w : Set M} {a : InstantonFloer.Admissible.FloerData o w}
  (hA : ∀ i, Convex ℝ (a.atlas.domain i)) {θ : M → ℂ} (hw : IsTransverseCurve I θ w)
  {c : MarkedConnection a.atlas univ w}
  {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
  (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)

/-- The representatives of the orientation data `d` are connections on the marked bundle `c`. -/
def IsOnBundle (d : OrientationData a) (c : MarkedConnection a.atlas univ w) : Prop :=
  ∀ x, ∃ B, ∃ hB : c.bundle.IsConnection B, d.rep x = ⟨c.bundle, B, hB, c.spin, c.isMarking⟩

/-- **The generator** of a critical connection of the marked bundle. -/
theorem classEquiv_toForm {B : FrameOneForm a.atlas} (hB : c.bundle.IsConnection B)
    (hb : S.IsCritical (toForm (I := I) a.metric a.isOriented hA (B - c.form)))
    {C : a.toWebData.CriticalPoint} (hC : C.1 = ⟨c.bundle, B, hB, c.spin, c.isMarking⟩) :
    classEquiv a.toWebData hA hw c hS ⟦⟨_, hb⟩⟧ = Quot.mk _ C := by
  refine congrArg (Quot.mk _) (Subtype.ext (Eq.trans ?_ hC.symm))
  have h1 : c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle
      (toForm (I := I) a.metric a.isOriented hA (B - c.form)) = B := by
    rw [ofForm_toForm a.metric a.isOriented hA c.isConnection (isOneForm_sub hB c.isConnection),
      add_sub_cancel]
  show (⟨c.bundle, c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle
    (toForm (I := I) a.metric a.isOriented hA (B - c.form)), _, c.spin, c.isMarking⟩ :
      MarkedConnection a.atlas univ w) = _
  simp only [h1]
  rfl

namespace IsOnBundle

variable {d : OrientationData a} (hd : IsOnBundle d c) {x y : a.CriticalClass}

include hd

/-- **The trajectories** on one marked bundle. -/
theorem mem_trajectories_iff {n : ℤ} {B : ℝ → FrameOneForm a.atlas} :
    B ∈ d.trajectories x y n ↔ HasIndex a.metric a.perturbation c.spin B n ∧
      (∀ t, c.bundle.IsConnection (B t)) ∧ ∃ Y : {b // S.IsCritical b},
        classEquiv a.toWebData hA hw c hS ⟦Y⟧ = y ∧
          S.IsTrajectory (toForm (I := I) a.metric a.isOriented hA ((d.rep x).form - c.form)) Y
            fun t => toForm (I := I) a.metric a.isOriented hA (B t - c.form) := by
  obtain ⟨α, hα, h⟩ := hd x
  simp only [OrientationData.trajectories, mem_ofPred_eq, OrientationData.isEnd_iff_of_rep_eq h rfl]
  rw [h]
  have hZ {β : FrameOneForm a.atlas} (hβ : c.bundle.IsConnection β)
      (hb : S.IsCritical (toForm (I := I) a.metric a.isOriented hA (β - c.form))) :
      classEquiv a.toWebData hA hw c hS ⟦⟨_, hb⟩⟧ = y ↔
        ∃ τ, (d.rep y).IsIso ⟨c.bundle, β, hβ, c.spin, c.isMarking⟩ τ := by
    have h1 := (isCritical_toForm_iff a.metric a.isOriented hA c.isConnection hS hβ).1 hb
    let C : a.toWebData.CriticalPoint := ⟨⟨c.bundle, β, hβ, c.spin, c.isMarking⟩, h1⟩
    refine Iff.trans (eq_comm.trans ?_) (criticalClass_eq_iff a.toWebData (d.representative y).1 C)
    rw [classEquiv_toForm hA hw hS hβ hb (C := C) rfl, (d.representative y).2]
    exact Iff.rfl
  refine ⟨fun ⟨τ, β, ⟨hβ, hτ⟩, hB, hn⟩ => ⟨hn, hB.1, ?_⟩, fun ⟨hn, hc, Y, hY, ht⟩ => ?_⟩
  · have h1 := isTrajectory_of_isFlowLine a.metric a.isOriented hA c.isConnection hS hα hβ hB
    exact ⟨⟨_, (h1.exists_orderSize_right_le finrank_euclideanSpace_fin).1⟩, (hZ hβ _).2 ⟨τ, hτ⟩,
      h1⟩
  · have h2 {β : FrameOneForm a.atlas} (hβ : c.bundle.IsConnection β) :
        c.form + ofForm (I := I) a.metric a.isOriented hA c.bundle
          (toForm (I := I) a.metric a.isOriented hA (β - c.form)) = β := by
      rw [ofForm_toForm a.metric a.isOriented hA c.isConnection (isOneForm_sub hβ c.isConnection),
        add_sub_cancel]
    have hβ := isConnection_add c.isConnection
      (isOneForm_ofForm a.metric a.isOriented hA c.isConnection Y.2.1.1)
    have h3 := toForm_add_ofForm_sub a.toWebData hA c Y.2.1.2
    have h4 := isFlowLine_of_isTrajectory a.metric a.isOriented hA c.isConnection hS ht
    simp only [h2 hα, h2 (hc _)] at h4
    obtain ⟨τ, hτ⟩ := (hZ hβ (h3.symm ▸ Y.2)).1
      ((congrArg _ (congrArg Quotient.mk'' (Subtype.ext h3))).trans hY)
    exact ⟨τ, _, ⟨hβ, hτ⟩, h4, hn⟩

end IsOnBundle

end FurtherProofs.InstantonKnot.Official
