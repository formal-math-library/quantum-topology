/-
Admissible and generic perturbations depend on the metric and not on the frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedTrajectory

/-!
# Small, generic and admissible perturbations in two frames of one metric

Two positively oriented frames whose transition is a rotation at every point are orthonormal for
the same metric.  They have the same perturbations, and the same of these are small, generic or
admissible: the three notions depend on the metric, not on the frame that describes it.

## Main results

* `FurtherNotions.InstantonFloer.exists_rotated`: the three notions in the two frames.
-/

open scoped Manifold ContDiff Quaternion

namespace FurtherNotions.InstantonFloer

open FarTopology.InstantonClosed _root_.InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {P : PerturbationFamily e}

/-- Turning to the rotated frame and back gives the family itself. -/
theorem rotatedFamily_symm (h : IsRotation e e') (P : PerturbationFamily e) :
    h.symm.rotatedFamily (h.rotatedFamily P) = P := by
  cases P
  simp only [IsRotation.rotatedFamily, h.matForm_symm]

/-- **The frame is harmless**: in another frame of the same metric and orientation there are the
same perturbations, and the same of these are small, admissible or generic. -/
theorem exists_rotated (h : IsRotation e e') (P : PerturbationFamily e) :
    ∃ P' : PerturbationFamily e', P'.data = P.data ∧ P'.weight = P.weight ∧
      ∀ (π : P.Element) (π' : P'.Element), π'.1 = π.1 →
        (IsSmall P' π' ↔ IsSmall P π) ∧ (IsAdmissible P' π' ↔ IsAdmissible P π) ∧
          (IsGeneric P' π' ↔ IsGeneric P π) := by
  refine ⟨h.rotatedFamily P, rfl, rfl, fun π π' hπ => ?_⟩
  obtain rfl : π' = h.rotatedElement π := Subtype.ext hπ
  have back : ∀ (p : (Q : PerturbationFamily e) → Q.Element → Prop),
      p (h.symm.rotatedFamily (h.rotatedFamily P)) (h.symm.rotatedElement (h.rotatedElement π)) →
        p P π := fun p hp => by
    have key : ∀ (Q : PerturbationFamily e) (hQ : Q = P) (σ : Q.Element), σ.1 = π.1 → p Q σ →
        p P π := by
      rintro _ rfl σ hσ h'
      rwa [show π = σ from (Subtype.ext hσ).symm]
    exact key _ (rotatedFamily_symm h P) _ rfl hp
  exact ⟨⟨fun h' => back _ (h.symm.isSmall_rotated _ h'), h.isSmall_rotated π⟩,
    ⟨fun h' => back _ (h.symm.isAdmissible_rotated _ h'), h.isAdmissible_rotated π⟩,
    ⟨fun h' => back _ (h.symm.isGeneric_rotated _ h'), h.isGeneric_rotated π⟩⟩

end FurtherNotions.InstantonFloer
