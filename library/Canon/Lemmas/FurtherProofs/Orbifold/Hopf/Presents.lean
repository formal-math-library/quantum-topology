/-
The bundle of a link with an arc is that of two complex functions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ConeOrientation
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.ModelFrames
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections
import Canon.Lemmas.FurtherProofs.SingularModel.HopfMap

/-!
# The bundle of a link with an arc

Two complex functions on the 3-sphere describe a link with an arc if the link is where one of them
is zero and the arc is where both are real and not negative.  Then the bundle of singular
connections of the link is the bundle of the two functions.

## Main result

* `FurtherProofs.Orbifold.exists_isHopfBy`: **the bundle of a link with an arc**.
-/

open scoped Manifold ContDiff Quaternion
open Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

/-- **The bundle of a link with an arc** is that of a map which describes them. -/
theorem exists_isHopfBy {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ × ℂ} (hψ : Γ.toTwistedLink.IsHopfMap ψ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : OrbifoldSpace (𝓡 3) M)
      (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (o : Manifold.Orientation (𝓡 3) M) (T : MetricFrame (𝓡 3) M 3) (F : QuaternionBundle T)
      (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), o.Preserves (Manifold.sphereOrientation 3) Φ ∧ T.IsOver o ∧
        IsHopfSpace (𝓡 3) (fun x => ψ (Φ x)) ∧ F.IsHopfBy (fun x => ψ (Φ x)) U ∧ F.Presents Γ := by
  obtain ⟨Ψ, hΨ, hcone, hΨψ⟩ := hψ.exists_isModelMap
  have hζ := hψ.isDefiningFunction hΨ.contDiff hΨψ
  set ζ := hζ.simpleFunction
  have hA := hΨ.isSingularModel hcone
  obtain ⟨T, F, h⟩ := DoubleCover.exists_isSphere (hζ := hζ) ζ.coneMetric
    (GaugeAnalysis.isOrbifoldMetric_coneMetric hζ) hA
  obtain ⟨o, ho⟩ := exists_preserves_coneSphere ζ
  have h1 : (fun x => ψ (coneSphereDiffeomorph ζ x)) = fun x => Ψ x.1 := funext fun x => by
    rw [← hΨψ, toQuaternion_coneSphereDiffeomorph]
  have h2 : IsHopfSpace (𝓡 3) fun x : ConeSphere ζ => Ψ x.1 :=
    isHopfSpace_coneSphere hΨ.contDiff (fun x hx => by
      obtain ⟨x, rfl⟩ := exists_toQuaternion_eq hx
      exact hΨψ x ▸ hψ.ne_zero x) fun _ _ => rfl
  have : CompactSpace (OrbifoldSpace.Cover (𝓡 3) (ConeSphere ζ)) :=
    inferInstanceAs (CompactSpace (DoubleCover ζ))
  have : T2Space (OrbifoldSpace.Cover (𝓡 3) (ConeSphere ζ)) :=
    inferInstanceAs (T2Space (DoubleCover ζ))
  obtain ⟨U, hU⟩ := h.exists_isHopfBy hΨ.contDiff hcone h2
  exact ⟨ConeSphere ζ, inferInstance, inferInstance, inferInstance, inferInstance,
    coneSphereDiffeomorph ζ, o, T, F, U, ho, MetricFrame.isOver_coneSphere h.dense
      (fun _ hx => h.isReading.det_pos hx) (fun _ i hy => h.isReading.mfderiv_frame i hy) ho,
        h1 ▸ h2, h1 ▸ hU, h.presents hζ hA⟩

end FurtherProofs.Orbifold
