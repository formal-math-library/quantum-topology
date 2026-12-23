import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.Induction
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.Transfer

/-!
# Integral degrees from knot surgeries

Suppose that an integral surgery on a knot between integral homology spheres carries integral
degrees in both directions.  Then the absolute degrees of all generators over integral homology
spheres are integers.

## Main results

* `FurtherProofs.InvolutiveCobordism.hasIntegralDegrees_of_knot_steps`: the degrees are integers.
-/

open scoped Manifold ContDiff
open FloerAnalysis
open FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

open FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism

namespace FurtherProofs.InvolutiveCobordism

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- **Integral degrees from knot surgeries.** -/
theorem hasIntegralDegrees_of_knot_steps
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hstep : ∀ M N : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier →
      ∀ (K : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K) (a : ℤ),
        Manifold3.IsOrientedDehnSurgery M.orientation T (fun _ => a) (fun _ => 1) N.orientation →
        (HasIntegralDegrees deg M.orientation ↔ HasIntegralDegrees deg N.orientation))
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) Y) (o : Manifold.Orientation (𝓡 3) Y) :
    HasIntegralDegrees deg o := by
  have : ConnectedSpace Y := h.2.2.2.2.1
  let X : BordismB.ClosedOrientedManifold 3 := { carrier := Y, orientation := o }
  have hS := HomologySphere.isIntegralHomologySphere_unitSphere
  refine induction_of_isIntegralHomologySphere (M := X)
    (P := fun M => Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier →
      HasIntegralDegrees deg M.orientation) (fun hM => ?_) (fun M N ⟨φ, hφ⟩ => ?_)
    (fun M N hM hN K T a hs => ?_) h h
  · exact .of_diffeomorph_sphere hdeg hM hS (Diffeomorph.refl (𝓡 3) _ ∞)
  · have key : ∀ {M N : BordismB.ClosedOrientedManifold 3}
        (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier), M.orientation.Preserves N.orientation φ →
        (Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier →
          HasIntegralDegrees deg M.orientation) →
        Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier →
          HasIntegralDegrees deg N.orientation := by
      intro M N φ hφ hi hN
      have hM := isIntegralHomologySphere_of_diffeomorph φ.symm hN
      have : ConnectedSpace M.carrier := hM.2.2.2.2.1
      obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram M.orientation
        (isRationalHomologySphere hM)
      obtain ⟨x⟩ : Nonempty D.Generator := by
        obtain ⟨a, b, u, lab, -, -, -, -, -, hodd⟩ :=
          CrossingRing.exists_label_of_isRationalHomologySphere (isRationalHomologySphere hM) D hg
        obtain ⟨x, -⟩ := Set.nonempty_of_ncard_ne_zero (hodd 0).pos.ne'
        exact ⟨x⟩
      obtain ⟨k, hk⟩ := hi hM D hg x
      exact .of_exists_diffeomorph hdeg hM hN φ hφ hg hk
    exact ⟨key φ hφ, key φ.symm hφ.diffeomorph_symm⟩
  · have hiff := hstep M N hM hN K T a hs
    exact ⟨fun hi _ => hiff.1 (hi hM), fun hi _ => hiff.2 (hi hN)⟩

end FurtherProofs.InvolutiveCobordism

end
