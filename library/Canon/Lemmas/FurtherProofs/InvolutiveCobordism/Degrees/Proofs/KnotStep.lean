import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Reroot
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.PushedSurface
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Degrees.Proofs.FrameStep

/-!
# Integral degrees along a knot

An integral surgery on a knot between integral homology spheres is, after a change of framing and
of root, the pair of surgeries with coefficients `0 / 1` and `1 / 1` of one framed knot in a third
closed manifold.  A pushed frame of that knot carries integral degrees from the one to the other.

## Main results

* `FurtherProofs.InvolutiveCobordism.hasIntegralDegrees_iff_of_surgery`: the step.
-/

open scoped Manifold ContDiff
open Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerTheory.NegativeDefinite (compactSpace_and_connectedSpace_of_surgery exists_rerootedTube)
open FurtherProofs.DInvariant.FloerTheory.NegativeDefinite (exists_pushedSurface)

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

/-- **Integral degrees pass along an integral surgery on a knot.** -/
theorem hasIntegralDegrees_iff_of_surgery {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    {M N : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) {K : Knot.Link (𝓡 3) M.carrier 1}
    {T : Knot.Tube K} {a : ℤ}
    (hs : IsOrientedDehnSurgery M.orientation T (fun _ => a) (fun _ => 1) N.orientation) :
    HasIntegralDegrees deg M.orientation ↔ HasIntegralDegrees deg N.orientation := by
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  -- frame the knot so that the surgery has coefficient zero
  have h₀ : IsOrientedDehnSurgery M.orientation (T.twist fun _ => a) (fun _ => 0) (fun _ => 1)
      N.orientation := (isOrientedDehnSurgery_twist_iff 0 a).2 (by simpa using hs)
  obtain ⟨Y, h₁⟩ := Manifold3.exists_closed_isOrientedDehnSurgery M (T.twist fun _ => a) h₀.2.1
    (p := fun _ => 1) (q := fun _ => 1) fun _ => isCoprime_one_left
  have : ConnectedSpace Y.carrier := (compactSpace_and_connectedSpace_of_surgery h₁).2
  obtain ⟨K', T', hT', hM', hN'⟩ := exists_rerootedTube h₀ h₁
  obtain ⟨F₀⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := -1) (s := 0) hM' (by norm_num)
  obtain ⟨F₁⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := 0) (s := 1) hN' (by norm_num)
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S, _, _, _, _, _, _, oS, Φ, a₀, θ₀, R, F, w, h, hn, hφ,
    hH, hC, hoS, hΦ, hS, hcoord, hFR, hαD, haux, hsph⟩ :=
    exists_pushedSurface (oY := Y.orientation) hT' two_pos
  exact hasIntegralDegrees_iff_of_pushedFrame hdeg hn hφ hH hC hoS hΦ hS hcoord hFR hαD h haux hsph
    F₀ F₁ (Filling.meridian (oY := Y.orientation) hT') hM hN

end FurtherProofs.InvolutiveCobordism

end
