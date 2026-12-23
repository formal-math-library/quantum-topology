/-
A bundle which is odd on a map of a sphere has no instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.OddSphere
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Bundles that are odd on a map of a sphere

If the curve of a bundle crosses a map of a sphere an odd number of times, there are no flat
connections.  So the instanton homology vanishes, for all auxiliary data.

## Main results

* `FurtherProofs.InstantonKnot.subsingleton_homology_of_odd_card`
-/

open scoped Manifold ContDiff
open Set InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

/-- **A bundle which is odd on a map of a sphere has no homology.** -/
theorem subsingleton_homology_of_odd_card (L : BasicLaws) {A : Marked} {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
    [SimplyConnectedSpace X] {f : X → A.Y} (hf : Continuous f) {F : Finset X}
    (hF : ∀ q, f q ∈ A.curve ↔ q ∈ F) (hw : ∀ q ∈ F, CrossesAt A.curve f q) (ho : Odd F.card)
    {a : FloerData A.orientation A.curve} (d : OrientationData a) : Subsingleton d.homology := by
  obtain ⟨e⟩ := SurgeryFrame.nonempty_orientedFrame A.orientation
  obtain ⟨a', d', h'⟩ := exists_subsingleton_homology_of_notMem (fun _ g c hc =>
    Nat.not_even_iff_odd.2 ho (even_card_of_flat
      (fun i x hx => FarTopology.Excision.ParallelFrame.curvature_eq_zero g c.spin hc hx)
        hf hF hw)) e
  have hid : BoundsModTwo (symmDiff (Diffeomorph.refl (𝓡 3) A.Y ∞ '' A.curve) A.curve) := by
    simpa using boundsModTwo_empty
  obtain ⟨f, -⟩ := L.exists_equiv_of_diffeomorph (A := A) (B := A) (.refl _ A.Y ∞) (.id _) hid d d'
  exact f.toEquiv.subsingleton

end FurtherProofs.InstantonKnot
