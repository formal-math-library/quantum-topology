/-
Every framed link in the 3-sphere has a result of surgery.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# Existence of the result of surgery

Every framed link in the 3-sphere has a tube whose parallels link the components as many times as
the framings say, and the oriented Dehn surgery along that tube with coefficients `0/1` is a
result of surgery on the framed link.

* `Kirby.exists_isSurgery_of_intFramedLink`: every framed link in the 3-sphere has a result of
  surgery, a Hausdorff oriented smooth manifold modelled on the Euclidean 3-space.
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- Every framed link in the 3-sphere has a result of surgery: a Hausdorff oriented smooth
manifold modelled on the Euclidean 3-space, obtained by an oriented Dehn surgery along a tube whose
parallels have the framings as their linking numbers with the components. -/
theorem exists_isSurgery_of_intFramedLink {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      T2Space M ∧ IsSurgery L M o := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  have hdet : ∀ i : Fin n, (fun _ : Fin n => (0 : ℤ)) i * (fun _ : Fin n => (0 : ℤ)) i -
      (fun _ : Fin n => (1 : ℤ)) i * (fun _ : Fin n => (-1 : ℤ)) i = 1 := fun _ => by norm_num
  obtain ⟨oM, hs⟩ :=
    Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
  obtain ⟨h, g, h1, h2, h3⟩ := Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  exact ⟨_, inferInstance, inferInstance, inferInstance, oM, hs.1, ⟨inferInstance, T, hlk, h, g, h1, h2, h3⟩⟩

end Kirby
