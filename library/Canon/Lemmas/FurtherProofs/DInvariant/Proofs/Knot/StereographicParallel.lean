import Canon.Knot.Sphere
import Canon.Lemmas.Knot.StereographicEquivalence
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Tactic.Have

/-!
# Stereographic projection of the great circle and of its twisted parallels

* `FurtherProofs.DInvariant.Knot.Link.exists_toSphere_eq`: a link of the 3-sphere that misses the
  pole is the image of a link of `ℝ³`, its stereographic projection.

Nothing here depends on the definition of the linking number, nor on framed links.
-/

open scoped Manifold ContDiff EuclideanSpace

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

namespace Link

open _root_.Knot.Link

variable {n : ℕ}

/-- A link of the 3-sphere that misses the pole is the image in the sphere of a link of `ℝ³`: the
link whose components are the stereographic projections of its components. -/
theorem exists_toSphere_eq (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : ∀ i t, L i t ≠ spherePole) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, k.toSphere = L ∧
      ∀ i t, k i t = stereoProj (L i t : EuclideanSpace ℝ (Fin 4)) := by
  have hισ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ≠ spherePole →
      stereoInv (stereoProj x) = x := fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx
  have hσinj : Set.InjOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
      {spherePole}ᶜ := fun x hx y hy hxy => by
    rw [← hισ x hx, ← hισ y hy]
    exact congrArg stereoInv hxy
  have hσd := injective_mfderiv_of_rightInverse (n := 3) contMDiff_stereoInv
    contMDiffOn_stereoProj_coe hισ
  obtain ⟨K, -, hK⟩ := exists_isSmoothFamily_comp (n := 3) contMDiffOn_stereoProj_coe hσinj hσd
    (isSmoothFamily_const L) (fun _ => h)
  refine ⟨K 0, Link.ext fun i t => ?_, fun i t => hK 0 i t⟩
  rw [toSphere_apply, hK, hισ _ (h i t)]

end Link

end FurtherProofs.DInvariant.Knot
