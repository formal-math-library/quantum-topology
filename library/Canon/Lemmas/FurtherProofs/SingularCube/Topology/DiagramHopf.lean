/-
Links of the 3-sphere with one diagram, beside Hopf links.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Diagram.NumberedUnique.Marking
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.SingularCube.StrandDisk
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.HopfBalls
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.HopfBallCarrier

/-!
# Links with one diagram beside Hopf links

A diagram determines a link of the 3-sphere up to diffeomorphisms which keep the orientation.  So it
determines the link beside a Hopf link in a ball, with the arc of the Hopf link.

## Main results

* `FurtherProofs.SingularCube.exists_diffeomorph_of_isDiagramOfSphere`: links with one diagram.
* `FurtherProofs.SingularCube.exists_diffeomorph_hopfBall_of_isDiagramOfSphere`: beside Hopf
  links.
-/

open Diagram Metric Set SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- Two links of the 3-sphere with one diagram correspond under a diffeomorphism of the sphere. -/
theorem exists_diffeomorph_of_isDiagramOfSphere {P : PD} {o : P.Orientation} {n n' : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    (h : P.IsDiagramOfSphere o K) (h' : P.IsDiagramOfSphere o K') :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        Φ '' K.carrier = K'.carrier := by
  obtain rfl : n = n' := h.numComponents_eq.symm.trans h'.numComponents_eq
  obtain ⟨L, hL, D, ⟨comp, par, hM⟩, hD⟩ := h
  obtain ⟨L', hL', D', ⟨comp', par', hM'⟩, hD'⟩ := h'
  obtain ⟨σ, -, F, hF, hF0, hF1⟩ := hM.exists_isotopicB_reindex hM' hD hD'
  have hF' (i) := Knot.contMDiff_stereoInv.comp (hF i)
  have hσ : L.toSphere.IsotopicB (L'.reindex σ).toSphere :=
    ⟨fun t => (F t).toSphere, fun i => hF' i, congrArg Knot.Link.toSphere hF0,
      congrArg Knot.Link.toSphere hF1⟩
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := (hL.trans (hσ.trans
    (hL'.symm.reindex σ))).exists_diffeomorph_family_sphere
  refine ⟨ψ 1, (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1, ?_⟩
  have hc : (K'.reindex σ).carrier = K'.carrier :=
    σ.surjective.iUnion_comp fun i => range (K' i)
  rw [← hc, Knot.Link.carrier, Knot.Link.carrier, image_iUnion]
  exact iUnion_congr fun i => (range_comp _ _).symm.trans (congrArg range (funext (hψ1 i)))

/-- **The link of a diagram beside a Hopf link** is determined by the diagram. -/
theorem exists_diffeomorph_hopfBall_of_isDiagramOfSphere {P : PD} {o : P.Orientation} {n n' : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    (h : P.IsDiagramOfSphere o K) (h' : P.IsDiagramOfSphere o K') (B : HopfBall K)
    (B' : HopfBall K') :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      Φ '' B.arcLink.link.carrier = B'.arcLink.link.carrier ∧
      Φ '' (B.arcLink.arc '' Icc 0 1) = B'.arcLink.arc '' Icc 0 1 := by
  obtain ⟨Φ, hΦ, hΦK⟩ := exists_diffeomorph_of_isDiagramOfSphere h h'
  have hd (x) : Function.Injective (mfderiv (𝓡 3) (𝓡 3) Φ x) :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨Υ, hΥ, hΥK, hΥU, hΥD, hΥa⟩ := exists_diffeomorph_hopfBall
    (B.map Φ Φ.contMDiff Φ.injective hd) B' K'.isCompact_carrier.isClosed
    K'.isPathConnected_compl_carrier_sphere.isConnected.isPreconnected (fun p hp hK => by
      obtain ⟨x, hx, he⟩ := hΦK.superset hK
      obtain ⟨j, s, hjs⟩ := mem_iUnion.1 hx
      exact B.apply_ne hp j s ((Φ.injective he).symm.trans hjs.symm)) fun p hp hK => by
      obtain ⟨j, s, hjs⟩ := mem_iUnion.1 hK
      exact B'.apply_ne hp j s hjs.symm
  refine ⟨Φ.trans Υ, hΥ.comp hΦ (Υ.contMDiff.mdifferentiable (by simp))
    (Φ.contMDiff.mdifferentiable (by simp)), ?_, ?_⟩
  · have h1 (S) : Φ.trans Υ '' S = Υ '' (Φ '' S) := image_comp Υ Φ S
    have h2 : Φ '' (range fun θ => B (ballCircle θ)) =
        range fun θ => B.map Φ Φ.contMDiff Φ.injective hd (ballCircle θ) := (range_comp _ _).symm
    have h3 : Φ '' ((fun w => B (ballDisk w)) '' sphere 0 1) =
        (fun w => B.map Φ Φ.contMDiff Φ.injective hd (ballDisk w)) '' sphere 0 1 :=
      image_image _ _ _
    rw [carrier_arcLink_hopfBall, carrier_arcLink_hopfBall, h1, image_union, image_union,
      image_union, image_union, hΦK, h2, h3, hΥU, hΥD]
    exact congrArg (· ∪ _) ((image_congr hΥK).trans (image_id _))
  · rw [image_image]
    exact image_congr hΥa

end FurtherProofs.SingularCube
