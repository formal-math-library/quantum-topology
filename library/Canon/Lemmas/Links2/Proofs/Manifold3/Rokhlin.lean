/-
The Rokhlin invariant of the proofs is that of the official definition.
-/
import Canon.Bridge.Proofs.Casson.AdditiveRokhlin
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.RokhlinBridge

/-!
# The Rokhlin invariant of a homology sphere

The proofs read the Rokhlin invariant modulo two of an integral homology sphere on a framed link
with even unimodular linking matrix, and the official definition reads it on a compact spin
4-manifold that the homology sphere bounds.  Both are relations on all oriented 3-manifolds, and
they are the same relation.

## Main results

* `Published2.Links.Rokhlin.isRokhlinInvariantMod2_iff`: the invariants modulo two agree.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Rokhlin

/-- A 3-manifold with a Rokhlin invariant in the sense of the proofs is an integral homology
sphere, since it is surgery on a framed link with unimodular linking matrix. -/
theorem isIntegralHomologySphere_of_isRokhlinInvariant {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Canon.ManifoldOrientation (𝓡 3) M} {c : ZMod 2} (h : Canon.IsRokhlinInvariant o c) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨F, ⟨τ, ψ, σ, hτ, g⟩, -, ⟨-, hdet⟩, -⟩ := h
  exact .ofOther (Canon.SpatialFramedLink.isIntegralHomologySphere_of_isUnit_det hτ g hdet)

/-- **The Rokhlin invariants modulo two agree.**  On every smooth oriented 3-manifold, a class is
the Rokhlin invariant read on a surgery presentation with even unimodular linking matrix exactly
when it is the official one, read on a compact spin 4-manifold with that boundary. -/
theorem isRokhlinInvariantMod2_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (c : ZMod 2) :
    Canon.IsRokhlinInvariant o.toOther c ↔ Manifold3.IsRokhlinInvariantMod2 o c := by
  have key : ∀ d : ZMod 2, Canon.IsRokhlinInvariant o.toOther d →
      Manifold3.IsRokhlinInvariantMod2 o d := fun d h => by
    have hM := isIntegralHomologySphere_of_isRokhlinInvariant h
    have := hM.2.1
    have := hM.2.2.1
    exact StableMappingClass.isRokhlinInvariantMod2_of_isRokhlinInvariant
      (M := (⟨M, o⟩ : BordismB.ClosedOrientedManifold 3).toOther) hM h
  refine ⟨key c, fun h => ?_⟩
  have hM := h.1
  have := hM.2.1
  have := hM.2.2.1
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_isCassonInvariant
  let S := Canon.OrientedHomologySphere.ofBundled ⟨M, o⟩ hM
  obtain ⟨d, hd⟩ := Canon.ClosedOrientedManifold.exists_isRokhlinInvariant
    (M := S.toClosedOrientedManifold) S.isIntegralHomologySphere
  have huniq := Casson.isRokhlinInvariantMod2_iff_of_agree
    (lam := fun N _ _ _ _ oN hN =>
      have := hN.2.2.1
      f (Canon.OrientedHomologySphere.ofBundled ⟨N, oN⟩ hN)) hf (fun _ _ => rfl) o hM
  rw [(huniq c).1 h, ← (huniq d).1 (key d hd)]
  exact hd

end Published2.Links.Rokhlin

end
