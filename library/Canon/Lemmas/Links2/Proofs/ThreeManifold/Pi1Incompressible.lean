/-
Strongly incompressible surfaces of the proofs and of the library.
-/
import Canon.Lemmas.Links2.Proofs.ThreeManifold.BoundaryIncompressible
import Canon.Lemmas.Links2.Proofs.ThreeManifold.BoundaryParallel
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Canon.Published2.ThreeManifold.Incompressible

/-!
# Surfaces that are incompressible in the sense of fundamental groups

In a topological 3-manifold `Published2.ThreeManifold.IsPi1Incompressible S` says that `S` is not
empty and that `Canon.IsIncompressible S` holds; the same is true for the copy
`Port.IsIncompressible S`. The proofs allow the empty surface.

## Main statements

* `Published2.Links.ThreeManifold.isProjectivePlane_iff`: projective planes.
* `Published2.Links.ThreeManifold.isPi1Incompressible_iff`,
  `Published2.Links.ThreeManifold.isPi1Incompressible_iff_port`: incompressible surfaces.
-/

open Set Metric Topology

namespace Published2.Links.ThreeManifold

/-- The official projective planes are the spaces homeomorphic to the projective plane of the
proofs. -/
theorem isProjectivePlane_iff {X : Type*} [TopologicalSpace X] :
    Surface.IsProjectivePlane X ↔ Nonempty (X ≃ₜ Canon.RealProjectivePlane) := by
  constructor
  · rintro ⟨q, hq, h⟩
    have e : Quotient (Setoid.ker q) ≃ₜ X := IsQuotientMap.homeomorph (f := ⟨q, hq.continuous⟩) hq
    rw [show Setoid.ker q = Setoid.ker (Quot.mk Canon.AntipodalRel) from Setoid.ext fun v w =>
      (h v w).trans Canon.RealProjectivePlane.mk_eq_mk_iff.symm] at e
    exact ⟨e.symm.trans (IsQuotientMap.homeomorph (f := ⟨_, continuous_quot_mk⟩)
      isQuotientMap_quot_mk)⟩
  · rintro ⟨e⟩
    exact ⟨fun v => e.symm (Quot.mk _ v), e.symm.isQuotientMap.comp isQuotientMap_quot_mk,
      fun v w => e.symm.injective.eq_iff.trans Canon.RealProjectivePlane.mk_eq_mk_iff⟩

/-- The unit discs of the complex plane and of the Euclidean plane are homeomorphic. -/
theorem nonempty_disc_homeomorph :
    Nonempty (closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp⟩

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- In a topological 3-manifold a subset is an incompressible surface in the official sense, that of
fundamental groups, exactly when it is one in the sense of the proofs and not empty. -/
theorem isPi1Incompressible_iff (hM : TopManifold.IsTopologicalManifold 3 M) :
    Published2.ThreeManifold.IsPi1Incompressible S ↔ Canon.IsIncompressible S ∧ S.Nonempty := by
  obtain ⟨d⟩ := nonempty_disc_homeomorph
  have key (hS : TopManifold.IsProperSubmanifold 3 2 S) (x : M)
      (e : connectedComponentIn S x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      Canon.IsBoundaryParallel (connectedComponentIn S x) ↔
        Manifold3.IsBoundaryParallel (connectedComponentIn S x) :=
    isBoundaryParallel_iff hM (hS.connectedComponentIn x)
      (isCompact_iff_compactSpace.2 e.symm.compactSpace)
  constructor
  · intro h
    exact ⟨⟨(isProperlyEmbeddedSurface_iff hM).2 h.isProperSubmanifold, h.isPi1Injective,
      fun x hx => not_nonempty_iff.1 (h.not_sphere x hx),
      fun x hx => not_nonempty_iff.1 fun he =>
        h.not_projectivePlane x hx (isProjectivePlane_iff.2 he),
      fun x hx ⟨e⟩ hb => h.not_disc x hx ⟨e.trans d.symm⟩
        ((key h.isProperSubmanifold x e).1 hb)⟩, h.nonempty⟩
  · rintro ⟨h, hne⟩
    have hS := (isProperlyEmbeddedSurface_iff hM).1 h.properlyEmbedded
    exact ⟨hM, hS, hne, fun x hx => not_nonempty_iff.2 (h.not_sphere x hx),
      fun x hx he => not_nonempty_iff.2 (h.not_projectivePlane x hx) (isProjectivePlane_iff.1 he),
      fun x hx ⟨e⟩ hb => h.not_boundaryParallel_disc x hx ⟨e.trans d⟩
        ((key hS x (e.trans d)).2 hb), h.isPi1Injective⟩

/-- The same for the other copy of the notion of the proofs. -/
theorem isPi1Incompressible_iff_port (hM : TopManifold.IsTopologicalManifold 3 M) :
    Published2.ThreeManifold.IsPi1Incompressible S ↔ Port.IsIncompressible S ∧ S.Nonempty :=
  (isPi1Incompressible_iff hM).trans (and_congr_left' ⟨fun h =>
    ⟨⟨h.1.1, ⟨h.1.2.1, h.1.2.2, h.1.2.3⟩, h.1.3, h.1.4⟩, h.2, h.3, h.4, h.5⟩, fun h =>
    ⟨⟨h.1.1, ⟨h.1.2.1, h.1.2.2, h.1.2.3⟩, h.1.3, h.1.4⟩, h.2, h.3, h.4, h.5⟩⟩)

end Published2.Links.ThreeManifold
