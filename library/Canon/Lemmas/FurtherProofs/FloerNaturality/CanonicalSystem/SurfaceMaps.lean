/-
The chain maps of moves that keep the Heegaard surface.
-/
import Canon.StatementNotions.ChainNaturality

/-!
# Chain maps on one surface

The moves that keep the embedded Heegaard surface change the circles, the path of almost complex
structures or, in small steps, the complex structure of the surface.  Their chain maps, with their
composites and homotopy inverses, are naturality maps between vertices on one surface.

## Main definition

* `FurtherProofs.FloerNaturality.IsSurfaceMap n n' φ`: the composites of such maps.

## Main result

* `FurtherProofs.FloerNaturality.IsSurfaceMap.bodies_eq`: their ends split the manifold into the
  same two parts.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The map `φ` is the composite of the chain maps of a sequence of moves on one embedded surface,
forwards or backwards. -/
inductive IsSurfaceMap : ∀ n n' : FloerVertex X f s, (n.Chains →ₗ[ZMod 2] n'.Chains) → Prop
  /-- A change of the lower circles. -/
  | lower {n n' : FloerVertex X f s} (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : IsLowerChainMap n n' σ φ) : IsSurfaceMap n n' φ
  /-- A change of the upper circles. -/
  | upper {n n' : FloerVertex X f s} (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : IsUpperChainMap n n' σ φ) : IsSurfaceMap n n' φ
  /-- Another record of the same diagram, complex structure and path. -/
  | record {n n' : FloerVertex X f s} (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (hh : IsTransport (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n.path n'.diagram n'.path h)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : n.AreHomotopic n' φ (sameGenerators f s h)) :
      IsSurfaceMap n n' φ
  /-- A change of the path of almost complex structures. -/
  | continuation {n : FloerVertex X f s} {J : n.diagram.StructurePath}
      {hJ : J ∈ GenericPaths n.diagram}
      (φ : n.Chains →ₗ[ZMod 2] FloerVertex.Chains { n with path := J, mem_generic := hJ })
      (hφ : IsContinuationChainMap n J hJ φ) :
      IsSurfaceMap n { n with path := J, mem_generic := hJ } φ
  /-- A change of the complex structure and the path through regular choices. -/
  | perturbation {n n' : FloerVertex X f s}
      (hs : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : n.AreHomotopic n' φ (sameGenerators f s h)) :
      IsSurfaceMap n n' φ
  /-- A sequence backwards. -/
  | symm {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsSurfaceMap n n' φ)
      (ψ : n'.Chains →ₗ[ZMod 2] n.Chains) (hψ : n.IsHomotopyInverse n' φ ψ) : IsSurfaceMap n' n ψ
  /-- Two sequences, one after the other. -/
  | trans {n n' n'' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
      {φ' : n'.Chains →ₗ[ZMod 2] n''.Chains} (h : IsSurfaceMap n n' φ)
      (h' : IsSurfaceMap n' n'' φ') : IsSurfaceMap n n'' (φ' ∘ₗ φ)

/-- The vertices split the manifold into the same two parts. -/
theorem IsSurfaceMap.bodies_eq {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (h : IsSurfaceMap n n' φ) : n'.diagram.lowerBody = n.diagram.lowerBody ∧
      n'.diagram.upperBody = n.diagram.upperBody := by
  have key : ∀ {D D' : AnalyticDiagram X.orientation} {h : D.Surface ≃ₜ D'.Surface},
      IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h →
        D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody := fun h =>
    ⟨h.2.1.symm.trans (Set.image_id _), h.2.2.1.symm.trans (Set.image_id _)⟩
  induction h with
  | lower σ => exact σ.bodies_eq
  | upper σ => exact σ.bodies_eq
  | record _ hh => exact key hh.1
  | continuation => exact ⟨rfl, rfl⟩
  | perturbation _ _ hh => exact key hh
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih ih' => exact ⟨ih'.1.trans ih.1, ih'.2.trans ih.2⟩

end FurtherProofs.FloerNaturality
