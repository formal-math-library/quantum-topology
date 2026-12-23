import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Sets.Opens

/-!
# Small paths in the base of a simply connected covering

If a simply connected space `E` has a surjective local homeomorphism to `X`, then every point of `X`
has a neighbourhood in which any two paths with the same ends are homotopic in `X`.
-/

namespace Published2.LocalSystem

open TopologicalSpace

/-- The total space of a covering need only be simply connected for the base to be semilocally
simply connected. -/
theorem exists_isOpen_homotopic {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] {p : E → X} (hp : IsLocalHomeomorph p) (hp' : Function.Surjective p)
    (x : X) :
    ∃ V : Opens X, x ∈ V ∧ ∀ ⦃y z : X⦄ (γ δ : Path y z), (∀ t, γ t ∈ V) → (∀ t, δ t ∈ V) →
      γ.Homotopic δ := by
  obtain ⟨e, rfl⟩ := hp' x
  obtain ⟨φ, he, rfl⟩ := hp e
  refine ⟨⟨φ.target, φ.open_target⟩, φ.map_source he, fun y z γ δ hγ hδ => ?_⟩
  let lift (γ : Path y z) (hγ : ∀ t, γ t ∈ φ.target) : Path (φ.symm y) (φ.symm z) :=
    ⟨⟨fun t => φ.symm (γ t), φ.continuousOn_symm.comp_continuous γ.continuous hγ⟩, by simp, by simp⟩
  have hy : y = φ (φ.symm y) := (φ.right_inv (by simpa using hγ 0)).symm
  have hz : z = φ (φ.symm z) := (φ.right_inv (by simpa using hγ 1)).symm
  have h := ((SimplyConnectedSpace.paths_homotopic (lift γ hγ) (lift δ hδ)).map
    ⟨φ, hp.continuous⟩).pathCast hy hz
  have e (γ : Path y z) (hγ : ∀ t, γ t ∈ φ.target) :
      ((lift γ hγ).map hp.continuous).cast hy hz = γ :=
    Path.ext (funext fun t => φ.right_inv (hγ t))
  rwa [e γ hγ, e δ hδ] at h

end Published2.LocalSystem
