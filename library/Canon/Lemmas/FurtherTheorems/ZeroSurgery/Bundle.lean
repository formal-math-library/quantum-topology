/-
Fibre bundles over the circle up to homeomorphism.
-/
import Canon.Lemmas.ConfigurationSpace.Manifold.Bundle
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.FibredOverCircle

/-!
# Bundles over the circle

A bundle keeps its fibre when the total space is replaced by a homeomorphic one, and a space with a
bundle over the circle whose fibre is a compact connected surface is fibred over the circle,
whatever the universe of the fibre.

## Main results

* `FurtherTheorems.ZeroSurgery.isFiberBundle_comp`
* `FurtherTheorems.ZeroSurgery.isFibredOverCircle_of_isFiberBundle`
-/

open Bundle

universe u

namespace FurtherTheorems.ZeroSurgery

/-- A homeomorphism followed by a fibre bundle is a fibre bundle. -/
theorem isFiberBundle_comp {B Z Z' F : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    [TopologicalSpace Z'] [TopologicalSpace F] {p : Z → B} (hp : IsFiberBundle F p)
    (h : Z' ≃ₜ Z) : IsFiberBundle F (p ∘ h) := fun b => by
  obtain ⟨e, he⟩ := hp b
  exact ⟨{
    toOpenPartialHomeomorph := h.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph
    baseSet := e.baseSet
    open_baseSet := e.open_baseSet
    source_eq := by ext x; simp [e.source_eq]
    target_eq := by ext x; simp [e.target_eq]
    proj_toFun := fun x hx => e.coe_fst (by simpa using hx) }, he⟩

/-- A space with a bundle over the circle whose fibre is a compact connected surface is fibred
over the circle. -/
theorem isFibredOverCircle_of_isFiberBundle {W : Type u} [TopologicalSpace W] {F : Type*}
    [TopologicalSpace F] [CompactSpace F] [ConnectedSpace F]
    (hF : TopManifold.IsTopologicalManifold 2 F) {p : C(W, Circle)} (hp : IsFiberBundle F p) :
    Manifold3.IsFibredOverCircle W := by
  obtain ⟨e, he⟩ := hp 1
  let h := (e.preimageSingletonHomeomorph he).symm
  exact ⟨p, p ⁻¹' {1}, inferInstance, h.compactSpace, hF.of_homeomorph h,
    h.surjective.connectedSpace h.continuous, hp.congr_fiber h⟩

end FurtherTheorems.ZeroSurgery
