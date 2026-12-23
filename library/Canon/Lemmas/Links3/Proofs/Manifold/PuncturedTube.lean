/-
The solid torus less its core.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.PuncturedTube
import Canon.Lemmas.Links3.Proofs.Manifold.PortSolidTorus

/-!
# The solid torus less its core

The punctured solid torus of the proofs consists of the pairs `(w, z)` of a nonzero point `w` of the
closed unit disc of `ℂ` and a point `z` of the circle.  It is the complement of the official core
circle in the official solid torus, by `(w, z) ↦ (z, (re w, im w))`.

## Main results

* `Published3.Links.solidTorusHomeomorph_mem_range_core_iff`: the point `(z, w)` is on the core
  circle if and only if `w = 0`.
* `Published3.Links.puncturedTubeHomeomorph`: the punctured solid torus is homeomorphic to the
  complement of the core circle.
-/

noncomputable section

namespace Published3.Links

/-- The point `(z, w)` of the solid torus is on the core circle if and only if `w = 0`. -/
theorem solidTorusHomeomorph_mem_range_core_iff (p : Port.SolidTorus) :
    solidTorusHomeomorph p ∈ Set.range SolidTorus.core ↔ (p.2 : ℂ) = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    rw [← solidTorus_agreement.2.1 z] at hz
    rw [← solidTorusHomeomorph.injective hz]
    rfl
  · intro hp
    exact ⟨p.1, (solidTorus_agreement.2.1 p.1).symm.trans
      (congrArg solidTorusHomeomorph (Prod.ext rfl (Subtype.ext hp.symm)))⟩

/-- The punctured solid torus is homeomorphic to the complement of the core circle of the official
solid torus, by `(w, z) ↦ (z, (re w, im w))`. -/
def puncturedTubeHomeomorph :
    LowDimensionalTopology.Chambers.PuncturedTube ≃ₜ ((Set.range SolidTorus.core)ᶜ : Set SolidTorus) :=
  ((Homeomorph.prodComm _ _).trans solidTorusHomeomorph).subtype fun p =>
    (solidTorusHomeomorph_mem_range_core_iff (p.2, p.1)).not.symm

/-- **The solid torus less its core.** The homeomorphism of the punctured solid torus with the
complement of the official core circle is `(w, z) ↦ (z, (re w, im w))`. -/
theorem coe_puncturedTubeHomeomorph (p : LowDimensionalTopology.Chambers.PuncturedTube) :
    (puncturedTubeHomeomorph p : SolidTorus) =
      SolidTorus.mk p.1.2 (closedDiscHomeomorph p.1.1) :=
  rfl

end Published3.Links
