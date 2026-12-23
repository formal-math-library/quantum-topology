import Canon.Lemmas.Links2.Manifold.ClosedBallCollar
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Canon.Published3.Manifold3.SolidTorus

/-!
# The closed solid torus

The solid torus of the ported proofs is the topological space `S¹ × D²` with `D²` the closed unit
disc of `ℂ`. The official one is `S¹ × D²` with `D²` the closed unit disc of `ℝ²`, as a smooth
3-manifold with boundary. The map `(z, w) ↦ (z, (re w, im w))` is a homeomorphism between them; it
carries core to core and the boundary torus `S¹ × ∂D²` onto the boundary of the manifold.
-/

open scoped Manifold
open Manifold

noncomputable section

namespace Published3.Links

/-- The closed unit disc of `ℂ` is homeomorphic to that of `ℝ²`, by `w ↦ (re w, im w)`. -/
def closedDiscHomeomorph : Port.ClosedDisc ≃ₜ Published2.ClosedBall 2 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun w => by
    refine mem_closedBall_zero_iff.trans (Iff.trans ?_ mem_closedBall_zero_iff.symm)
    exact (congrArg (· ≤ 1) (Complex.orthonormalBasisOneI.repr.norm_map w).symm).to_iff

/-- The homeomorphism of the discs keeps the norm. -/
theorem norm_val_closedDiscHomeomorph (w : Port.ClosedDisc) :
    ‖(closedDiscHomeomorph w).val‖ = ‖(w : ℂ)‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map w

/-- The two solid tori are homeomorphic, by `(z, w) ↦ (z, (re w, im w))`. -/
def solidTorusHomeomorph : Port.SolidTorus ≃ₜ Published3.SolidTorus :=
  ((Homeomorph.refl Circle).prodCongr closedDiscHomeomorph).trans (ModelChange.homeomorph _ _ _)

/-- **The closed solid torus.** The homeomorphism `(z, w) ↦ (z, (re w, im w))` of the two solid tori
carries the core circle to the core circle and the boundary torus `S¹ × ∂D²` onto the boundary of
the official 3-manifold. -/
theorem solidTorus_agreement :
    (∀ z w, solidTorusHomeomorph (z, w) = SolidTorus.mk z (closedDiscHomeomorph w)) ∧
      (∀ z, solidTorusHomeomorph (Port.SolidTorus.core z) = SolidTorus.core z) ∧
      solidTorusHomeomorph '' Port.SolidTorus.boundary = (𝓡∂ 3).boundary SolidTorus := by
  refine ⟨fun _ _ => rfl, fun z => ?_, ?_⟩
  · exact congrArg (SolidTorus.mk z) (Subtype.ext (map_zero Complex.orthonormalBasisOneI.repr))
  · rw [EuclideanProdOverHalfSpace.boundary_eq, ModelWithCorners.boundary_of_boundaryless_left]
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨(p.1, closedDiscHomeomorph ⟨p.2, by simp [Circle.norm_coe]⟩), ⟨trivial, ?_⟩, rfl⟩
      exact (Published2.ClosedBall.isBoundaryPoint_iff _).2
        ((norm_val_closedDiscHomeomorph _).trans (Circle.norm_coe p.2))
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨w, rfl⟩ := closedDiscHomeomorph.surjective w
      have h : ‖(w : ℂ)‖ = 1 := (norm_val_closedDiscHomeomorph w).symm.trans
        ((Published2.ClosedBall.isBoundaryPoint_iff _).1 hw)
      exact ⟨_, ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 h⟩), rfl⟩, rfl⟩

end Published3.Links
