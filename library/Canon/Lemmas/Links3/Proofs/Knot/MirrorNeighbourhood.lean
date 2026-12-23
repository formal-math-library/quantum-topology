import Canon.Lemmas.Knot.MirrorReflection
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Published3.Knot.MirrorNeighbourhood

/-!
# Mirror images of tubes and of tubular neighbourhoods

`Canon.mirrorTube` is about tubes, which are maps of the closed solid torus `S¹ × D²`.  The official
mirror image `Published3.mirrorNeighbourhood` is about maps of `S¹ × ℂ`.  A tube is by definition
the restriction of an open embedding of `S¹ × ℂ`, and the restriction of the official mirror image
is the mirror image of the restriction.  The exteriors are the same, and so are the homeomorphisms
onto the exteriors of the mirror images.

## Main results

* `Published3.Links.MirrorTube.mirrorTube_apply`: the mirror images agree.
* `Published3.Links.MirrorTube.knotExterior_eq`, `mirrorExterior_apply`: the exteriors and the
  homeomorphisms between them agree.
-/

namespace Published3.Links.MirrorTube

open Canon Set

/-- The two reflections of the 3-sphere are the same map. -/
theorem sphereFlip_eq_mirrorReflection : sphereFlip = Knot.mirrorReflection := by
  ext x i
  rw [Knot.mirrorReflection_apply]
  fin_cases i <;> simp [sphereFlip, SphereThree.mk']

variable {τ : SolidTorus → SphereThree} {ν : Circle × ℂ → SphereThree}

/-- **Mirror images**: if the tube `τ` is the restriction of `ν` to the closed solid torus, then the
mirror image of `τ` is the restriction of the official mirror image of `ν`. -/
theorem mirrorTube_apply (h : ∀ p, τ p = ν (p.1, p.2)) (p : SolidTorus) :
    mirrorTube τ p = mirrorNeighbourhood ν (p.1, p.2) := by
  rw [mirrorTube, mirrorNeighbourhood, h, sphereFlip_eq_mirrorReflection]

/-- The exterior of a tube is the exterior left by the neighbourhood of which it is a
restriction. -/
theorem knotExterior_eq (h : ∀ p, τ p = ν (p.1, p.2)) :
    knotExterior τ = Knot.neighbourhoodExterior ν := by
  refine congrArg compl ((iUnion_const _).trans ?_)
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2), hp, (h p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), hp, h _⟩

/-- **Exteriors of mirror images**: the two homeomorphisms of the exterior of a knot onto the
exterior of its mirror image have the same values. -/
theorem mirrorExterior_apply (h : ∀ p, τ p = ν (p.1, p.2)) (x : knotExterior τ) :
    (Canon.mirrorExterior τ x : SphereThree) =
      Published3.mirrorExterior ν ⟨x, knotExterior_eq h ▸ x.2⟩ :=
  congrArg (fun f : SphereThree ≃ₜ SphereThree => f x) sphereFlip_eq_mirrorReflection

end Published3.Links.MirrorTube
