import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Other.Proofs.LinkHomology.Khovanov.Resolution

/-!
# The chain groups of the Khovanov bracket

Some proofs build the Khovanov bracket of a diagram `Canon.UnorientedDiagram` on the generators
`Canon.LinkHomology.KhovanovGenerator`; officially it is built on the enhanced states of a code
`Diagram.PD`. For a planar diagram the enhanced states of its code are the generators
(`KhovanovB.generatorEquiv`), and the chain groups of every bidegree correspond.

## Main results

* `Published3.Links.map_bracketChains`: the chain groups of a bidegree correspond.
-/

namespace Published3.Links

open Canon.LinkHomology Diagram

/-- **Chain groups of the Khovanov bracket.** For a planar diagram the bijection between the
enhanced states of its code and the generators of the bracket carries the chains of height `i` and
degree `j` of one bracket to those of the other. -/
theorem map_bracketChains (R : Type*) [CommRing R] (D : Canon.UnorientedDiagram) (h : D.IsPlanar)
    (i j : ℤ) :
    (bracketChains R D (i, j)).map
        (LinearEquiv.funCongrLeft R R (KhovanovB.generatorEquiv D h)).toLinearMap =
      KhovanovB.bracketPiece R (PD.ofUnoriented D h) i j := by
  have hdeg : ∀ x : KhovanovB.EnhancedState (PD.ofUnoriented D h),
      ((KhovanovB.generatorEquiv D h x).bracketHeight = i ∧
        (KhovanovB.generatorEquiv D h x).bracketDegree = j) ↔ x.height = i ∧ x.qDegree = j :=
    fun x => by rw [KhovanovB.bracketDegree_generatorEquiv]; rfl
  ext f
  constructor
  · rintro ⟨v, hv, rfl⟩ x hx
    exact (hdeg x).1 (not_not.1 fun hn => hx (hv _ hn))
  · intro hf
    refine ⟨(LinearEquiv.funCongrLeft R R (KhovanovB.generatorEquiv D h)).symm f, fun g hg => ?_,
      LinearEquiv.apply_symm_apply _ f⟩
    obtain ⟨x, rfl⟩ := (KhovanovB.generatorEquiv D h).surjective g
    have hx : f x = 0 := not_not.1 fun hn => hg ((hdeg x).2 (hf x hn))
    exact (congrArg f ((KhovanovB.generatorEquiv D h).symm_apply_apply x)).trans hx

end Published3.Links
