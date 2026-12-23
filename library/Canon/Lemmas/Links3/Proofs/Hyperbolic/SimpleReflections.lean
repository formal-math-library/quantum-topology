import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane
import Canon.Lemmas.FurtherProofs.UniversalPairing.ReflectionChamber.Rigid
import Canon.Published3.Hyperbolic.ReflectionRepresentation

/-!
# The Coxeter group of the simple reflections

A family of reflections of hyperbolic 3-space has the planes of its simple reflections. The graph
of orthogonal simple planes of the proofs is the official orthogonality graph of these planes, and
the action of its right-angled Coxeter group is the official reflection representation.

## Main definitions and results

* `simplePlane`: the oriented planes of the simple reflections.
* `simpleGraph_eq`: the graphs are equal.
* `groupCongr`, `simpleHom_eq`: the actions of the Coxeter groups agree.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

namespace Published3.Links.SimpleReflections

open CoxeterExtension UniversalPairing UniversalPairing.IsFamilyOf
open Published3.Hyperbolic Published3.Links.OrientedPlane

variable {G F : Type*} [Group G] [MulAction G F] {D : SimpleGraph F} {hD : IsInvariant G D}
  (P : ReflectionFamily (Reflection hD))

/-- The oriented plane of a simple reflection. -/
def simplePlane (z : {z // P.IsSimple z}) : OrientedPlane :=
  planeEquiv (P.wall z.1)

/-- **Orthogonality graphs.** The graph of the simple reflections is the orthogonality graph of
their planes. -/
theorem simpleGraph_eq : simpleGraph P = OrientedPlane.orthogonalityGraph (simplePlane P) := by
  ext z z'
  exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩

/-- Equal graphs have the same right-angled Coxeter group. -/
def groupCongr {S : Type*} {A B : SimpleGraph S} (h : A = B) :
    A.coxeterMatrix.Group ≃* B.coxeterMatrix.Group :=
  h ▸ MulEquiv.refl _

/-- The isomorphism of the Coxeter groups of equal graphs keeps the generators. -/
theorem groupCongr_simple {S : Type*} {A B : SimpleGraph S} (h : A = B) (s : S) :
    groupCongr h (A.coxeterMatrix.toCoxeterSystem.simple s) =
      B.coxeterMatrix.toCoxeterSystem.simple s := by
  subst h
  rfl

/-- **Reflection representations.** The Coxeter group of the simple reflections acts by the
reflection representation of their planes. -/
theorem simpleHom_eq : simpleHom P = (OrientedPlane.coxeterHom (simplePlane P)).comp
    (groupCongr (simpleGraph_eq P)).toMonoidHom := by
  refine (simpleGraph P).coxeterMatrix.toCoxeterSystem.ext_simple fun z => ?_
  rw [simpleHom_simple]
  refine .symm <| (congrArg (OrientedPlane.coxeterHom (simplePlane P))
    (groupCongr_simple (simpleGraph_eq P) z)).trans ?_
  exact SimpleGraph.coxeterLift_simple _ _ _ _ z

end Published3.Links.SimpleReflections
