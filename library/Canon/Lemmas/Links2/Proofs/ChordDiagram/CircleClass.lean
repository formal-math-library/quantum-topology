/-
The class on the circle of a linear chord diagram, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.ChordDiagram.LongChord

/-!
# The class on the circle of a chord diagram on the line

`LinearChordDiagram.circleClass R D` is the chord diagram that `D` gives on the circle, in the space
of Gauss codes modulo the four-term relations.  Officially the line is closed by the linear map
`LinearChordDiagram.closeUp`, whose values are chord diagrams with `n` chords on the circle, modulo
the four-term relations.  The two spaces are isomorphic, and the two classes are the same.

## Main results

* `Published2.Links.CircleClass.degreeEquiv`: the isomorphism of the spaces.
* `Published2.Links.CircleClass.degreeEquiv_closeUp`: it carries the official closure of a linear
  chord diagram to its class on the circle.
-/

noncomputable section

open ChordDiagram (OnCircles Space)

namespace Published2.Links.CircleClass

variable (R : Type*) [CommRing R]

/-- The chord diagrams with `n` chords on the circle modulo the four-term relations are the part of
degree `n` of the space of Gauss codes. -/
def degreeEquiv (n : ℕ) : ChordDiagram.FramedModule R n ≃ₗ[R] Space.degree R 1 n :=
  (LongChord.circleModuleEquiv n R).symm.trans (Space.degreeEquiv 1 n R).symm

/-- The isomorphism sends the class of a chord diagram to the class of its Gauss codes. -/
theorem degreeEquiv_mk {n : ℕ} (C : {C : ChordDiagram // C.degree = n}) :
    (degreeEquiv R n (Submodule.Quotient.mk (Finsupp.single C 1)) : Space R 1) =
      Space.of R (LongChord.codeEquiv C) := by
  obtain ⟨D, rfl⟩ := (LongChord.circleEquiv n).surjective C
  rw [← LongChord.circleModuleEquiv_ofDiagram, degreeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, Space.coe_degreeEquiv_symm, Space.ofFramed_ofDiagram]
  exact congrArg _ (LongChord.codeEquiv.apply_symm_apply _).symm

/-- **The class on the circle is the official closure**: the isomorphism carries the closure of the
class of a linear chord diagram to `LinearChordDiagram.circleClass`, for every linear chord diagram
and every commutative ring of coefficients. -/
theorem degreeEquiv_closeUp (D : LinearChordDiagram) :
    (degreeEquiv R D.degree (LinearChordDiagram.closeUp R D.degree
      (Submodule.Quotient.mk (Finsupp.single ⟨D, rfl⟩ 1))) : Space R 1) = D.circleClass R := by
  have h : LinearChordDiagram.closeUp R D.degree
      (Submodule.Quotient.mk (Finsupp.single ⟨D, rfl⟩ 1)) =
      Submodule.Quotient.mk (Finsupp.single ⟨.mk D, rfl⟩ 1) := by
    refine congrArg Submodule.Quotient.mk ?_
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [h, degreeEquiv_mk]
  exact (Space.ofWords_of_isCode R (LinearChordDiagram.isCode_namedWord D.isNaming_min)).symm

end Published2.Links.CircleClass

end
