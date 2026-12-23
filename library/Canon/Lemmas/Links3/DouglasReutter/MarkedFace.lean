/-
A state of the boundary of a tetrahedron with a line of dimension -1 on one face.
-/
import Canon.Lemmas.Bicategory.GradedWords.RootBichar
import Canon.Lemmas.DouglasReutter.TwistedLineState
import Canon.Lemmas.Triangulation.SimplexBoundaryTwo
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A line of dimension `-1` on one face of a tetrahedron

In the 2-category of words graded by `ℤ/4`, twisted by the character `χ(j) = i ^ j`, the line of `1`
has the dimension `-1`. The state of this file has this line on the face `123` of the boundary of a
tetrahedron and lines of dimension `1` on the other faces.

* `Published3.MarkedFace.face`: the degrees of the lines on the faces.
* `Published3.MarkedFace.state`: the state.
* `Published3.MarkedFace.dim_state`, `Published3.MarkedFace.simpleDim_state`: the dimensions of the
  faces and the weights of the edges.
-/

namespace Published3.MarkedFace

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

/-- The boundary of a tetrahedron. -/
noncomputable abbrev sphere :=
  TriangulationB.simplexBoundaryB 2

/-- The vertices of a face. -/
def vertices (s : sphere.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    Fin 4 × Fin 4 × Fin 4 :=
  s.1

/-- The degrees of the lines on the faces of a tetrahedron: `1` on the face `123`, and `0` on the
others. -/
noncomputable def face : sphere.complex.toPreAbstractSimplicialComplex.OrdTriangle → ZMod 4 :=
  fun s => if vertices s = (1, 2, 3) then 1 else 0

/-- The trivial bicharacter of `ℤ/4` with complex values. -/
noncomputable abbrev one : Bichar (ZMod 4) ℂ :=
  rootBichar 4 1 (one_pow 4)

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The state with the lines of these degrees on the faces. -/
noncomputable abbrev state : DouglasReutter.State (semistrict one)
    sphere.complex.toPreAbstractSimplicialComplex :=
  DouglasReutter.lineState one _ face

/-- The pivotal structure twisted by the character `χ(j) = i ^ j`. -/
noncomputable abbrev twistedPivotal :=
  pivotalT one ZMod.stdAddChar DouglasReutter.stdAddChar_pow_four

/-- The dimension of the line on a face is `-1` for the face `123` and `1` for the others. -/
theorem dim_state (s : sphere.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (isPrefusion one).dim twistedPivotal (state.hom s) =
      if vertices s = (1, 2, 3) then -1 else 1 := by
  rw [DouglasReutter.dimT_hom_lineState, face]
  split_ifs
  · exact DouglasReutter.stdAddChar_one_sq
  · rw [AddChar.map_zero_eq_one, one_pow]

/-- A product over the faces with the factor `a` on the face `123` and `1` on the others. -/
theorem finprod_ite (a : ℂ) :
    (∏ᶠ s : sphere.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      if vertices s = (1, 2, 3) then a else 1) = a := by
  let p : Fin 4 × Fin 4 × Fin 4 := (1, 2, 3)
  have h1 : p.1 < p.2.1 := by decide
  have h2 : p.2.1 < p.2.2 := by decide
  have h3 : ({p.1, p.2.1, p.2.2} : Finset (Fin 4)) ≠ Finset.univ := by decide
  exact (finprod_eq_single (fun s : sphere.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
    if vertices s = (1, 2, 3) then a else 1) ⟨p, h1, h2, Finset.insert_nonempty _ _, h3⟩
    fun _ hs => if_neg fun h => hs (Subtype.ext h)).trans (if_pos rfl)

/-- The weight of an edge is `4`, the order of the group. -/
theorem simpleDim_state (e : sphere.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    (isPrefusion one).simpleDim twistedPivotal ⟨state.obj e, state.isSimple_obj e⟩ = 4 := by
  rw [simpleDimT_eq_card, ZMod.card]
  norm_num

/-- A product of a constant over the six edges. -/
theorem finprod_edge (a : ℂ) :
    ∏ᶠ _e : sphere.complex.toPreAbstractSimplicialComplex.OrdEdge, a = a ^ 6 := by
  have : Finite sphere.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    Nat.finite_of_card_ne_zero (by rw [TriangulationB.simplexBoundaryB.natCard_ordEdge_two]; simp)
  rw [CraneYetter.finprod_const_eq_pow_card, TriangulationB.simplexBoundaryB.natCard_ordEdge_two]

/-- The dimension of the 2-category is `1 / 4`. -/
theorem dim_eq : Bicategory.dim (Deloop (ZMod 4) ℂ) ℂ = 4⁻¹ := by
  rw [dim_deloop, ZMod.card]
  norm_num

end Published3.MarkedFace
