/-
A state of the circle with two classes of simple objects in each component.
-/
import Canon.Lemmas.CraneYetter.NoTriangles
import Canon.Lemmas.DouglasReutter.PauliSkeleton
import Canon.Lemmas.Triangulation.SimplexBoundaryTwo
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A state of the circle with three different weights of the edges

The 2-category of words with two Pauli involutions over the trivial group has four classes of simple
objects, two in each of two components. The categories of endomorphisms of these objects have the
dimension `4`, and for a suitable pivotal structure some of the objects have the dimension `-1`. The
state of this file has such an object on all three edges of the boundary of a triangle.

* `Published3.PauliCircle.state`: the state.
* `Published3.PauliCircle.objDim_state`, `Published3.PauliCircle.homDim_state`,
  `Published3.PauliCircle.num_state`: the three numbers that belong to an edge.
-/

namespace Published3.PauliCircle

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

/-- The trivial bicharacter of the trivial group with complex values. -/
noncomputable abbrev one : Bichar (ZMod 1) ℂ :=
  Bichar.trivial (ZMod 1) ℂ

/-- The boundary of a triangle. -/
noncomputable abbrev circle :=
  TriangulationB.simplexBoundaryB 1

instance : IsEmpty circle.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  CraneYetter.isEmpty_ordTriangle_of_card_le_two fun _ hs =>
    TriangulationB.simplexBoundaryB.card_le_two hs

/-- The state of the circle with the object of the class `(1, 0)` on every edge. -/
noncomputable def state : DouglasReutter.State (Pauli.semistrict one)
    circle.complex.toPreAbstractSimplicialComplex where
  obj _ := Pauli.rep (ZMod 1) ℂ (1, 0)
  hom := isEmptyElim
  isSimple_obj _ := Pauli.isSimple _
  simple_hom := isEmptyElim

/-- A character for which the object on the edges has the dimension `-1`. -/
noncomputable def char : AddChar (ZMod 8 × ZMod 2) ℂ :=
  Pauli.exists_char.choose

/-- The pivotal structure that belongs to this character. -/
noncomputable abbrev pivotal :=
  Pauli.pivotal one char

/-- The object on an edge has the dimension `-1`. -/
theorem objDim_state (e : circle.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    (Pauli.isPrefusion one).objDim pivotal (state.obj e) = -1 := by
  rw [Pauli.objDim_eq, show (state.obj e).as = (1, 0) from rfl, AddChar.map_add_eq_mul,
    ← Pauli.exists_char.choose_spec, char]
  ring

/-- The category of endomorphisms of the object on an edge has the dimension `4`. -/
theorem homDim_state (e : circle.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    homDim ℂ (state.obj e) (state.obj e) = 4 := by
  rw [Pauli.homDim_self, ZMod.card]
  norm_num

/-- The component of the object on an edge has two classes of simple objects. -/
theorem num_state (e : circle.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    numSimpleClassesInComponent ⟨state.obj e, state.isSimple_obj e⟩ = 2 :=
  Pauli.numSimpleClassesInComponent_eq _

/-- A product of a constant over the three edges. -/
theorem finprod_edge (a : ℂ) :
    ∏ᶠ _e : circle.complex.toPreAbstractSimplicialComplex.OrdEdge, a = a ^ 3 := by
  have : Finite circle.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    Nat.finite_of_card_ne_zero (by rw [TriangulationB.simplexBoundaryB.natCard_ordEdge_one]; simp)
  rw [CraneYetter.finprod_const_eq_pow_card, TriangulationB.simplexBoundaryB.natCard_ordEdge_one]

/-- The dimension of the 2-category is `1 / 2`. -/
theorem dim_eq : Bicategory.dim (Pauli (ZMod 1) ℂ) ℂ = 2⁻¹ := by
  rw [Pauli.dim_eq one, ZMod.card]
  norm_num

end Published3.PauliCircle
