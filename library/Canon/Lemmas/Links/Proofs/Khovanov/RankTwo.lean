import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.BigradedCohomology
import Canon.Khovanov.RankTwoFrobenius
import Canon.Lemmas.SharedLemmasB.RankTwoIncidence
import Canon.Lemmas.Khovanov.RankTwoEnhanced
import Canon.Lemmas.Khovanov.RankTwoMoves
import Canon.Published.Khovanov.Shifts
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Khovanov homology over a rank two Frobenius algebra

The proof that the complex of a rank two Frobenius algebra is invariant under the Reidemeister
moves works with a table of structure constants, a matrix and a grading on labelled states, and two
integer shifts.  We compare each of them with the notion that it stands for.

## Main results

* `Published.Links.RankTwo.isTable_iff`: `KhovanovB.RankTwo.IsTable` says that the tables are the
  structure constants of the Frobenius algebra `KhovanovB.rankTwoFrobenius` in its basis `1`, `X`.
* `Published.Links.RankTwo.isTable_iff_cubeMatrix_eq`: for these tables, and for no others, the
  matrix `KhovanovB.RankTwo.cubeMatrix` is `KhovanovB.rankTwoIncidence` for all diagrams.
* `Published.Links.RankTwo.heightShift_eq`, `Published.Links.RankTwo.degreeShift_eq`: the shifts
  are those of the Khovanov complex; the shift of the degree has the opposite sign.
* `Published.Links.RankTwo.cubeGrading_eq_iff`: `KhovanovB.RankTwo.cubeGrading` gives the
  homological degree and the negative of the quantum degree, up to two constants.
-/

noncomputable section

open Diagram KhovanovB Module
open scoped TensorProduct QuadraticAlgebra

namespace Published.Links.RankTwo

variable {R : Type*} [CommRing R]

/-! ### The structure constants -/

/-- The basis `1`, `X` of the algebra `R[X]/(X² - hX - t)`, indexed by `false` and `true`. -/
def quadraticBasis (h t : R) : Basis Bool R (QuadraticAlgebra R t h) :=
  (QuadraticAlgebra.basis t h).reindex finTwoEquiv

/-- The coefficients of an element of `R[X]/(X² - hX - t)` in the basis `1`, `X`. -/
theorem quadraticBasis_repr (h t : R) (a : QuadraticAlgebra R t h) (w : Bool) :
    (quadraticBasis h t).repr a w = if w then a.im else a.re := by
  rw [quadraticBasis, Basis.repr_reindex_apply, QuadraticAlgebra.basis_repr_apply]
  cases w <;> rfl

/-- The elements of the basis `1`, `X`. -/
theorem quadraticBasis_apply (h t : R) (u : Bool) :
    quadraticBasis h t u = if u then ω else 1 := by
  refine (quadraticBasis h t).repr.injective (Finsupp.ext fun w => ?_)
  rw [Basis.repr_self, quadraticBasis_repr]
  cases u <;> cases w <;> simp

/-- The structure constants of the product of `R[X]/(X² - hX - t)`. -/
theorem quadraticBasis_repr_mul (h t : R) (u v w : Bool) :
    (quadraticBasis h t).repr (quadraticBasis h t u * quadraticBasis h t v) w =
      rankTwoMulCoeff h t u v w := by
  rw [quadraticBasis_apply, quadraticBasis_apply, quadraticBasis_repr]
  cases u <;> cases v <;> cases w <;> simp [rankTwoMulCoeff]

/-- The structure constants of the coproduct of `R[X]/(X² - hX - t)`. -/
theorem quadraticBasis_repr_comul (h t : R) (u v w : Bool) :
    ((quadraticBasis h t).tensorProduct (quadraticBasis h t)).repr
      (rankTwoComul h t (quadraticBasis h t u)) (v, w) = rankTwoComulCoeff h t u v w := by
  cases u <;> cases v <;> cases w <;>
    simp [quadraticBasis_apply, rankTwoComul_one, rankTwoComul_omega, quadraticBasis_repr,
      rankTwoComulCoeff]

/-- The basis `1`, `X` of the rank two Frobenius algebra `KhovanovB.rankTwoFrobenius h t`, indexed
by `false` and `true`. -/
def frobeniusBasis (h t : R) : Basis Bool R (rankTwoFrobenius h t) :=
  quadraticBasis h t

/-- **The tables of a rank two Frobenius algebra.**  `KhovanovB.RankTwo.IsTable h t m Δ` says that
`m u v w` is the coefficient of `w` in the product of `u` and `v`, and `Δ u v w` that of `v ⊗ w` in
the coproduct of `u`, for the basis `1`, `X` of the algebra `KhovanovB.rankTwoFrobenius h t`. -/
theorem isTable_iff (h t : R) (m Δ : Bool → Bool → Bool → R) :
    RankTwo.IsTable h t m Δ ↔
      (∀ u v w, m u v w =
        (frobeniusBasis h t).repr (frobeniusBasis h t u * frobeniusBasis h t v) w) ∧
      ∀ u v w, Δ u v w = ((frobeniusBasis h t).tensorProduct (frobeniusBasis h t)).repr
        (Coalgebra.comul (R := R) (frobeniusBasis h t u)) (v, w) :=
  ⟨fun H => ⟨fun u v w => (H.1 u v w).trans (quadraticBasis_repr_mul h t u v w).symm,
    fun u v w => (H.2 u v w).trans (quadraticBasis_repr_comul h t u v w).symm⟩,
    fun H => ⟨fun u v w => (H.1 u v w).trans (quadraticBasis_repr_mul h t u v w),
      fun u v w => (H.2 u v w).trans (quadraticBasis_repr_comul h t u v w)⟩⟩

/-! ### The matrix of the cube -/

/-- An edge of the cube that merges two circles shows the structure constants of the product. -/
theorem cubeMatrix_merge (D : PD) (m Δ : Bool → Bool → Bool → R) {s : D.State} {c : D.Crossing}
    (hs : s c = false) (hc : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) (u v w : Bool) :
    RankTwo.cubeMatrix D m Δ
      ⟨s, fun C => if C = D.dartCircle s (c, 0) then u else if C = D.dartCircle s (c, 2) then v
        else w⟩ ⟨Function.update s c true, fun _ => w⟩ =
      (CubeCommutes.edgeSign s c : R) * m u v w := by
  refine ((RankTwo.isCubeIncidence_cubeMatrix D m Δ).merge ⟨s, _⟩ ⟨Function.update s c true, _⟩ c
    hs rfl (fun z h₀ h₂ => ((if_neg h₀).trans (if_neg h₂)).symm) hc).trans ?_
  congr 2
  · exact if_pos rfl
  · exact (if_neg hc.symm).trans (if_pos rfl)

/-- An edge of the cube that splits the only circle of a state shows the structure constants of the
coproduct. -/
theorem cubeMatrix_split (D : PD) (m Δ : Bool → Bool → Bool → R) {s : D.State} {c : D.Crossing}
    (hs : s c = false) (hall : ∀ C : D.Circle s, C = D.dartCircle s (c, 0))
    (hc : D.dartCircle (Function.update s c true) (c, 0) ≠
      D.dartCircle (Function.update s c true) (c, 2)) (u v w : Bool) :
    RankTwo.cubeMatrix D m Δ ⟨s, fun _ => u⟩ ⟨Function.update s c true, fun C =>
      if C = D.dartCircle (Function.update s c true) (c, 0) then v else w⟩ =
      (CubeCommutes.edgeSign s c : R) * Δ u v w := by
  refine ((RankTwo.isCubeIncidence_cubeMatrix D m Δ).split ⟨s, _⟩ ⟨Function.update s c true, _⟩ c
    hs rfl (fun z h₀ _ => absurd (hall _) h₀) (hall _).symm).trans ?_
  congr 2
  · exact if_pos rfl
  · exact if_neg hc.symm

/-- The cubes of the two diagrams with one crossing determine the structure constants. -/
theorem eq_of_cubeMatrix_eq {m Δ m' Δ' : Bool → Bool → Bool → R}
    (h : RankTwo.cubeMatrix Example.kink m Δ = RankTwo.cubeMatrix Example.kink m' Δ')
    (h' : RankTwo.cubeMatrix Example.kinkNeg m Δ = RankTwo.cubeMatrix Example.kinkNeg m' Δ') :
    m = m' ∧ Δ = Δ' := by
  have hu (n : ℕ) : IsUnit (((-1) ^ n : ℤ) : R) :=
    (isUnit_one.neg.pow n).map (Int.castRingHom R)
  constructor
  · funext u v w
    have key (m Δ : Bool → Bool → Bool → R) := cubeMatrix_merge Example.kink m Δ
      (s := fun _ => false) (c := (0 : Fin 1)) rfl (by decide) u v w
    exact (hu _).mul_left_cancel ((key m Δ).symm.trans ((congrFun₂ h _ _).trans (key m' Δ')))
  · funext u v w
    have key (m Δ : Bool → Bool → Bool → R) := cubeMatrix_split Example.kinkNeg m Δ
      (s := fun _ => false) (c := (0 : Fin 1)) rfl (by decide) (by decide) u v w
    exact (hu _).mul_left_cancel ((key m Δ).symm.trans ((congrFun₂ h' _ _).trans (key m' Δ')))

/-- The tables of a rank two Frobenius algebra give its matrix on every diagram. -/
theorem cubeMatrix_submatrix (h t : R) (D : PD) (hσ : IsSignAssignment D edgeSign) :
    (RankTwo.cubeMatrix D (rankTwoMulCoeff h t) (rankTwoComulCoeff h t)).submatrix
      (EnhancedState.equivSigma D) (EnhancedState.equivSigma D) =
      Matrix.of (rankTwoIncidence h t D edgeSign hσ) :=
  Matrix.ext fun x y => (FurtherNotions.rankTwoIncidence_edgeSign h t D hσ x y).symm

/-- The standard signs of the edges are a sign assignment. -/
theorem isSignAssignment_edgeSign (D : PD) : IsSignAssignment D edgeSign :=
  ⟨fun _ _ => neg_one_pow_eq_or ℤ _, fun s _ _ hne hc hc' =>
    CubeCommutes.edgeSign_antisymm s hne hc hc'⟩

/-- **The matrix of the cube of a rank two Frobenius algebra.**  The matrix
`KhovanovB.RankTwo.cubeMatrix` of the tables `m` and `Δ` is the matrix `KhovanovB.rankTwoIncidence`
of the algebra `R[X]/(X² - hX - t)`, with the standard signs, for every diagram if and only if `m`
and `Δ` are the tables of this algebra.  The enhanced states of a diagram are read as pairs of a
state and a labelling of its circles. -/
theorem isTable_iff_cubeMatrix_eq (h t : R) (m Δ : Bool → Bool → Bool → R) :
    RankTwo.IsTable h t m Δ ↔ ∀ D : PD,
      (RankTwo.cubeMatrix D m Δ).submatrix (EnhancedState.equivSigma D)
        (EnhancedState.equivSigma D) =
        Matrix.of (rankTwoIncidence h t D edgeSign (isSignAssignment_edgeSign D)) := by
  constructor
  · intro H D
    obtain rfl : m = rankTwoMulCoeff h t := funext₃ H.1
    obtain rfl : Δ = rankTwoComulCoeff h t := funext₃ H.2
    exact cubeMatrix_submatrix h t D _
  · intro H
    have key (D : PD) : RankTwo.cubeMatrix D m Δ =
        RankTwo.cubeMatrix D (rankTwoMulCoeff h t) (rankTwoComulCoeff h t) :=
      (Matrix.reindex (EnhancedState.equivSigma D).symm (EnhancedState.equivSigma D).symm).injective
        ((H D).trans (cubeMatrix_submatrix h t D _).symm)
    obtain ⟨rfl, rfl⟩ := eq_of_cubeMatrix_eq (key _) (key _)
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### The shifts and the gradings -/

/-- **The shift of the height.**  The two shifts `KhovanovB.RankTwo.heightShift` and
`Published.Khovanov.heightShift` of an oriented diagram are equal. -/
theorem heightShift_eq (D : PD) (o : D.Orientation) :
    RankTwo.heightShift ⟨D, o⟩ = Khovanov.heightShift D o :=
  rfl

/-- **The shift of the degree.**  The shift `KhovanovB.RankTwo.degreeShift` of an oriented diagram,
which is added to the negative of the quantum degree, is the negative of
`Published.Khovanov.degreeShift`, which is added to the quantum degree. -/
theorem degreeShift_eq (D : PD) (o : D.Orientation) :
    RankTwo.degreeShift ⟨D, o⟩ = -Khovanov.degreeShift D o := by
  simp only [RankTwo.degreeShift, Khovanov.degreeShift, LinkDiagram.numPositive,
    LinkDiagram.numNegative, neg_sub]

/-- The homological degree of an enhanced state is its height, moved by the shift of the height. -/
theorem homologicalDegree_eq {D : PD} (o : D.Orientation) (x : EnhancedState D) :
    x.homologicalDegree o = x.height + Khovanov.heightShift D o :=
  sub_eq_add_neg _ _

/-- The quantum degree of an enhanced state is its degree, moved by the shift of the degree. -/
theorem quantumDegree_eq {D : PD} (o : D.Orientation) (x : EnhancedState D) :
    x.quantumDegree o = x.qDegree + Khovanov.degreeShift D o := by
  simp only [EnhancedState.quantumDegree, EnhancedState.pDegree, EnhancedState.homologicalDegree,
    EnhancedState.qDegree, EnhancedState.height, Khovanov.degreeShift, LinkDiagram.numPositive,
    LinkDiagram.numNegative]
  ring

/-- The value of `KhovanovB.RankTwo.cubeGrading` at an enhanced state. -/
theorem cubeGrading_equivSigma {D : PD} (c d : ℤ) (x : EnhancedState D) :
    RankTwo.cubeGrading D c d (EnhancedState.equivSigma D x) = (x.height + c, -x.qDegree + d) :=
  (KhovanovB.RankTwo.gr_equivSigma c d (EnhancedState.equivSigma D x)).symm

/-- **The grading of the cube.**  With the two shifts of an oriented diagram the value of
`KhovanovB.RankTwo.cubeGrading` at an enhanced state consists of its homological degree and the
negative of its quantum degree. -/
theorem cubeGrading_eq {D : PD} (o : D.Orientation) (x : EnhancedState D) :
    RankTwo.cubeGrading D (RankTwo.heightShift ⟨D, o⟩) (RankTwo.degreeShift ⟨D, o⟩)
      (EnhancedState.equivSigma D x) = (x.homologicalDegree o, -x.quantumDegree o) := by
  rw [cubeGrading_equivSigma, homologicalDegree_eq, quantumDegree_eq, heightShift_eq,
    degreeShift_eq, neg_add]

/-- A vector of the standard basis lies in the span of some vectors of this basis only if it is one
of them. -/
theorem basisFun_mem_span_iff [Nontrivial R] {ι : Type*} [Finite ι] (S : Set ι) (x : ι) :
    Pi.basisFun R ι x ∈ Submodule.span R (Pi.basisFun R ι '' S) ↔ x ∈ S := by
  simp [Basis.mem_span_image, Finsupp.support_single]

/-- **The two gradings of the Khovanov complex.**  The generator of an enhanced state `x` lies in
the piece of degree `i` of `KhovanovB.homologicalGrading` and in the piece of degree `j` of
`KhovanovB.quantumGrading` exactly when the value of `KhovanovB.RankTwo.cubeGrading` at `x` is
`(i, -j)`, up to the two constants `c` and `d` of this function, which are compared with the shifts
of the oriented diagram. -/
theorem cubeGrading_eq_iff [Nontrivial R] {D : PD} (o : D.Orientation) (c d i j : ℤ)
    (x : EnhancedState D) :
    Pi.basisFun R (EnhancedState D) x ∈ homologicalGrading R D o i ⊓ quantumGrading R D o j ↔
      RankTwo.cubeGrading D c d (EnhancedState.equivSigma D x) =
        (i + (c - Khovanov.heightShift D o), -j + (d + Khovanov.degreeShift D o)) := by
  rw [cubeGrading_equivSigma, Prod.mk.injEq, Submodule.mem_inf, homologicalGrading, quantumGrading,
    basisFun_mem_span_iff, basisFun_mem_span_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    homologicalDegree_eq, quantumDegree_eq]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

end Published.Links.RankTwo
