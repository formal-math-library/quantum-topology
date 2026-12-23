import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.WeightedCancellation
import Canon.Published.Khovanov.AnnularPart

/-!
# The parts of the Khovanov differential in the annular grading

The Khovanov differential of a diagram on the annulus is the sum of parts that are homogeneous in
the annular grading.  `KhovanovB.WeightedCube.annularPart` reads them off from Lee's integer matrix
of a cube whose circles carry weights: it keeps the entries that preserve the quantum degree and
change the annular degree by `r`.  `Published.Khovanov.annularPart` takes the part of degree `r` of
any endomorphism of the Khovanov chains of an annular diagram.

The two agree on the cubes of annular diagrams, for every integer matrix: the first is the part of
annular degree `r` of the endomorphism given by the entries that preserve the quantum degree.  For
Lee's matrix this endomorphism is the Khovanov differential.

## Main results

* `Published.Links.AnnularPart.annularPart_differential`: the parts of the Khovanov differential
  agree.
* `Published.Links.AnnularPart.annularPart_eq`: the parts agree for every integer matrix.
-/

namespace Published.Links.AnnularPart

open KhovanovB Diagram CircleWeight HomogeneousPart CubeDegree
open ReidemeisterII (Gen)

universe u

variable {R : Type u} [CommRing R]

/-- The endomorphism of the Khovanov chains of a diagram whose coefficients on the generators are
the entries of a matrix: a generator goes to its row. -/
noncomputable def chainEnd (D : PD) (M : Matrix (Gen D.Circle) (Gen D.Circle) R) :
    Module.End R (EnhancedState D → R) :=
  Matrix.vecMulLinear (M.submatrix (EnhancedState.equivSigma D) (EnhancedState.equivSigma D))

variable (R) {A : AnnularPD} {w : A.toPD.Edge → ℤ}

/-- Let the weights `w` on the arcs of an annular diagram give the essential circles their signs and
the trivial circles the weight zero.  For every integer matrix `L` on the generators of the cube of
resolutions, `KhovanovB.WeightedCube.annularPart` of `L` is the part
`Published.Khovanov.annularPart`, of the same annular degree, of the endomorphism given by the
entries of `L` that preserve the quantum degree. -/
theorem annularPart_eq (hw : IsAnnularWeight A w)
    (L : Matrix (Gen A.toPD.Circle) (Gen A.toPD.Circle) ℤ) (r : ℤ) :
    chainEnd A.toPD (WeightedCube.annularPart R A.toPD.circleOf w L r) =
      Published.Khovanov.annularPart R A r
        (chainEnd A.toPD ((part qDegree 0 L).map fun z : ℤ => (z : R))) := by
  refine congrArg Matrix.vecMulLinear (Matrix.ext fun x y => ?_)
  simp only [WeightedCube.annularPart, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply,
    part_apply, biDeg, Prod.ext_iff, Prod.fst_add, Prod.snd_add, hw.kDegree_eq, chainEnd,
    Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, Matrix.row]
  split_ifs <;> simp_all

/-- The entries of Lee's matrix of a diagram that preserve the quantum degree give the Khovanov
differential. -/
theorem chainEnd_planarLeeCube (D : PD) :
    chainEnd D ((part qDegree 0 (planarLeeCube D)).map fun z : ℤ => (z : R)) =
      differential R D := by
  refine congrArg Matrix.vecMulLinear (Matrix.ext fun x y => congrArg (fun z : ℤ => (z : R)) ?_)
  refine Eq.trans ?_ (cubeIncidence_mul_eq (x := x) (y := y)).symm
  rw [part_apply, add_zero, ← qDegree_eq_cube, ← qDegree_eq_cube]

/-- **The annular parts of the Khovanov differential agree.** For a diagram on the annulus with its
weights, the part `Published.Khovanov.annularPart` of annular degree `r` of the Khovanov
differential is `KhovanovB.WeightedCube.annularPart` of Lee's matrix. -/
theorem annularPart_differential (A : AnnularPD) (r : ℤ) :
    Published.Khovanov.annularPart R A r (differential R A.toPD) =
      chainEnd A.toPD
        (WeightedCube.annularPart R A.toPD.circleOf A.arcSign (planarLeeCube A.toPD) r) := by
  rw [annularPart_eq R (isAnnularWeight_arcSign A), chainEnd_planarLeeCube]

end Published.Links.AnnularPart
