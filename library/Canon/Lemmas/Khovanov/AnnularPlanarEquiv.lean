/-
Equivalences of weighted cubes as equivalences of the sutured complexes of annular diagrams.
-/
import Canon.Lemmas.Khovanov.AnnularEquivariance
import Canon.Lemmas.Khovanov.WeightedMoveEquiv

/-!
# From weighted cubes to the sutured annular complex

The annular part of the weighted cube of a diagram on the annulus is the sutured annular
complex, with its generators renamed, and the three gradings shifted by the numbers of crossings
of each sign are `(i, j, k)`.  Hence an equivalence of weighted cubes gives isomorphisms of the
parts of one tridegree of sutured annular homology, over any commutative ring.

## Main results

* `KhovanovB.homologyEquivOver_of_planarEquiv`: the equivalence of the sutured complexes.
* `KhovanovB.homologyEquivOver_annularOperators`: the form used for `sl₂(∧)` over `ℂ`.
* `KhovanovB.exists_linearEquiv_map_skhPiece_of_planarEquiv`: the isomorphism of homologies.
-/

namespace KhovanovB

open Diagram CircleWeight Cancellation WeightedCube HomogeneousPart

universe u

variable {R : Type u} [CommRing R]

/-- The shift of the height that gives the homological degree of an oriented diagram. -/
def heightShift (D : PD) (o : D.Orientation) : ℤ :=
  -((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)

/-- The shift of the degree that gives the quantum degree of an oriented diagram. -/
def degreeShift (D : PD) (o : D.Orientation) : ℤ :=
  ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) -
    2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)

/-- With annular weights the shifted gradings of the cube are the tridegree of a generator. -/
theorem triDeg_equivSigma {A : AnnularPD} {w : A.toPD.Edge → ℤ} (hw : IsAnnularWeight A w)
    (o : A.toPD.Orientation) (x : EnhancedState A.toPD) :
    triDeg A.toPD.circleOf w (heightShift A.toPD o) (degreeShift A.toPD o)
        (EnhancedState.equivSigma A.toPD x) = orientedTriDegree A o x := by
  simp only [triDeg, orientedTriDegree, hw.kDegree_eq, homologicalDegree_eq_height,
    quantumDegree_eq_qDegree, heightShift, degreeShift, ← sub_eq_add_neg, Prod.mk.injEq,
    true_and, and_true]
  ring

/-- The operators `f`, `e` and `v₋₂` on the sutured chains over a commutative ring. -/
noncomputable def annularTriple (R : Type u) [CommRing R] (A : AnnularPD) :
    Fin 3 → (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R) :=
  ![evenOperator R A !![0, 0; 1, 0], evenOperator R A !![0, 1; 0, 0],
    kComponent R mulCoeff comulCoeff A (-2)]

/-- The sutured complex and the annular part of the weighted cube differ by the names of the
generators, and so do the three operators. -/
theorem homologyEquivOver_annularDifferential {A : AnnularPD} {w : A.toPD.Edge → ℤ}
    (hw : IsAnnularWeight A w) (o : A.toPD.Orientation) :
    HomologyEquivOver (annularDifferential R A) (orientedTriDegree A o) (annularTriple R A)
        (annularPart R A.toPD.circleOf w (planarLeeCube A.toPD) 0).vecMulLinear
        (triDeg A.toPD.circleOf w (heightShift A.toPD o) (degreeShift A.toPD o))
        (fun j => (weightOps R A.toPD.circleOf w (planarLeeCube A.toPD) j).vecMulLinear) ∧
      HomologyEquivOver (annularPart R A.toPD.circleOf w (planarLeeCube A.toPD) 0).vecMulLinear
        (triDeg A.toPD.circleOf w (heightShift A.toPD o) (degreeShift A.toPD o))
        (fun j => (weightOps R A.toPD.circleOf w (planarLeeCube A.toPD) j).vecMulLinear)
        (annularDifferential R A) (orientedTriDegree A o) (annularTriple R A) := by
  let σ := EnhancedState.equivSigma A.toPD
  have hd : annularDifferential R A = Matrix.vecMulLinear ((annularPart R A.toPD.circleOf w
      (planarLeeCube A.toPD) 0).submatrix σ σ) := by
    rw [annularDifferential, kComponent_mul_eq R hw, chainHom_transpose]
    rfl
  have hT : annularTriple R A = fun j => Matrix.vecMulLinear ((weightOps R A.toPD.circleOf w
      (planarLeeCube A.toPD) j).submatrix σ σ) := by
    funext j
    fin_cases j
    · show evenOperator R A !![0, 0; 1, 0] = _
      rw [evenOperator_eq R hw _ (by simp), CurrentRelations.combination_apply]
      simp [chainHom_transpose]
      rfl
    · show evenOperator R A !![0, 1; 0, 0] = _
      rw [evenOperator_eq R hw _ (by simp), CurrentRelations.combination_apply]
      simp [chainHom_transpose]
      rfl
    · show kComponent R mulCoeff comulCoeff A (-2) = _
      rw [kComponent_mul_eq R hw, chainHom_transpose]
      rfl
  rw [hd, hT]
  constructor
  · exact homologyEquivOver_scale _ _ _ _ σ.symm (fun _ => 1) (fun x y => by simp)
      (fun j x y => by simp) _ _ fun x => by rw [← triDeg_equivSigma hw o, Equiv.apply_symm_apply]
  · exact homologyEquivOver_scale _ _ _ _ σ (fun _ => 1) (fun x y => by simp)
      (fun j x y => by simp) _ _ fun x => triDeg_equivSigma hw o x

/-- **An equivalence of the weighted cubes gives one of the sutured complexes with their three
operators.** -/
theorem homologyEquivOver_of_planarEquiv {A A' : AnnularPD} {w : A.toPD.Edge → ℤ}
    {w' : A'.toPD.Edge → ℤ} (hw : IsAnnularWeight A w) (hw' : IsAnnularWeight A' w')
    (o : A.toPD.Orientation) (o' : A'.toPD.Orientation)
    (h : PlanarEquiv R A.toPD w (heightShift A.toPD o) (degreeShift A.toPD o) A'.toPD w'
      (heightShift A'.toPD o') (degreeShift A'.toPD o')) :
    HomologyEquivOver (annularDifferential R A) (orientedTriDegree A o) (annularTriple R A)
      (annularDifferential R A') (orientedTriDegree A' o') (annularTriple R A') :=
  ((homologyEquivOver_annularDifferential hw o).1.trans h).trans
    (homologyEquivOver_annularDifferential hw' o').2

/-- **An equivalence of the weighted cubes gives one of the sutured complexes over `ℂ` that keeps
`f` and `v₋₂`.** -/
theorem homologyEquivOver_annularOperators {A A' : AnnularPD} {w : A.toPD.Edge → ℤ}
    {w' : A'.toPD.Edge → ℤ} (hw : IsAnnularWeight A w) (hw' : IsAnnularWeight A' w')
    (o : A.toPD.Orientation) (o' : A'.toPD.Orientation)
    (h : PlanarEquiv ℂ A.toPD w (heightShift A.toPD o) (degreeShift A.toPD o) A'.toPD w'
      (heightShift A'.toPD o') (degreeShift A'.toPD o')) :
    HomologyEquivOver (annularDifferential ℂ A) (orientedTriDegree A o) (annularOperators A)
      (annularDifferential ℂ A') (orientedTriDegree A' o') (annularOperators A') := by
  obtain ⟨f, g, h1, h2, h3, h4, h5, h6, h7⟩ := homologyEquivOver_of_planarEquiv hw hw' o o' h
  refine ⟨f, g, h1, h2, h3, h4, h5, h6, fun b z hz => ?_⟩
  cases b
  · exact h7 0 z hz
  · exact h7 2 z hz

/-- **An equivalence of the weighted cubes gives an isomorphism of sutured annular homologies
that maps each part onto the part of the same tridegree.** -/
theorem exists_linearEquiv_map_skhPiece_of_planarEquiv {A A' : AnnularPD} {w : A.toPD.Edge → ℤ}
    {w' : A'.toPD.Edge → ℤ} (hw : IsAnnularWeight A w) (hw' : IsAnnularWeight A' w')
    (o : A.toPD.Orientation) (o' : A'.toPD.Orientation)
    (h : PlanarEquiv R A.toPD w (heightShift A.toPD o) (degreeShift A.toPD o) A'.toPD w'
      (heightShift A'.toPD o') (degreeShift A'.toPD o')) :
    ∃ e : SKh R A ≃ₗ[R] SKh R A',
      ∀ i j k : ℤ, (skhPiece R A o i j k).map e.toLinearMap = skhPiece R A' o' i j k := by
  obtain ⟨e, he, -⟩ :=
    exists_linearEquiv_map_skhPiece (homologyEquivOver_of_planarEquiv hw hw' o o' h)
  exact ⟨e, he⟩

end KhovanovB
