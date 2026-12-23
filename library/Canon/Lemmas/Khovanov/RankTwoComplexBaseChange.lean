/-
The complex of a rank two Frobenius system under a change of rings, and its classical cases.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Lemmas.Homology.MatrixComplexBaseChange
import Canon.Lemmas.Khovanov.RankTwoSpecialisation

/-!
# Change of rings in the rank two complex

The complex `KhovanovB.rankTwoComplex` of parameters `h`, `t` goes, under extension of scalars
along `φ : R →+* S`, to the complex of the parameters `φ h`, `φ t`.  With the standard signs the
matrix of the cube is Khovanov's at `(h, t) = (0, 0)` and Lee's at `(0, 1)`.

## Main results

* `KhovanovB.RankTwo.map_rankTwoIncidence`: naturality of the matrix of the cube.
* `KhovanovB.RankTwo.exists_extendScalarsIso`, `KhovanovB.RankTwo.nonempty_extendScalarsIso`:
  extension of scalars of the complex.
* `KhovanovB.RankTwo.rankTwoIncidence_zero_zero`, `KhovanovB.RankTwo.rankTwoIncidence_zero_one`:
  the two classical cases.
-/

namespace KhovanovB

open Diagram CategoryTheory

universe u

namespace RankTwo

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The matrix of the rank two cube commutes with ring homomorphisms. -/
theorem map_rankTwoIncidence (φ : R →+* S) (h t : R) {D : PD} (σ : D.State → D.Crossing → ℤ)
    (hσ : IsSignAssignment D σ) (x y : EnhancedState D) :
    φ (rankTwoIncidence h t D σ hσ x y) = rankTwoIncidence (φ h) (φ t) D σ hσ x y :=
  map_edgeSum φ (rankTwoMulCoeff h t) (rankTwoComulCoeff h t) (rankTwoMulCoeff (φ h) (φ t))
    (rankTwoComulCoeff (φ h) (φ t))
    (fun u v w => by simp only [rankTwoMulCoeff, apply_ite φ, map_one, map_zero])
    (fun u v w => by simp only [rankTwoComulCoeff, apply_ite φ, map_one, map_zero, map_neg])
    (rankTwoEdgeCoeff h t D) (fun _ _ _ => rfl) (rankTwoEdgeCoeff (φ h) (φ t) D)
    (fun _ _ _ => rfl) σ x y

/-- **Change of rings.** Extension of scalars along `φ` carries the complex of `h`, `t` to the
complex of `φ h`, `φ t`, component by component by the isomorphisms of free modules. -/
theorem exists_extendScalarsIso (φ : R →+* S) (h t : R) (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    ∃ e : ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (rankTwoComplex h t D o σ hσ) ≅ rankTwoComplex (φ h) (φ t) D o σ hσ,
      ∀ i, e.hom.f i = (MatrixBaseChange.extendScalarsFreeIso φ {x : EnhancedState D // x.height =
        i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}).hom := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => MatrixBaseChange.extendScalarsFreeIso φ
    {x : EnhancedState D // x.height =
      i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
    fun i j hij => ?_, fun _ => rfl⟩
  obtain rfl : i + 1 = j := hij
  simp only [rankTwoComplex, Functor.mapHomologicalComplex_obj_d, CochainComplex.of_d]
  have key := MatrixBaseChange.extendScalarsFreeIso_naturality φ (Matrix.of
    fun (x : {x : EnhancedState D // x.height =
        i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
      (y : {y : EnhancedState D // y.height =
        i + 1 + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card}) =>
      rankTwoIncidence h t D σ hσ x.1 y.1)
  simp only [Matrix.map, Matrix.of_apply, map_rankTwoIncidence] at key
  exact key.symm

/-- Extension of scalars along `φ` gives a complex isomorphic to that of `φ h`, `φ t`. -/
theorem nonempty_extendScalarsIso (φ : R →+* S) (h t : R) (D : PD) (o : D.Orientation)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) :
    Nonempty (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (rankTwoComplex h t D o σ hσ) ≅ rankTwoComplex (φ h) (φ t) D o σ hσ) :=
  ⟨(exists_extendScalarsIso φ h t D o σ hσ).choose⟩

/-- At `h = t = 0` with the standard signs the matrix of the cube is Khovanov's. -/
theorem rankTwoIncidence_zero_zero {D : PD} (hσ : IsSignAssignment D edgeSign)
    (x y : EnhancedState D) :
    rankTwoIncidence (0 : R) 0 D edgeSign hσ x y = (incidence D x y : R) :=
  edgeSum_eq_intCast mulCoeff comulCoeff (rankTwoMulCoeff (0 : R) 0) (rankTwoComulCoeff (0 : R) 0)
    (fun u v w => (table_zero_zero u v w).1) (fun u v w => (table_zero_zero u v w).2)
    (rankTwoEdgeCoeff 0 0 D) (fun _ _ _ => rfl) x y

/-- At `h = 0`, `t = 1` with the standard signs the matrix of the cube is Lee's. -/
theorem rankTwoIncidence_zero_one {D : PD} (hσ : IsSignAssignment D edgeSign)
    (x y : EnhancedState D) :
    rankTwoIncidence (0 : R) 1 D edgeSign hσ x y = (leeIncidence D x y : R) :=
  edgeSum_eq_intCast leeMulCoeff leeComulCoeff (rankTwoMulCoeff (0 : R) 1)
    (rankTwoComulCoeff (0 : R) 1)
    (fun u v w => (table_zero_one u v w).1) (fun u v w => (table_zero_one u v w).2)
    (rankTwoEdgeCoeff 0 1 D) (fun _ _ _ => rfl) x y

end RankTwo

end KhovanovB
