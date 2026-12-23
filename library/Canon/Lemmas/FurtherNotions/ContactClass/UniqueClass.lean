/-
Lemmas only: the canonical class of a fibred manifold modulo two is unique.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TriangleParity
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherNotions.ContactClass.ReducedGenerator

/-!
# One canonical class modulo two

Let the signed counts of a diagram reduce to the counts modulo two and let the signed differential
of the plus complex square to zero, as both do at the generic paths of an admissible diagram.  The
differential changes the parity of the generators.  So the homogeneous classes over the integers
whose images generate the plus group have one reduction modulo two (Ozsváth and Szabó, *Heegaard
Floer homology and contact structures*, Section 1).  Where the plus groups of two systems of
orientations are infinite cyclic, both give this class.

## Main definitions

* `FurtherNotions.ContactClass.IsSignedComplex`: the signed counts reduce and give a complex.

## Main results

* `FurtherNotions.ContactClass.eq_of_isHomogeneousGenerator_of_isSignedComplex`: one reduction.
* `FurtherNotions.ContactClass.eq_of_isHomogeneousGenerator_of_equiv`: the same one for all systems of
  orientations.
-/

open scoped Manifold ContDiff
open Set Manifold3 HeegaardFloer FloerAnalysis FurtherProofs.ContactClass

noncomputable section

namespace FurtherNotions.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {J : D.StructurePath}

/-- The signed counts between the generators in `G` are those of a complex over the integers: they
reduce to the counts modulo two, and the differential of the plus complex squares to zero. -/
def IsSignedComplex (or : D.Orientations) (J : D.StructurePath) (G : Set D.Generator) : Prop :=
  ContactCurves.CobordismReduction.CountsReduce or J G ∧
    let d := levelDifferential (fun x y : G => AnalyticDiagram.integralHomology.count
      SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1
      fun φ O => CoherentOrientation.diskSign or (x := x.1) (y := y.1) J φ O) Flavour.plus.levels
    d ∘ₗ d = 0

/-- Generators joined by a class of discs of odd index have different parity, and of even index the
same. -/
theorem torusSign_eq {x y : D.Generator} {φ μ} (h : IsMaslovIndex (range ∘ D.lower)
    (range ∘ D.upper) (x := x.1) (y := y.1) φ μ) :
    MaslovParity.torusSign D.lower D.upper y.1 =
      μ.negOnePow * MaslovParity.torusSign D.lower D.upper x.1 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  rw [MaslovParity.negOnePow_eq_torusSign ha hb hab h x.2 y.2, mul_right_comm, Int.units_mul_self,
    one_mul]

/-- Generators with a signed count that is not zero have different parity. -/
theorem torusSign_of_count_ne_zero {or : D.Orientations} {x y : D.Generator} {n : ℤ}
    (h : AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J x.1 y.1
      (fun φ O => CoherentOrientation.diskSign or (x := x) (y := y) J φ O) n ≠ 0) :
    MaslovParity.torusSign D.lower D.upper y.1 = -MaslovParity.torusSign D.lower D.upper x.1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (x := x.1)
      (y := y.1) φ 1 := by
    by_contra hxy
    refine h ?_
    unfold AnalyticDiagram.integralHomology.count
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hc => hxy ⟨φ, (hc.1 1).2 rfl⟩
  rw [torusSign_eq hφ, Int.negOnePow_one, neg_one_mul]

variable {G : Set D.Generator}

/-- **The canonical class modulo two is unique**: the homogeneous classes that generate the plus
group have one reduction. -/
theorem eq_of_isHomogeneousGenerator_of_isSignedComplex {or : D.Orientations}
    (h : IsSignedComplex or J G) {a a' : D.integralHomology or J Flavour.hat G}
    (ha : D.IsHomogeneousGenerator or J G a) (ha' : D.IsHomogeneousGenerator or J G a')
    {g g' : D.homology J Flavour.hat G}
    (hg : IsModTwoReduction a g) (hg' : IsModTwoReduction a' g') : g = g' := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  exact eq_of_isModTwoReduction
    (p := fun x : G => MaslovParity.torusSign D.lower D.upper x.1.1) h.1 (fun x y n hn => if_pos hn)
    (fun x y n => torusSign_of_count_ne_zero) h.2
    (fun x y ⟨φ, n, _, hμ⟩ => by rw [torusSign_eq hμ, Int.negOnePow_two_mul, one_mul])
    ha ha' hg hg'

/-- **The canonical class modulo two is that of every system of orientations** for which the plus
group is infinite cyclic. -/
theorem eq_of_isHomogeneousGenerator_of_equiv {or or' : D.Orientations}
    (h : IsSignedComplex or J G) (h' : IsSignedComplex or' J G)
    (e : D.integralHomology or J Flavour.plus G ≃+ ℤ)
    (e' : D.integralHomology or' J Flavour.plus G ≃+ ℤ)
    {a : D.integralHomology or J Flavour.hat G} {a' : D.integralHomology or' J Flavour.hat G}
    (ha : D.IsHomogeneousGenerator or J G a) (ha' : D.IsHomogeneousGenerator or' J G a')
    {g g' : D.homology J Flavour.hat G}
    (hg : IsModTwoReduction a g) (hg' : IsModTwoReduction a' g') : g = g' := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  refine eq_of_isHomogeneousGenerator
    (p := fun x : G => MaslovParity.torusSign D.lower D.upper x.1.1)
    (fun x y n hn => if_pos hn) (fun x y n h0 => ?_)
    (levelDifferential_comp_self_of_reduces h.1 (fun x y n hn => if_pos hn) h.2)
    (fun x y ⟨φ, n, _, hμ⟩ => by rw [torusSign_eq hμ, Int.negOnePow_two_mul, one_mul])
    (isHomogeneousGenerator_of_isModTwoReduction h.1 (fun x y n hn => if_pos hn) h.2 e ha hg)
    (isHomogeneousGenerator_of_isModTwoReduction h'.1 (fun x y n hn => if_pos hn) h'.2 e' ha' hg')
  have hn : ¬ n < 0 := fun hn => h0 (if_pos hn)
  rw [if_neg hn] at h0
  obtain ⟨φ, hφ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h0
  rw [torusSign_eq hφ, Int.negOnePow_one, neg_one_mul]

end FurtherNotions.ContactClass

end
