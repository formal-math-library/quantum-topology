/-
Lemmas only: the reduction modulo two of the class that the turned two-handle carries over.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TriangleParity
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusUnique
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusSquare

/-!
# The generator of the plus group modulo two

For the fibred manifold of a surgery on a binding the plus group over the integers is infinite
cyclic and a homogeneous hat class goes to its generator.  At generic paths of an admissible
diagram its reduction is homogeneous and goes to a generator of the plus group over the field with
two elements, and there is only one such class (Ozsváth and Szabó, *Heegaard Floer homology and
contact structures*, Section 1).

## Main definitions

* `FurtherProofs.ContactClass.IsPlusGenerator J G g`: the class `g` modulo two is homogeneous and
  its image generates the plus group.

## Main results

* `FurtherProofs.ContactClass.holdsForGenericPath_isPlusGenerator`: the reduction.
* `FurtherProofs.ContactClass.holdsForGenericPath_isPlusGenerator_unique`: uniqueness.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set Manifold3 HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

omit [CompactSpace Y] in
/-- The class `g` of `ĤF` over the field with two elements of the generators in `G` is homogeneous
and its image generates `HF⁺`. -/
def IsPlusGenerator (J : D.StructurePath) (G : Set D.Generator)
    (g : D.homology J Flavour.hat G) : Prop :=
  AnalyticDiagram.IsHomogeneousGenerator.model
    (fun x y : G => levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint J (x.1 : D.SymProduct) y.1)
    (fun x y : G => AnalyticDiagram.IsHomogeneousGenerator.sameDegree
      (fun (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x.1 : D.SymProduct) y.1) (n : ℤ) =>
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ n)
      (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)))
    g

/-- **The generator of the plus group reduces to a generator**, at generic paths of an admissible
diagram whose plus group over the integers is infinite cyclic. -/
theorem holdsForGenericPath_isPlusGenerator (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} →
      ∀ or : D.Orientations,
        Nonempty (D.integralHomology or J Flavour.plus (D.spinGenerators t) ≃+ ℤ) →
        ∀ (a : D.integralHomology or J Flavour.hat (D.spinGenerators t))
          (g : D.homology J Flavour.hat (D.spinGenerators t)),
          D.IsHomogeneousGenerator or J (D.spinGenerators t) a → IsModTwoReduction a g →
            IsPlusGenerator J (D.spinGenerators t) g := by
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    FloerTheory.ContactClass.holdsForGenericPath_countsReduce
    (levelDifferential_plus_comp_self t)) fun J ⟨hc, hsq⟩ hadm or ⟨e⟩ a g ha hg => ?_
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  exact isHomogeneousGenerator_of_isModTwoReduction (c := signedCoefficients or J _)
    (hc hadm or _) (fun x y n hn => if_pos hn) (hsq hadm or) e ha hg

/-- **The generator modulo two is unique** at generic paths of an admissible diagram. -/
theorem holdsForGenericPath_isPlusGenerator_unique (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => IsAdmissibleDiagram univ D.lower D.upper {D.basepoint} →
      ∀ (_ : D.Orientations) (g g' : D.homology J Flavour.hat (D.spinGenerators t)),
        IsPlusGenerator J (D.spinGenerators t) g → IsPlusGenerator J (D.spinGenerators t) g' →
          g = g' := by
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    FloerTheory.ContactClass.holdsForGenericPath_countsReduce
    (levelDifferential_plus_comp_self t)) fun J h hadm or g g' hg hg' => ?_
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hsign := fun {x y : D.Generator} {φ} {μ : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower)
      (range ∘ D.upper) (x := x.1) (y := y.1) φ μ) =>
    MaslovParity.negOnePow_eq_torusSign ha hb hab hμ x.2 y.2
  refine eq_of_isHomogeneousGenerator
    (p := fun x => MaslovParity.torusSign D.lower D.upper x.1.1) (fun x y n hn => if_pos hn)
    (fun x y n h0 => ?_)
    (levelDifferential_comp_self_of_reduces (c := signedCoefficients or J _) (h.1 hadm or _)
      (fun x y n hn => if_pos hn) (h.2 hadm or)) (fun x y ⟨φ, n, _, hμ⟩ => ?_) hg hg'
  · have hn : ¬ n < 0 := fun hn => h0 (if_pos hn)
    rw [if_neg hn] at h0
    obtain ⟨φ, hφ, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h0
    have h1 := congrArg (MaslovParity.torusSign D.lower D.upper x.1.1 * ·) (hsign hφ)
    rw [Int.negOnePow_one, ← mul_assoc, Int.units_mul_self, one_mul, mul_neg_one] at h1
    exact h1.symm
  · have h1 := hsign hμ
    rw [Int.negOnePow_two_mul, eq_comm, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h1
    exact h1

end FurtherProofs.ContactClass

end
