/-
Generators, gradings and coefficients of the conjugate diagram.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Conjugation.Count
import Canon.Lemmas.HeegaardFloer.Conjugation.GeneralPosition
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer

/-!
# Generators and gradings of the conjugate diagram

The generators of the conjugate diagram are the images of those of the diagram, a structure going
to its conjugate.  A class from `x` to `y` has a conjugate from the image of `x` to that of `y`
with the same index and multiplicities, so relative gradings are carried, and at conjugate paths
the coefficients agree.

## Main definitions

* `HeegaardFloer.Conjugation.conjugateGenerator D`: the images of the generators.

## Main results

* `HeegaardFloer.Conjugation.mem_spinGenerators_conjugate_iff`: the generators of a structure.
* `HeegaardFloer.Conjugation.isLiftedGrading_conjugate`: the carried lifted grading.
* `HeegaardFloer.Conjugation.levelCount_conjugate`: the coefficients.
-/

noncomputable section

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace HeegaardFloer
namespace Conjugation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- A tuple lies on the two tori of the conjugate diagram exactly when it is the image of one on
the two tori of the diagram. -/
theorem symHomeomorph_mem_conjugate_iff (x : D.SymProduct) :
    x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) ↔
      symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) x ∈
        torus (range ∘ (conjugateDiagram D).lower) ∩
          torus (range ∘ (conjugateDiagram D).upper) := by
  have H := isConjugateCurves_conjugateDiagram D
  set F := symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)
  have hA := Set.ext_iff.1 H.image_upper (F x)
  have hB := Set.ext_iff.1 H.image_lower (F x)
  exact ⟨fun h => ⟨hA.1 ⟨x, h.2, rfl⟩, hB.1 ⟨x, h.1, rfl⟩⟩,
    fun h => ⟨F.injective.mem_set_image.1 (hB.2 h.2), F.injective.mem_set_image.1 (hA.2 h.1)⟩⟩

/-- The generators of the conjugate diagram as the images of those of the diagram. -/
def conjugateGenerator : D.Generator ≃ (conjugateDiagram D).Generator :=
  (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1)).toEquiv.subtypeEquiv
    (symHomeomorph_mem_conjugate_iff D)

/-- The point of the image of a generator. -/
@[simp]
theorem coe_conjugateGenerator (x : D.Generator) :
    (conjugateGenerator D x).1 =
      symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) x.1 := rfl

/-- The image of a generator is carried from it. -/
theorem carries_conjugateGenerator (x : D.Generator) :
    Carries (conjugateHomeomorph D) x.1 (conjugateGenerator D x).1 :=
  (carries_iff_eq _ _ _).2 rfl

/-- **The generators of the conjugate structure** on the conjugate diagram are the images of those
of the structure. -/
theorem mem_spinGenerators_conjugate_iff [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    (s : Manifold.VectorFieldClass (𝓡 3) M) (x : D.Generator) :
    conjugateGenerator D x ∈ (conjugateDiagram D).spinGenerators (SmoothEulerStructure.conj s) ↔
      x ∈ D.spinGenerators s := by
  have hh := isConjugateDiagram_conjugateDiagram D
  refine ⟨fun h => ?_, fun h => hh.mem_spinGenerators (carries_conjugateGenerator D x) h⟩
  have h' := hh.symm.mem_spinGenerators (carries_conjugateGenerator D x).symm h
  rwa [conj_conj_class] at h'

/-- The generators of a structure, and of the conjugate one on the conjugate diagram. -/
def spinGeneratorEquiv [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    D.spinGenerators s ≃
      (conjugateDiagram D).spinGenerators (SmoothEulerStructure.conj s) :=
  (conjugateGenerator D).subtypeEquiv fun x => (mem_spinGenerators_conjugate_iff D s x).symm

/-- **The indeterminacy of the conjugate diagram** is that of the diagram. -/
theorem gradingIndeterminacy_conjugate (G : Set D.Generator) :
    (conjugateDiagram D).gradingIndeterminacy (conjugateGenerator D '' G) =
      D.gradingIndeterminacy G := by
  have H := isConjugateCurves_conjugateDiagram D
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  congr 3
  ext k
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, ψ, μ, n, hμ, hn, rfl⟩
    obtain ⟨φ, rfl⟩ := (H.classEquiv x.1 x.1).surjective ψ
    exact ⟨x, hx, φ, μ, n, (hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ,
      (hasClassMultiplicity_classEquiv_iff H D.basepoint φ n).1 hn, rfl⟩
  · rintro ⟨x, hx, φ, μ, n, hμ, hn, rfl⟩
    exact ⟨conjugateGenerator D x, mem_image_of_mem _ hx, H.classEquiv x.1 x.1 φ, μ, n,
      (hasClassMaslovIndex_classEquiv_iff H φ μ).2 hμ,
      (hasClassMultiplicity_classEquiv_iff H D.basepoint φ n).2 hn, rfl⟩

/-- A relative grading is carried to the conjugate diagram. -/
theorem isRelativeGrading_conjugate {G : Set D.Generator} {N : D.Generator → ℤ}
    (hN : D.IsRelativeGrading G N) :
    (conjugateDiagram D).IsRelativeGrading (conjugateGenerator D '' G)
      fun x => N ((conjugateGenerator D).symm x) := by
  have H := isConjugateCurves_conjugateDiagram D
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ n hμ hn
  obtain ⟨ψ, rfl⟩ := (H.classEquiv x.1 y.1).surjective φ
  have h := hN x hx y hy ψ μ n ((hasClassMaslovIndex_classEquiv_iff H ψ μ).1 hμ)
    ((hasClassMultiplicity_classEquiv_iff H D.basepoint ψ n).1 hn)
  show N ((conjugateGenerator D).symm _) - N ((conjugateGenerator D).symm _) ≡ μ - 2 * n
    [ZMOD ((conjugateDiagram D).gradingIndeterminacy (conjugateGenerator D '' G) : ℤ)]
  rw [gradingIndeterminacy_conjugate, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact h

/-- **The lifted grading of the conjugate diagram**: where its degrees are those at the
corresponding generators of `D` given by `q`, a function that lifts `q` lifts them. -/
theorem isLiftedGrading_conjugate [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    {deg : DegreeFamily} {s : Manifold.VectorFieldClass (𝓡 3) M} {N : D.Generator → ℤ} {a : ℚ}
    (hs : HasTorsionChernClass o (SmoothEulerStructure.conj s))
    (hN : D.IsRelativeGrading (D.spinGenerators s) N)
    (hdeg : ∀ x ∈ D.spinGenerators s,
      deg (conjugateDiagram D) (conjugateGenerator D x) = N x + a) :
    IsLiftedGrading deg (conjugateDiagram D) (SmoothEulerStructure.conj s)
      (fun x => N ((conjugateGenerator D).symm x)) a := by
  refine ⟨?_, fun y hy => ?_, hs⟩
  · rw [show (conjugateDiagram D).spinGenerators (SmoothEulerStructure.conj s) =
      conjugateGenerator D '' D.spinGenerators s from Set.ext fun y => by
        obtain ⟨x, rfl⟩ := (conjugateGenerator D).surjective y
        rw [(conjugateGenerator D).injective.mem_set_image, mem_spinGenerators_conjugate_iff]]
    exact isRelativeGrading_conjugate D hN
  · obtain ⟨x, rfl⟩ := (conjugateGenerator D).surjective y
    simp only [Equiv.symm_apply_apply]
    exact hdeg x ((mem_spinGenerators_conjugate_iff D s x).1 hy)

/-- **The coefficients of the conjugate diagram** at the conjugate of a smooth path of almost
complex structures are those of the diagram. -/
theorem levelCount_conjugate {J : D.StructurePath}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) (x y : D.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ (conjugateDiagram D).lower)
        (range ∘ (conjugateDiagram D).upper) (conjugateDiagram D).basepoint
        (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)
        (conjugateGenerator D x).1 (conjugateGenerator D y).1 n =
      levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        x.1 y.1 n := by
  have hh := isAntiBiholomorphic_conjugateHomeomorph D
  refine levelCount_symHomeomorph (isConjugateCurves_conjugateDiagram D) D.basepoint hJ
    (isAlmostComplexPath_conjPath hh hJ) (fun r _ z v => ?_) x.1 y.1 n
  show symDeriv (conjugateHomeomorph D) z (J r z v) =
    -(conjPath hh J (1 - r) (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) z)
      (symDeriv (conjugateHomeomorph D) z v) : Fin (D.genus + 1 - 1) → ℂ)
  refine ((congrArg Neg.neg (conjPath_symDeriv hh J (1 - r) z v)).trans ?_).symm
  rw [sub_sub_cancel]
  exact neg_neg _

end Conjugation
end HeegaardFloer

end
