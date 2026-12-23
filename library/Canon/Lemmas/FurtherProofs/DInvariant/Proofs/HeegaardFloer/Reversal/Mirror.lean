import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Conjugation.ConjugateGenerator
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Reversal.Grading

/-!
# The mirror diagram

The diagram `(Σ, α, β, z)` of `(Y, o)` gives the diagram `(-Σ, α, β, z)` of `(Y, -o)`: the
conjugate of the reversed one.  A generator keeps its class of vector fields, relative gradings
change sign, and at the mirrored path the coefficient from `x` to `y` is that from `y` to `x`.

## Main definitions

* `HeegaardFloer.Reversal.mirroredDiagram D`: the diagram `(-Σ, α, β, z)`.
* `HeegaardFloer.Reversal.mirroredGenerator D`: its generators.
* `HeegaardFloer.Reversal.mirroredPath D J`: its path.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.Reversal.mem_spinGenerators_mirrored_iff`: the
  generators of a structure.
* `FurtherProofs.DInvariant.HeegaardFloer.Reversal.isLiftedGrading_mirrored`: the opposite lifted
  grading.
* `FurtherProofs.DInvariant.HeegaardFloer.Reversal.levelCount_mirrored`: the transposed
  coefficients.
* `FurtherProofs.DInvariant.HeegaardFloer.Reversal.holdsForGenericPath_mirrored`: generic
  properties of paths. -/

noncomputable section

open Set FloerAnalysis

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

namespace Reversal

open _root_.HeegaardFloer.Reversal

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **The mirror diagram** `(-Σ, α, β, z)` of the reversed manifold. -/
@[reducible] def mirroredDiagram : AnalyticDiagram (-o) :=
  Conjugation.conjugateDiagram (reversedDiagram D)

/-- The generators of the diagram as those of the mirror diagram. -/
def mirroredGenerator : D.Generator ≃ (mirroredDiagram D).Generator :=
  (reversedGenerator D).symm.trans (Conjugation.conjugateGenerator (reversedDiagram D))

/-- The path of the mirror diagram: the conjugate of the reversed path. -/
def mirroredPath (J : D.StructurePath) : (mirroredDiagram D).StructurePath :=
  Conjugation.conjPath (d := D.genus + 1 - 1)
    (Conjugation.isAntiBiholomorphic_conjugateHomeomorph (reversedDiagram D))
    (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)

/-- **The generators of a structure** on the mirror diagram are those of the diagram. -/
theorem mem_spinGenerators_mirrored_iff [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    (s : Manifold.VectorFieldClass (𝓡 3) M) (x : D.Generator) :
    mirroredGenerator D x ∈ (mirroredDiagram D).spinGenerators s ↔ x ∈ D.spinGenerators s := by
  conv_lhs => rw [← Conjugation.conj_conj_class s]
  exact (Conjugation.mem_spinGenerators_conjugate_iff (reversedDiagram D) _ _).trans
    (mem_spinGenerators_reversed_iff D s _)

/-- The generators of a structure, as those on the mirror diagram. -/
def mirroredSpinEquiv [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    D.spinGenerators s ≃ (mirroredDiagram D).spinGenerators s :=
  (mirroredGenerator D).subtypeEquiv fun x => (mem_spinGenerators_mirrored_iff D s x).symm

/-- **The lifted grading of the mirror diagram**: where the degrees are the opposite ones, the
opposite function and constant lift them. -/
theorem isLiftedGrading_mirrored [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
    {deg : DegreeFamily} {s : Manifold.VectorFieldClass (𝓡 3) M} {N : D.Generator → ℤ} {a : ℚ}
    (hs : HasTorsionChernClass (-o) s) (h : IsLiftedGrading deg D s N a)
    (hdeg : ∀ x ∈ D.spinGenerators s,
      deg (mirroredDiagram D) (mirroredGenerator D x) = -deg D x) :
    IsLiftedGrading deg (mirroredDiagram D) s
      (fun y => -N ((mirroredGenerator D).symm y)) (-a) := by
  have hrel : (reversedDiagram D).IsRelativeGrading
      ((reversedDiagram D).spinGenerators (SmoothEulerStructure.conj s))
      fun x => -N (reversedGenerator D x) := by
    rw [show (reversedDiagram D).spinGenerators (SmoothEulerStructure.conj s) =
      reversedGenerator D ⁻¹' D.spinGenerators s from Set.ext (mem_spinGenerators_reversed_iff D s)]
    exact isRelativeGrading_reversed D h.1
  have hconj := Conjugation.isLiftedGrading_conjugate (reversedDiagram D) (deg := deg)
    (s := SmoothEulerStructure.conj s) (a := -a)
    (by rwa [Conjugation.conj_conj_class]) hrel fun x hx => by
      have hx' := (mem_spinGenerators_reversed_iff D s x).1 hx
      have e := hdeg _ hx'
      rw [h.2 _ hx', mirroredGenerator, Equiv.trans_apply, Equiv.symm_apply_apply] at e
      rw [e]
      push_cast
      ring
  rw [Conjugation.conj_conj_class] at hconj
  exact hconj

/-- **The coefficients of the mirror diagram are transposed**, at a smooth path of almost complex
structures. -/
theorem levelCount_mirrored {J : D.StructurePath}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) (x y : D.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ (mirroredDiagram D).lower)
        (range ∘ (mirroredDiagram D).upper) (mirroredDiagram D).basepoint (mirroredPath D J)
        (mirroredGenerator D x).1 (mirroredGenerator D y).1 n =
      levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        y.1 x.1 n :=
  (Conjugation.levelCount_conjugate (reversedDiagram D)
    (Duality.isAlmostComplexPath_reversePath _ hJ) ((reversedGenerator D).symm x)
    ((reversedGenerator D).symm y) n).trans (levelCount_reversed D J y.1 x.1 n)

/-- **Generic properties of paths pass to the mirror diagram**; the paths may be taken smooth and
almost complex. -/
theorem holdsForGenericPath_mirrored {P : D.StructurePath → Prop}
    {P' : (mirroredDiagram D).StructurePath → Prop}
    (hP : ∀ J, IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J → P J →
      P' (mirroredPath D J)) (hgen : D.HoldsForGenericPath P) :
    (mirroredDiagram D).HoldsForGenericPath P' := by
  obtain ⟨U, hU, hi, G, hG, hd, hGP⟩ := hgen
  have hgen' : D.HoldsForGenericPath fun J =>
      IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J ∧ P J :=
    ⟨U, hU, hi, G, hG, hd, fun J hJ => ⟨J.2.1.1, hGP J hJ⟩⟩
  exact Conjugation.holdsForGenericPath_conjugateDiagram (reversedDiagram D) (fun _ h => h)
    (holdsForGenericPath_reversed D (fun J h => hP J h.1 h.2) hgen')

end Reversal

end FurtherProofs.DInvariant.HeegaardFloer

end
