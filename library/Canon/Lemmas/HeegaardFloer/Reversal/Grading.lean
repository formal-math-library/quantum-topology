/-
Generators and gradings of the diagram of the reversed manifold.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram

/-!
# Generators and gradings of the reversed diagram

A generator of `Spin^c` structure `s` has the structure `s.conj` on the diagram of the reversed
manifold: the two handlebodies change places, so the field changes sign.  A class from `x` to `y`
turns into one from `y` to `x` of the same index and multiplicities, so the relative gradings are
the opposite ones.

## Main results

* `HeegaardFloer.Reversal.mem_spinGenerators_reversed_iff`: the generators of a structure.
* `HeegaardFloer.Reversal.gradingIndeterminacy_reversed`: the indeterminacies agree.
* `HeegaardFloer.Reversal.isLiftedGrading_reversed`: the opposite lifted grading.
-/

noncomputable section

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace HeegaardFloer
namespace Reversal

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace.MetrizableSpace M] {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

omit [CompactSpace M] in
/-- **The generators of the conjugate structure** on the reversed diagram are those of the
structure on the diagram. -/
theorem mem_spinGenerators_reversed_iff (s : Manifold.VectorFieldClass (𝓡 3) M)
    (x : (reversedDiagram D).Generator) :
    x ∈ (reversedDiagram D).spinGenerators (SmoothEulerStructure.conj s) ↔
      reversedGenerator D x ∈ D.spinGenerators s := by
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, ?_⟩
    have h' := h.conjugate (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (α' := fun i => D.inclusion ∘ D.lower i) (β' := fun i => D.inclusion ∘ D.upper i)
      (x' := D.inclusion ∘ p) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
    rwa [Conjugation.conj_conj_class] at h'
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, h.conjugate (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (α' := fun i => D.inclusion ∘ D.upper i) (β' := fun i => D.inclusion ∘ D.lower i)
      (x' := D.inclusion ∘ p) (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩

/-- The generators of the conjugate structure on the reversed diagram, as those of the
structure. -/
def spinGeneratorEquiv (s : Manifold.VectorFieldClass (𝓡 3) M) :
    (reversedDiagram D).spinGenerators (SmoothEulerStructure.conj s) ≃ D.spinGenerators s :=
  (reversedGenerator D).subtypeEquiv (mem_spinGenerators_reversed_iff D s)

omit [CompactSpace M] [TopologicalSpace.MetrizableSpace M] in
/-- **The indeterminacy of the reversed diagram** is that of the diagram. -/
theorem gradingIndeterminacy_reversed (G : Set D.Generator) :
    (reversedDiagram D).gradingIndeterminacy (reversedGenerator D ⁻¹' G) =
      D.gradingIndeterminacy G := by
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  congr 3
  ext k
  constructor
  · rintro ⟨x, hx, ψ, μ, n, hμ, hn, rfl⟩
    obtain ⟨φ, rfl⟩ := Duality.classEquiv.surjective ψ
    exact ⟨_, hx, φ, μ, n, (hasClassMaslovIndex_reversed D φ μ).1 hμ,
      (Duality.hasClassMultiplicity_classEquiv_iff φ n).1 hn, rfl⟩
  · rintro ⟨x, hx, φ, μ, n, hμ, hn, rfl⟩
    exact ⟨(reversedGenerator D).symm x, hx,
      Duality.classEquiv φ, μ, n,
      (hasClassMaslovIndex_reversed D φ μ).2 hμ,
      (Duality.hasClassMultiplicity_classEquiv_iff φ n).2 hn, rfl⟩

omit [CompactSpace M] [TopologicalSpace.MetrizableSpace M] in
/-- The opposite of a relative grading is one of the reversed diagram. -/
theorem isRelativeGrading_reversed {G : Set D.Generator} {N : D.Generator → ℤ}
    (hN : D.IsRelativeGrading G N) :
    (reversedDiagram D).IsRelativeGrading (reversedGenerator D ⁻¹' G)
      fun x => -N (reversedGenerator D x) := by
  intro x hx y hy φ μ n hμ hn
  obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
  have h := hN _ hy _ hx ψ μ n ((hasClassMaslovIndex_reversed D ψ μ).1 hμ)
    ((Duality.hasClassMultiplicity_classEquiv_iff ψ n).1 hn)
  show -N (reversedGenerator D x) - -N (reversedGenerator D y) ≡ μ - 2 * n
    [ZMOD ((reversedDiagram D).gradingIndeterminacy (reversedGenerator D ⁻¹' G) : ℤ)]
  rw [gradingIndeterminacy_reversed, neg_sub_neg]
  exact h

/-- **The lifted grading of the reversed diagram**: where the degrees are the opposite ones, the
opposite function and constant lift them. -/
theorem isLiftedGrading_reversed {deg : DegreeFamily} {s : Manifold.VectorFieldClass (𝓡 3) M}
    {N : D.Generator → ℤ} {a : ℚ} (h : IsLiftedGrading deg D s N a)
    (hs : HasTorsionChernClass (-o) (SmoothEulerStructure.conj s))
    (hdeg : ∀ x ∈ (reversedDiagram D).spinGenerators (SmoothEulerStructure.conj s),
      deg (reversedDiagram D) x = -deg D (reversedGenerator D x)) :
    IsLiftedGrading deg (reversedDiagram D) (SmoothEulerStructure.conj s)
      (fun x => -N (reversedGenerator D x)) (-a) := by
  refine ⟨?_, fun x hx => ?_, hs⟩
  · rw [show (reversedDiagram D).spinGenerators (SmoothEulerStructure.conj s) =
      reversedGenerator D ⁻¹' D.spinGenerators s from Set.ext (mem_spinGenerators_reversed_iff D s)]
    exact isRelativeGrading_reversed D h.1
  · rw [hdeg x hx, h.2 _ ((mem_spinGenerators_reversed_iff D s x).1 hx)]
    push_cast
    ring

end Reversal
end HeegaardFloer
