import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Conjugation.ChernPairing
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic

/-!
# Generators and gradings of the reversed diagram

A generator of `Spin^c` structure `s` has the structure `s.conj` on the diagram of the reversed
manifold: the two handlebodies change places, so the field changes sign.  A class from `x` to `y`
turns into one from `y` to `x` of the same index and multiplicities, so the relative gradings are
the opposite ones.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.Reversal.mem_spinGenerators_reversed_iff`: the
  generators of a structure.
* `FurtherProofs.DInvariant.HeegaardFloer.Reversal.gradingIndeterminacy_reversed`: the
  indeterminacies agree. -/

noncomputable section

open Set FloerAnalysis

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

namespace Reversal

open _root_.HeegaardFloer.Reversal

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

end Reversal

end FurtherProofs.DInvariant.HeegaardFloer
