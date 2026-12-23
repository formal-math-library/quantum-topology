import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Manifold3.HomologySphere

/-!
# The `Spin^c` structure of an integral homology sphere

An integral homology three-sphere is a rational one with first homology of order one, so it has
one class of fields without zeros, which is then its own conjugate.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism.isRationalHomologySphere`: integral ones
  are rational ones.
* `FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism.nonempty_unique_spinClass`: there is
  exactly one class. -/

open scoped Manifold ContDiff

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- An integral homology sphere is a rational homology sphere. -/
theorem isRationalHomologySphere (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, Finite.of_subsingleton⟩

/-- The first homology of an integral homology sphere has order one. -/
theorem firstHomologyOrder_eq_one (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    Manifold3.firstHomologyOrder M = 1 := by
  have := h.2.2.2.2.2
  exact Nat.card_unique

/-- An integral homology sphere has exactly one `Spin^c` structure. -/
theorem nonempty_unique_spinClass (X : BasedThreeManifold)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier) : Nonempty (Unique X.SpinClass) := by
  have hY := isRationalHomologySphere h
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram X.orientation hY
  obtain ⟨w, hw⟩ := SpinClass.exists_isCompatibleField D
  obtain ⟨hfin, hle⟩ := SpinClass.card_vectorFieldClass_le hY D hg hw
  rw [firstHomologyOrder_eq_one h] at hle
  obtain ⟨a, b, u, lab, -, -, -, -, -, hodd⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hY D hg
  obtain ⟨x, -⟩ := Set.nonempty_of_ncard_ne_zero (hodd 0).pos.ne'
  have hne : Nonempty X.SpinClass := (SpinClass.existsUnique_mem_spinGenerators D x).exists.nonempty
  have : Finite X.SpinClass := hfin
  have : Subsingleton X.SpinClass := Finite.card_le_one_iff_subsingleton.1 hle
  exact ⟨@Unique.mk' _ ⟨hne.some⟩ _⟩

end FurtherProofs.DInvariant.FloerTheory.InvolutiveCobordism
