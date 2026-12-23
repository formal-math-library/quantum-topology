import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.AdmissiblePair
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Swap
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder

/-!
# Realised pairs of systems

A diagram realises two systems of circles on a pointed surface with a sign when a diffeomorphism
of the surfaces of that orientation sign carries them and the point to its two systems and its
basepoint.  The conjugate diagram realises the exchanged systems with the opposite sign, so the
vanishing of a defect at the realisations of a pair is that at those of the exchanged pair, and a
move of the first system follows from a move of the second.

## Main definitions

* `FloerTheory.GradingAgreement.IsRealisedBy a b z ε D`: `D` realises them with the sign `ε`.
* `FloerTheory.GradingAgreement.VanishesAt f a b z ε`, `VanishesSomewhere f a b z ε`: `f` is zero at
  all realisations, or at some.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.vanishesAt_swap`, `vanishesSomewhere_swap`:
  the exchange. -/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherProofs.DInvariant.FloerTheory.GradingDefect

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The diagram `D` of genus `g` realises the systems `a`, `b` and the point `z` with the sign `ε`:
a diffeomorphism of that orientation sign carries them to its two systems and its basepoint. -/
def IsRealisedBy (a b : Fin g → Circle → S) (z : S) (ε : ℝ) (D : AnalyticDiagram o) : Prop :=
  D.genus = g ∧ ∃ e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
    (∀ x, 0 < ε * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
    range (fun i => range (e ∘ a i)) = range (range ∘ D.lower) ∧
    range (fun i => range (e ∘ b i)) = range (range ∘ D.upper) ∧
    e z = D.basepoint

omit [CompactSpace Y] in
/-- The conjugate diagram realises the exchanged pair with the opposite sign. -/
theorem IsRealisedBy.conjugate {a b : Fin g → Circle → S} {z : S} {ε : ℝ}
    {D : AnalyticDiagram o} (h : IsRealisedBy a b z ε D) :
    IsRealisedBy b a z (-ε) (conjugateDiagram D) := by
  obtain ⟨hg, e, he, hl, hu, hz⟩ := h
  obtain ⟨e', -, hdet, hlow, hup, hb⟩ := exists_diffeomorph_conjugateDiagram D e he
  refine ⟨hg, e', hdet, ?_, ?_, hb z hz⟩
  · ext A
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hu.subset ⟨i, rfl⟩
      exact ⟨j, (hlow j (b i) hj.symm).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hu.symm.subset ⟨j, rfl⟩
      exact ⟨i, hlow j (b i) hi⟩
  · ext A
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hl.subset ⟨i, rfl⟩
      exact ⟨j, (hup j (a i) hj.symm).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hl.symm.subset ⟨j, rfl⟩
      exact ⟨i, hup j (a i) hi⟩

end Diagram

variable (f : DegreeFamily)

/-- The family `f` vanishes at every realisation of the pair by a rational homology sphere. -/
def VanishesAt (a b : Fin g → Circle → S) (z : S) (ε : ℝ) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y}, Manifold3.IsRationalHomologySphere (𝓡 3) Y →
    ∀ D : AnalyticDiagram o, IsRealisedBy a b z ε D → ∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0

/-- The family `f` vanishes at some realisation of the pair by a rational homology sphere. -/
def VanishesSomewhere (a b : Fin g → Circle → S) (z : S) (ε : ℝ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y)
    (o : Manifold.Orientation (𝓡 3) Y) (D : AnalyticDiagram o),
    Manifold3.IsRationalHomologySphere (𝓡 3) Y ∧ IsRealisedBy a b z ε D ∧
      ∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0

variable {f}

/-- **Exchange at all realisations.** -/
theorem vanishesAt_swap (hf : IsDefect f) (hg : 0 < g) {a b : Fin g → Circle → S} {z : S} {ε : ℝ}
    (h : VanishesAt f a b z ε) : VanishesAt f b a z (-ε) := by
  intro Y _ _ _ _ _ o hY D hD
  have hc : IsRealisedBy a b z ε (conjugateDiagram D) := neg_neg ε ▸ hD.conjugate
  exact (eq_zero_conjugateDiagram_iff hf hY D (hD.1 ▸ hg)).1 (h hY _ hc)

/-- **Exchange at some realisation.** -/
theorem vanishesSomewhere_swap (hf : IsDefect f) (hg : 0 < g) {a b : Fin g → Circle → S} {z : S}
    {ε : ℝ} (h : VanishesSomewhere f a b z ε) : VanishesSomewhere f b a z (-ε) := by
  obtain ⟨Y, _, _, _, _, _, o, D, hY, hD, hzero⟩ := h
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o,
    conjugateDiagram D, hY, hD.conjugate, (eq_zero_conjugateDiagram_iff hf hY D (hD.1 ▸ hg)).2 hzero⟩

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
