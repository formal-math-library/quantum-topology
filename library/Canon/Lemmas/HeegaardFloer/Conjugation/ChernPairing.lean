/-
The pairing with the first Chern class and admissibility under conjugation.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.SeibergWitten.OppositeField

/-!
# Admissibility of the conjugate diagram

When the two handlebodies and the two families of circles change places the class of a periodic
domain changes sign, and so does the first Chern class when a `Spin^c` structure is replaced by
its conjugate.  So the pairing `⟨c₁(s), H(φ)⟩` is kept, and the conjugate diagram is admissible
for the conjugate structure when the diagram is for the structure.

## Main results

* `HeegaardFloer.Conjugation.hasChernPairing_exchange`: the pairing is kept.
* `HeegaardFloer.Conjugation.isAdmissibleFor_conjugateDiagram`: admissibility is kept.
-/

open scoped Manifold ContDiff
open Set Manifold Module

noncomputable section

namespace HeegaardFloer
namespace Conjugation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace.MetrizableSpace M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {φ : M → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) M}

omit [T2Space M] [CompactSpace M] in
/-- Without boundary the conjugate of the conjugate of a structure is the structure. -/
theorem conj_conj_class (s : Manifold.VectorFieldClass (𝓡 3) M) :
    SmoothEulerStructure.conj (SmoothEulerStructure.conj s) = s := by
  induction s using Quotient.inductionOn with
  | h u =>
    refine (congrArg SmoothEulerStructure.conj
      (SmoothEulerStructure.conj_mk_eq_mk_neg u.2)).trans
      ((SmoothEulerStructure.conj_mk_eq_mk_neg u.2.neg).trans ?_)
    simp only [neg_neg]
    rfl

/-- **The pairing of the first Chern class with a periodic domain is kept** when the handlebodies
and the families change places and the structure is replaced by its conjugate. -/
theorem hasChernPairing_exchange {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k) :
    HasChernPairing o H₂ H₁ β α φ (SmoothEulerStructure.conj s) k := by
  obtain ⟨e, he, u, hu, θ, ho, hs, hus, hθ, hθ1,
    ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, h₁, h₂, hj⟩, hk⟩ := h
  have hneg : HasChernPairing o H₂ H₁ β α (fun y => -φ y) (SmoothEulerStructure.conj s) (-k) := by
    refine ⟨e, he, fun x => -u x, hu.neg, θ, ho, ?_, hus.neg_section, hθ, hθ1,
      ⟨F₂, F₁, f₂, f₁, hF₂, hF₁, hc₂, hc₁, h₂, h₁, fun y hy => ?_⟩, ?_⟩
    · rw [← hs]
      exact (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm
    · push_cast
      linarith [hj y ⟨⟨hy.1.2, hy.1.1⟩, fun h' => hy.2 (Or.symm h')⟩]
    · rw [SeibergWitten.degree_neg_field o he θ u]
      push_cast
      linarith
  simpa using hneg.neg

/-- Strong admissibility is kept by the exchange. -/
theorem isStronglyAdmissible_exchange {z : M}
    (h : IsStronglyAdmissible o H₁ H₂ α β z s) :
    IsStronglyAdmissible o H₂ H₁ β α z (SmoothEulerStructure.conj s) := by
  intro φ hφ hne n hk
  have hk' := hasChernPairing_exchange hk
  rw [conj_conj_class] at hk'
  simp only [inter_comm H₂ H₁, union_comm (Manifold3.circleSet β)] at hne ⊢
  exact h φ (inter_comm H₂ H₁ ▸ FloerAnalysis.isPeriodicDomain_swap hφ) hne n hk'

/-- Weak admissibility is kept by the exchange. -/
theorem isWeaklyAdmissible_exchange {z : M}
    (h : IsWeaklyAdmissible o H₁ H₂ α β z s) :
    IsWeaklyAdmissible o H₂ H₁ β α z (SmoothEulerStructure.conj s) := by
  intro φ hφ hne hk
  have hk' := hasChernPairing_exchange hk
  rw [conj_conj_class] at hk'
  simp only [inter_comm H₂ H₁, union_comm (Manifold3.circleSet β)] at hne ⊢
  exact h φ (inter_comm H₂ H₁ ▸ FloerAnalysis.isPeriodicDomain_swap hφ) hne hk'

variable (D : AnalyticDiagram o) in
/-- **The conjugate diagram is admissible for the conjugate structure** as soon as the diagram is
admissible for the structure. -/
theorem isAdmissibleFor_conjugateDiagram {f : Flavour} (h : D.IsAdmissibleFor f s) :
    (conjugateDiagram D).IsAdmissibleFor f (SmoothEulerStructure.conj s) :=
  ⟨fun hf => isStronglyAdmissible_exchange (h.1 hf),
    fun hf => isWeaklyAdmissible_exchange (h.2 hf)⟩

end Conjugation
end HeegaardFloer
