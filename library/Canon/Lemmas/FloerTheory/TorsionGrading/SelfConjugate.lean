/-
Conjugation and torsion of the first Chern class of a Spin^c structure.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.HeegaardFloer.ChernPairingUnique
import Canon.Lemmas.HeegaardFloer.Conjugation.ChernPairing

/-!
# Self-conjugate structures

The degree of `(θ, u / |u|)` changes sign with the field and depends only on its class, so it is
zero for a structure equal to its conjugate.

## Main results

* `FloerTheory.TorsionGrading.hasTorsionChernClass_of_conj_eq`.
* `FloerTheory.TorsionGrading.hasTorsionChernClass_conj`.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis

noncomputable section

namespace FloerTheory.TorsionGrading

/-- **A self-conjugate structure has torsion first Chern class.** -/
theorem hasTorsionChernClass_of_conj_eq {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace.MetrizableSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : SmoothEulerStructure.conj s = s) : HasTorsionChernClass o s := by
  intro e he u hu θ ho hus hsm hθ hθ1
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  borelize M
  have h : SmoothEulerStructure.conj (Manifold.VectorFieldClass.mk u hu) =
      Manifold.VectorFieldClass.mk u hu := by rw [hus]; exact hs
  have hclass := ((SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm.trans h).symm
  have e1 : SeibergWitten.IsTuraevClass.degree o he θ u =
      SeibergWitten.IsTuraevClass.degree o he θ fun x => -u x :=
    SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous o he ho hθ hθ1 hsm hu.2.1
      hsm.neg_section hu.neg.2.1 (Quotient.exact hclass)
  rw [SeibergWitten.degree_neg_field o he θ u] at e1
  linarith

/-- The conjugate of a structure with torsion first Chern class has torsion first Chern class:
`c₁` of the conjugate is the negative. -/
theorem hasTorsionChernClass_conj {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace.MetrizableSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hs : HasTorsionChernClass o s) : HasTorsionChernClass o (SmoothEulerStructure.conj s) := by
  intro e he u hu θ ho hus hsm hθ hθ1
  have hneg : Manifold.VectorFieldClass.mk (fun x => -u x) hu.neg = s := by
    refine (SmoothEulerStructure.conj_mk_eq_mk_neg hu).symm.trans ?_
    exact (congrArg SmoothEulerStructure.conj hus).trans
      (SmoothEulerStructure.conj_conj_of_boundaryless s)
  have h := hs e he (fun x => -u x) hu.neg θ ho hneg hsm.neg_section hθ hθ1
  have h' := SeibergWitten.degree_neg_field o he θ u
  linarith

/-- Conjugation preserves and reflects torsion of the first Chern class. -/
theorem hasTorsionChernClass_conj_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace.MetrizableSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    HasTorsionChernClass o (SmoothEulerStructure.conj s) ↔ HasTorsionChernClass o s :=
  ⟨fun h => SmoothEulerStructure.conj_conj_of_boundaryless s ▸ hasTorsionChernClass_conj o h,
    hasTorsionChernClass_conj o⟩

end FloerTheory.TorsionGrading
