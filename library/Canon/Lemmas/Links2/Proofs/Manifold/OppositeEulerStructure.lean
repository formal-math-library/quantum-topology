/-
The opposite of a smooth Euler structure, in the proofs and in the library.
-/
import Canon.EulerStructure.Opposite
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Setup
import Canon.Lemmas.Links2.Proofs.Manifold.HomologousFields

/-!
# Opposite Euler structures

On a closed connected manifold the proofs take the class of the negated vector field as the
opposite of a smooth Euler structure.  The official opposite is defined for manifolds bounded by
tori, where the negated field is turned back near the boundary.

## Main statements

* `Published2.Links.Manifold.existsUnique_equiv_opposite`: on closed connected manifolds the two
  opposites agree.
* `Published2.Links.Manifold.gppvEuler_eq`: the Euler structures in the proof of the conjecture of
  Gukov, Pei, Putrov and Vafa are the official ones in dimension three.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold

/-- On a manifold without boundary the official opposite of the class of a vector field is the
class of its negative. -/
theorem conj_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace.MetrizableSpace M]
    [BoundarylessManifold I M] {u : ∀ x : M, TangentSpace I x}
    (hu : SmoothEulerStructure.IsRelativeVectorField I u) :
    (SmoothEulerStructure.mk u hu).conj = SmoothEulerStructure.mk (fun x => -u x) hu.neg := by
  have hb : ∀ x : M, x ∉ I.boundary M := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx
  refine Quotient.sound
    ((Classical.choose_spec (SmoothEulerStructure.exists_isOppositeField hu)).homologous
      (v' := fun x => -u x) ⟨fun _ => 0, fun _ x => -u x, fun x hx => absurd hx (hb x),
        Manifold.continuousOn_tangent_neg (p := fun z : ℝ × M => z.2)
          (hu.1.comp continuous_snd).continuousOn,
        fun _ _ x => neg_ne_zero.2 (hu.2.1 x), fun _ => ⟨rfl, rfl⟩,
        fun _ _ x hx => absurd hx (hb x)⟩
      (SmoothEulerStructure.Homologous.of_isRelativeVectorField hu))

/-- **Opposite Euler structures.**  On a closed connected manifold exactly one bijection from the
smooth Euler structures of the proofs to the official ones keeps the class of every vector field
without zeros, and it sends the opposite of the proofs to the official opposite. -/
theorem existsUnique_equiv_opposite {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] :
    haveI := Manifold.metrizableSpace (𝓡 n) M
    ∃! e : Canon.SmoothEulerStructure n M ≃ SmoothEulerStructure (𝓡 n) M,
      (∀ u : Canon.NonsingularVectorField n M, e (Canon.SmoothEulerStructure.mk u) =
        SmoothEulerStructure.mk u (isRelativeVectorField u)) ∧
      ∀ s, e s.opposite = (e s).conj := by
  have := Manifold.metrizableSpace (𝓡 n) M
  obtain ⟨e, he, hu⟩ := existsUnique_smoothEulerStructure_equiv (n := n) (M := M)
  refine ⟨e, ⟨he, ?_⟩, fun e' h => hu e' h.1⟩
  rintro ⟨u⟩
  exact (he (-u)).trans ((conj_mk (isRelativeVectorField u)).symm.trans
    (congrArg SmoothEulerStructure.conj (he u).symm))

/-- The Euler structures in the proof of the conjecture of Gukov, Pei, Putrov and Vafa are the
official smooth Euler structures of a three-manifold without boundary. -/
theorem gppvEuler_eq (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] : ConjectureProofs.GPPV.Euler M = SmoothEulerStructure (𝓡 3) M :=
  rfl

end Published2.Links.Manifold
