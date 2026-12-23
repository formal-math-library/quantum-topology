/-
Orientation data from framings of the operators of the critical points.
-/
import Canon.InstantonFloer.Closed.Complex

/-!
# Orientation data exist once every end operator has a framing

A representative of each class and a framing of its operator are orientation data, so these exist
as soon as the operator of every non-degenerate irreducible critical point has a framing.

* `FarTopology.InstantonClosed.nonempty_orientationData`: orientation data from framings.
-/

open scoped Manifold ContDiff
open InstantonFloer.Closed
open SingularInstanton (Border)

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- **Orientation data exist** where the irreducible critical points are non-degenerate and the
operator of each non-degenerate irreducible one has a framing. -/
theorem nonempty_orientationData
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hframe : ∀ α ∈ criticalSet P π, IsIrreducible e α → IsNondegenerate P π α →
      ∃ b : Border (PairPath M) (PairPath M), b.IsFraming (endOperator P π α)
        (orientationSections e) (orientationSections e) (evalForms M)) :
    Nonempty (OrientationData P π) := by
  have hex : ∀ a : IrreducibleCriticalClass P π,
      ∃ B : IrreducibleCriticalPoint P π, IrreducibleCriticalClass.mk B = a := fun a => by
    obtain ⟨c, B, rfl⟩ := a
    exact ⟨B, rfl⟩
  choose B hB using hex
  choose b hb using fun a =>
    hframe (B a).1 (B a).2.1 (B a).2.2 (hnd _ (B a).2.1 (B a).2.2)
  exact ⟨{ representative := fun a => ⟨(B a).1, B a, rfl, hB a⟩
           orientation := fun a => ⟨b a, hb a⟩ }⟩

end FarTopology.InstantonClosed
