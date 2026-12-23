import Canon.Lemmas.Links2.Proofs.Manifold.HandleOrder
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic
import Canon.Published2.FlowIsotopy.Basic

/-!
# Subsets moved by flows

The official notion of a subset that flows move onto another one,
`Published2.FlowIsotopy.IsFlowMovable`, asks that the vector fields vanish near a given set, and
that every point has an integral curve for all times.  `Canon.IsFlowMovable` has no such set, and
asks that the flows are smooth one-parameter groups.  When the given set is empty they are the same
notion, as the integral curves of a smooth field form such a group.

## Main result

* `Published2.Links.FlowIsotopy.isFlowMovable_iff`: the two notions agree.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.FlowIsotopy

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- Integral curves of a smooth field through all points, defined for all times, are the same as a
smooth flow of the field. -/
theorem isFlowOf_iff {φ : ℝ → M → M} {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    Canon.IsFlowOf φ X ↔
      (∀ x, φ 0 x = x) ∧ ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => φ t x) fun y => X y :=
  ⟨fun h => ⟨h.map_zero, h.isIntegralCurve⟩, fun h =>
    ⟨Manifold.contMDiff_flow hX h.1 h.2, h.1, Canon.integralFlow_add hX h.1 h.2, h.2⟩⟩

/-- **The two notions of a subset moved onto another one by flows agree** on every Hausdorff
manifold, when the official notion is taken for the empty set, near which the fields are to
vanish. -/
theorem isFlowMovable_iff {U V : Set M} :
    FlowIsotopy.IsFlowMovable (𝓡 n) ∅ U V ↔ Canon.IsFlowMovable n U V := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | flow _ X φ hX h0 hφ _ ih => exact ih.tail ⟨φ, X, hX, (isFlowOf_iff hX).2 ⟨h0, hφ⟩, rfl⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨φ, X, hX, hφ, rfl⟩ := h
      exact ih.flow X φ hX hφ.map_zero hφ.isIntegralCurve (by simp)

end Published2.Links.FlowIsotopy
