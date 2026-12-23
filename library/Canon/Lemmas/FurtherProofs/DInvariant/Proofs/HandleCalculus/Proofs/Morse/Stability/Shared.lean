import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart

/-!
# Pseudo-gradients shared by nearby members of a family

Let the members of a smooth family of functions have near a time `t₀` the critical points of the
member at `t₀`, a Morse function.  A pseudo-gradient of that member which near each critical point
is linear in an adapted chart is a pseudo-gradient of every nearby member.  A family of flow maps
moves the critical points of nearby members back to those of the member at `t₀`, so in a family
nearby Morse members share such fields after a flow.

## Main definitions

* `HandleCalculus.IsAdaptedAt f X p`: the field is linear near `p` in an adapted chart of `f`.
-/

noncomputable section

open Set Filter Function Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.HandleCalculus

open _root_.HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Near `p` the field is linear in some adapted chart of the function at `p`. -/
def IsAdaptedAt (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin n)) (p : M) : Prop :=
  ∃ (i : ℕ) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))), IsAdaptedChart f p i e ∧
    ∀ᶠ x in 𝓝 p, differential (𝓡 n) (𝓡 n) e x (X x) = linField i (e x)

end FurtherProofs.DInvariant.HandleCalculus
