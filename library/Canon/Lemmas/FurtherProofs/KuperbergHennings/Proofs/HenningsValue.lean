/-
The Hennings invariant of a manifold is read off any one of its surgery links.
-/
import Canon.Bridge.Proofs.Hennings.SurgeryValue

/-!
# The Hennings invariant from one surgery link

By the theorem of Hennings all surgery links of a closed connected oriented 3-manifold have the
same normalised value. So the value of one link decides the relation `Hennings.IsValue`.

## Main results

* `FurtherProofs.KuperbergHennings.isValue_iff_eq`: the value of one surgery link is the only
  value of the manifold.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Metric

namespace FurtherProofs.KuperbergHennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  {v : A} {lam : A →ₗ[k] k} {ι : Type*} [Fintype ι] {s t : ι → A} {G : Aˣ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The value of one surgery link of a manifold is the only value of its Hennings invariant. -/
theorem isValue_iff_eq {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : Kirby.IsSurgery L M o) {z : k} (hz : Hennings.IsLinkValue lam G s t v L z) (z' : k) :
    Hennings.IsValue lam G s t v M o z' ↔ z' = z := by
  refine ⟨?_, fun h => h ▸ ⟨n, L, hL, hz⟩⟩
  rintro ⟨n', L', hL', hz'⟩
  obtain ⟨hfin, hv, hG, ⟨K, D, b, m, pos, W, code, h1, h2, h3, h4, rfl⟩, hlam, hne⟩ := hz
  obtain ⟨-, -, -, ⟨K', D', b', m', pos', W', code', h1', h2', h3', h4', rfl⟩, -, -⟩ := hz'
  exact Hennings.normalised_bracket_eq hv hG rfl hlam hne hL' hL
    (Canon.AreOrientedHomeomorphic.refl _) h1' h2' h3' h4' h1 h2 h3 h4

end FurtherProofs.KuperbergHennings

end
