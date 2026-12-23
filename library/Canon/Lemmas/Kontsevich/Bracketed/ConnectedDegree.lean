import Canon.FurtherTheory.ConnectedPart
import Canon.Lemmas.Jacobi.LowDegree

/-!
# Connected diagrams have positive degree

A combination of connected Jacobi diagrams has no part of degree zero, as the only diagram of degree
zero is the empty one. So a series of connected diagrams has no term of degree zero.

## Main results

* `FurtherNotions.BracketedIntegral.eq_zero_of_mem_connectedPart`.
-/

open Jacobi Jacobi.TangleSpace

namespace FurtherNotions.BracketedIntegral

/-- A combination of connected diagrams that has degree zero is zero. -/
theorem eq_zero_of_mem_connectedPart {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}
    {x : TangleSpace k κ} (hx : x ∈ FurtherTheory.connectedPart k κ)
    (h0 : x ∈ degreePart k κ 0) : x = 0 := by
  have h : FurtherTheory.connectedPart k κ ≤ LinearMap.ker (vertexFree k κ 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, ⟨⟨a⟩, -⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
    rintro ⟨hV, hL⟩
    exact a.elim (Fintype.card_eq_zero_iff.1 hV).elim (Fintype.card_eq_zero_iff.1 hL).elim
  have h1 := LinearMap.mem_ker.1 (h hx)
  have h2 := eq_smul_of_empty_of_mem_degreePart_zero k κ h0
  rw [h2, map_smul, vertexFree_of, if_pos ⟨Fintype.card_empty, Fintype.card_empty⟩, smul_eq_mul,
    mul_one] at h1
  rw [h2, h1, zero_smul]

end FurtherNotions.BracketedIntegral
