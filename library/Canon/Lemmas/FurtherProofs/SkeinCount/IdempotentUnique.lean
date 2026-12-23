/-
The closed idempotent of a Young diagram is unique.
-/
import Canon.Homfly.IdempotentClosure

/-!
# Uniqueness of closed idempotents

## Main result

* `SkeinCount.isIdempotentClosure_unique`: a diagram has at most one closed idempotent.
-/

open Homfly

namespace SkeinCount

variable {R : Type*} [CommRing R] {x v s : Rˣ} {μ : YoungDiagram}
  {W W' : ClosedSkein Annulus.region x v ((s : R) - ((s⁻¹ : Rˣ) : R))}

/-- A diagram has at most one closed idempotent. -/
theorem isIdempotentClosure_unique (h : Annulus.IsIdempotentClosure x v s μ W)
    (h' : Annulus.IsIdempotentClosure x v s μ W') : W = W' := by
  obtain ⟨α, hα, hW⟩ := h
  obtain ⟨β, hβ, hW'⟩ := h'
  have h0 : (α : R) • Annulus.closure x v ((s : R) - ((s⁻¹ : Rˣ) : R)) μ.cells.card
      (aistonMortonElement x s μ) = (β : R) • Annulus.closure x v _ μ.cells.card
      (aistonMortonElement x s μ) := by
    rw [← map_smul, ← map_smul, ← hα, ← hβ]
  have h1 : (α : R) • (β : R) • W' = (β : R) • (α : R) • W := by rw [hW, hW', h0]
  rw [smul_comm] at h1
  have h2 := congrArg (fun y => ((β⁻¹ : Rˣ) : R) • y) h1
  simp only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h2
  have h3 := congrArg (fun y => ((α⁻¹ : Rˣ) : R) • y) h2
  simpa only [smul_smul, Units.inv_mul, one_smul] using h3.symm

end SkeinCount
