/-
The invariant τ of a knot complex and of the transposed complex.
-/
import Canon.Lemmas.KnotFloer.HatCone.DualLevel
import Canon.Lemmas.KnotFloer.HatCone.LeastLevel

/-!
# `τ` under the transposition of a knot complex

The mirror of a knot has the transposed knot complex with the gradings negated.  When the complex
at `U = 0` has the homology of the three-sphere, its least level is the negative.

## Main results

* `KnotFloer.HatCone.isLeast_columnPart_transpose`
-/

noncomputable section

open Finsupp FloerAnalysis

namespace KnotFloer.HatCone

variable {G : Type*}

/-- Two cycles that are no boundaries differ by a boundary, when one class spans the homology. -/
theorem sub_mem_range_of_isSphereHomology {D : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {M : G → ℤ} (h : HeegaardFloer.IsKnotFilteredComplex.IsSphereHomology D M)
    {v w : G →₀ ZMod 2} (hv : D v = 0) (hw : D w = 0) (hvr : v ∉ LinearMap.range D)
    (hwr : w ∉ LinearMap.range D) : v - w ∈ LinearMap.range D := by
  obtain ⟨c, -, -, -, hall⟩ := h
  have := sub_mem ((hall v hv).resolve_left hvr) ((hall w hw).resolve_left hwr)
  rwa [sub_sub_sub_cancel_right] at this

/-- **`τ` of the transposed complex is `-τ`.** -/
theorem isLeast_columnPart_transpose {C C' : KnotComplex G}
    (hd : ∀ x y, C'.differential (single y 1) x = C.differential (single x 1) y)
    (hA : ∀ x, C'.alexander x = -C.alexander x)
    (hC : HeegaardFloer.IsKnotFilteredComplex.IsSphereHomology (constantPart C.differential)
      C.maslov) {τ : ℤ} (hτ : IsLeast {m | ReachesColumn C (columnPart m)} τ) :
    IsLeast {m | ReachesColumn C' (columnPart m)} (-τ) := by
  have := C.finite_generator
  let := Fintype.ofFinite G
  have hsq : constantPart C.differential ∘ₗ constantPart C.differential = 0 := by
    rw [← constantPart_comp, C.differential_sq]
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    simp [constantPart_single]
  have hD : ∀ x y, constantPart C'.differential (single y 1) x =
      constantPart C.differential (single x 1) y := fun x y => by
    simp only [constantPart_single, constantTerms]
    simp [hd x y]
  simp only [reachesColumn_columnPart_iff, hA] at hτ ⊢
  exact isLeast_transpose hD hsq
    (fun v w hv hw hvr hwr => sub_mem_range_of_isSphereHomology hC hv hw hvr hwr) hτ

end KnotFloer.HatCone

end
