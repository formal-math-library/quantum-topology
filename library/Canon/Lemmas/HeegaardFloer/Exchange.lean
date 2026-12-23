/-
Heegaard diagrams with the two handlebodies exchanged.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.UnknotTwoBridge

/-!
# Exchanging the two handlebodies

A pointed Heegaard diagram stays one when the two handlebodies and the two families of circles are
exchanged.  The surface is then the boundary of the other handlebody, so with the same complex
structure this is a diagram of the manifold with reversed orientation.

## Main results

* `HeegaardFloer.Conjugation.isPointedHeegaardDiagram_exchange`: the exchanged diagram.
* `HeegaardFloer.Reversal.isSurfaceComplexStructure_exchange`,
  `HeegaardFloer.IsComplexHeegaardDiagram.exchange`: the same complex structure serves the
  reversed manifold.
-/

open Set
open scoped Manifold ContDiff

namespace HeegaardFloer

/-- A pointed Heegaard diagram with the two handlebodies and the two families of circles
exchanged is a pointed Heegaard diagram. -/
theorem Conjugation.isPointedHeegaardDiagram_exchange {M : Type*} [TopologicalSpace M] [T2Space M]
    {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    Manifold3.IsPointedHeegaardDiagram g k H₂ H₁ β α w where
  isHeegaardSplitting := h.isHeegaardSplitting.symm
  lower_isEmbedding := h.upper_isEmbedding
  upper_isEmbedding := h.lower_isEmbedding
  lower_subset j := inter_comm H₁ H₂ ▸ h.upper_subset j
  upper_subset i := inter_comm H₁ H₂ ▸ h.lower_subset i
  lower_disjoint := h.upper_disjoint
  upper_disjoint := h.lower_disjoint
  lower_bounds := h.upper_bounds
  upper_bounds := h.lower_bounds
  transverse p hp := by
    rw [inter_comm H₂ H₁]
    exact (h.transverse p ⟨hp.2, hp.1⟩).elim fun _ hc => hc.exists_swap
  basepoint_pos := h.basepoint_pos
  basepoint_injective := h.basepoint_injective
  basepoint_mem i := by
    rw [inter_comm H₂ H₁, union_comm]
    exact h.basepoint_mem i
  lower_component := by
    rw [inter_comm H₂ H₁]
    exact h.upper_component
  upper_component := by
    rw [inter_comm H₂ H₁]
    exact h.lower_component

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {g k : ℕ} {H₁ H₂ : Set M} {ι : S → M}

/-- A complex structure on the surface of a splitting is one for the exchanged pieces and the
reversed orientation. -/
theorem Reversal.isSurfaceComplexStructure_exchange
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) :
    IsSurfaceComplexStructure (-o) g H₂ H₁ ι where
  isHeegaardSplitting := h.isHeegaardSplitting.symm
  isEmbedding := h.isEmbedding
  contMDiff := h.contMDiff
  injective_mfderiv := h.injective_mfderiv
  range_eq := by rw [h.range_eq, inter_comm]
  frame c c' s t ε hc hc' hx := by
    have hx' := hx.symm.neg_orientation
    rw [Manifold.Orientation.neg_neg] at hx'
    have hpos := h.frame c' c t s (-ε) hc' hc hx'
    have hsymm : ((starRingEnd ℂ) (velocity c' t) * velocity c s).im =
        -((starRingEnd ℂ) (velocity c s) * velocity c' t).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hsymm, Units.val_neg, Int.cast_neg, neg_mul_neg] at hpos
    exact hpos

/-- **Exchange.**  A diagram with a complex structure is, with the handlebodies and the families of
circles exchanged, a diagram of the reversed manifold with the same complex structure. -/
theorem IsComplexHeegaardDiagram.exchange {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    IsComplexHeegaardDiagram (-o) g k H₂ H₁ β α w ι where
  isPointed := Conjugation.isPointedHeegaardDiagram_exchange h.isPointed
  complexStructure := Reversal.isSurfaceComplexStructure_exchange h.complexStructure
  lower_isSmoothEmbedding := h.upper_isSmoothEmbedding
  upper_isSmoothEmbedding := h.lower_isSmoothEmbedding
  exists_crossing i j s t heq :=
    let ⟨_, hε⟩ := h.exists_crossing j i t s heq.symm
    ⟨_, hε.symm.neg_orientation⟩

end HeegaardFloer
