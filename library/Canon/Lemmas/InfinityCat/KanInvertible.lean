import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Kan complexes have invertible edges

The two outer horns of dimension two on an edge and a degenerate edge have fillers in a Kan
complex, so every edge of one is invertible.

## Main results

* `InfinityCat.isInvertibleEdge_of_kanComplex`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- Every edge of a Kan complex is invertible: a Kan complex is an infinity-groupoid. -/
theorem isInvertibleEdge_of_kanComplex [KanComplex X] {x y : X _⦋0⦌} (f : Edge x y) :
    IsInvertibleEdge f := by
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm f.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (Edge.id x).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq,
      (Edge.id x).src_eq]
  have h₂ : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm (Edge.id y).edge =
      stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm f.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
      (Edge.id y).tgt_eq]
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (horn₂₀.isPushout.desc _ _ h₀)
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (horn₂₂.isPushout.desc _ _ h₂)
  have σ₂ : X.δ 2 (yonedaEquiv σ) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (0 : Fin 3) 2 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₀.isPushout.inl_desc _ _ h₀))
  have σ₁ : X.δ 1 (yonedaEquiv σ) = (Edge.id x).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (0 : Fin 3) 1 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₀.isPushout.inr_desc _ _ h₀))
  have τ₁ : X.δ 1 (yonedaEquiv τ) = (Edge.id y).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (2 : Fin 3) 1 (by simp), ← hτ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₂.isPushout.inl_desc _ _ h₂))
  have τ₀ : X.δ 0 (yonedaEquiv τ) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (2 : Fin 3) 0 (by simp), ← hτ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₂.isPushout.inr_desc _ _ h₂))
  have gs : X.δ 1 (X.δ 0 (yonedaEquiv σ)) = y := by
    rw [← f.tgt_eq, ← σ₂]
    exact (δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) (yonedaEquiv σ)).symm
  have gt : X.δ 0 (X.δ 0 (yonedaEquiv σ)) = x := by
    rw [← (Edge.id x).tgt_eq, ← σ₁]
    exact δ_comp_δ_self_apply (S := X) (i := 0) (yonedaEquiv σ)
  have ls : X.δ 1 (X.δ 2 (yonedaEquiv τ)) = y := by
    rw [← (Edge.id y).src_eq, ← τ₁]
    exact (δ_comp_δ_self_apply (S := X) (i := 1) (yonedaEquiv τ)).symm
  have lt : X.δ 0 (X.δ 2 (yonedaEquiv τ)) = x := by
    rw [← f.src_eq, ← τ₀]
    exact δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) (yonedaEquiv τ)
  exact ⟨Edge.mk _ gs gt, Edge.mk _ ls lt, ⟨Edge.CompStruct.mk (yonedaEquiv σ) σ₂ rfl σ₁⟩,
    ⟨Edge.CompStruct.mk (yonedaEquiv τ) rfl τ₀ τ₁⟩⟩

end InfinityCat
