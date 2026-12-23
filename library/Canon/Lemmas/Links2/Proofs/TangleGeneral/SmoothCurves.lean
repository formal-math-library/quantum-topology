import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Published2.SmoothSimplex
import Canon.TangleGeneral.DimensionZero.Proofs.Labelled

/-!
# Curves over the standard simplex are smooth singular simplices

The proofs on configurations of points use maps from the standard simplex to `ℝ^d` that extend to
smooth maps of the whole ambient space.  The official smooth singular simplices extend to an open
neighbourhood of the simplex.  A partition of unity extends them further, so both are the same.

## Main results

* `Published2.Links.SmoothCurves.curveEquiv`: the curves are the smooth singular simplices.
* `Published2.Links.SmoothCurves.curveEquiv_const`: the constant ones correspond.
-/

open Manifold
open scoped ContDiff Topology
open TangleGeneral.DimensionZero (Curve)

noncomputable section

namespace Published2.Links.SmoothCurves

/-- A map from the standard simplex to a finite-dimensional vector space that extends smoothly to a
neighbourhood extends smoothly to the ambient space. -/
theorem exists_contDiff_of_isSmoothOnSimplex {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {q : ℕ} {σ : stdSimplex ℝ (Fin (q + 1)) → W} (h : IsSmoothOnSimplex 𝓘(ℝ, W) W q σ) :
    ∃ G : (Fin (q + 1) → ℝ) → W, ContDiff ℝ ∞ G ∧ ∀ t, G t.1 = σ t := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := h
  obtain ⟨G, hG, hGg⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := 𝓘(ℝ, Fin (q + 1) → ℝ)) (isClosed_stdSimplex ℝ (Fin (q + 1))) (f := g)
    fun x hx => ⟨U, hU.mem_nhds (hsub hx), g, hg, fun _ _ => rfl⟩
  exact ⟨G, hG.contDiff, fun t => (hGg t.2).trans (hσ t)⟩

/-- **The curves over the standard simplex are the smooth singular simplices** of `ℝ^d`; the
bijection keeps the points. -/
@[simps]
def curveEquiv (d q : ℕ) :
    Curve d q ≃ SmoothSimplex.Simplex 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) q where
  toFun c := ⟨c.toFun, by
    obtain ⟨G, hG, e⟩ := c.exists_smooth
    exact ⟨Set.univ, G, isOpen_univ, Set.subset_univ _, hG.contMDiff.contMDiffOn, e⟩⟩
  invFun σ := ⟨σ.1, exists_contDiff_of_isSmoothOnSimplex σ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The constant curves are the constant smooth singular simplices. -/
theorem curveEquiv_const {d : ℕ} (q : ℕ) (v : Fin d → ℝ) :
    curveEquiv d q (Curve.const q v) = SmoothSimplex.Simplex.const 𝓘(ℝ, Fin d → ℝ) q v :=
  rfl

end Published2.Links.SmoothCurves

end
